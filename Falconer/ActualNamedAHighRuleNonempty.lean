import Falconer.ActualIntrinsicNamedABRules
open Set MeasureTheory Filter Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

/-- The actual named high rule with a genuine nonzero physical cell
cannot have an empty inverse-word index. Use the original Dirac laws
at the two local origins with constant endpoint amplitudes. -/
theorem actualNamedAHighRule_nonempty
    (n j : ℕ) (hj : 1≤j)
    (ε d₀ Cinv Cgeom : ℝ) (hd₀:0<d₀)
    (N : ℕ) (e : Fin N→E) (T : Fin N→EuclideanSpace ℝ (Fin n)→ₗᵢ[ℝ] E)
    (S : Fin N→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin n))))
    (η : Fin N→E→ℝ) (L : Fin N→(ℝ×EuclideanSpace ℝ (Fin n))≃L[ℝ] E)
    (Md : ℝ) (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ)
    (D : FixedFrameMorseParameter E→ℝ)
    (Ptest : Set (ℝ×ℝ×E×E)) (K : Set (FixedFrameSegment E)) (Rloc : ℝ)
    (hRloc:0≤Rloc)
    (H:ActualNamedAHighRule n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ D Ptest K Rloc)
    (p:ℝ×ℝ×E×E) (hp:Ptest p) (hp₁:0<p.1) (hpε:p.1≤ε/2) (hp₂:0<p.2.1)
    (hKp:∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,(shellCellFrame p (u,v)).2∈K)
    (hD:0<D (shellCellFrame p (0,0))) :
    Nonempty (ShellWordTag S (j+1)) := by
  classical
  by_contra hEmpty
  letI : IsEmpty (ShellWordTag S (j+1)) := ⟨fun i=>hEmpty ⟨i⟩⟩
  let A := p.1*p.2.1
  let P := A⁻¹
  let D₀ := D (shellCellFrame p (0,0))
  let C := max 1 (2/(A*d₀))
  let gain := (P*D₀)^(-(n:ℝ)/2)
  let err := ((Cinv*d₀^(-(n:ℝ)/2))*(2:ℝ)^(4*(j+1)+(n+1)))^2
  let c := A*(3*C/2)*gain^2
  have hA : 0<A := mul_pos hp₁ hp₂
  have hP : 0<P := inv_pos.mpr hA
  have hC : 1≤C := le_max_left _ _
  have hCp : 0<C := zero_lt_one.trans_le hC
  have hgain : 0<gain := Real.rpow_pos_of_pos (mul_pos hP hD) _
  have hc : 0<c := by dsimp [c]; positivity
  have herr : 0≤err := sq_nonneg _
  let Q := max 1 (max (A*(3*C/2)) (2*err/c+1))
  have hQ : 1≤Q := le_max_left _ _
  have hQp : 0<Q := zero_lt_one.trans_le hQ
  let R := C*Q
  have hR : 0<R := mul_pos hCp hQp
  have hCwidth : 2≤C*A*d₀ := by
    have hh:= (div_le_iff₀ (mul_pos hA hd₀)).mp (le_max_right 1 (2/(A*d₀)))
    change 2≤C*(A*d₀) at hh
    simpa [mul_assoc] using hh
  have hcontr : (1:ℝ)^2/((R/2)*A*d₀)≤Q⁻¹ := by
    apply (div_le_iff₀ (by positivity : 0<(R/2)*A*d₀)).mpr
    rw [one_pow]
    have hh : Q⁻¹*((R/2)*A*d₀)=C*A*d₀/2 := by
      dsimp [R]
      field_simp [hQp.ne']
      ring
    rw [hh]
    linarith
  let μ := Measure.dirac (0:E)
  have hm : shellModelMeasure μ univ 1=μ := by simp [shellModelMeasure]
  have hsupp : ∀ᵐ u ∂μ,u∈closedBall (0:E) Rloc := by
    rw [show μ=Measure.dirac (0:E) from rfl,ae_dirac_eq]
    simpa using (mem_closedBall_self hRloc : (0:E)∈closedBall (0:E) Rloc)
  have hmass : μ.real univ=1 := by simp [μ,Measure.real_def]
  have hrad : (volume.restrict (Icc (R/2) (2*R))).real univ=3*R/2 := by
    rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤2*R-R/2)]
    ring
  have hloss : A*(volume.restrict (Icc (R/2) (2*R))).real univ*
      (((shellModelMeasure μ univ 1).real univ)*((shellModelMeasure μ univ 1).real univ))^2≤Q^2 := by
    rw [hm,hmass,hrad]
    simp only [one_mul,mul_one,one_pow]
    have hq' : A*(3*C/2)≤Q := (le_max_left _ _).trans (le_max_right _ _)
    have hh := mul_le_mul_of_nonneg_right hq' hQp.le
    dsimp [R]
    nlinarith only [hh]
  have hjet : ∀ (x w:E),‖w‖=1→∀ k≤4*(j+1)+(n+1),
      ‖iteratedFDeriv ℝ k (fun _:E=>(1:ℂ)) w‖≤(1:ℝ)*(1:ℝ)^k := by
    intro x w hw k hk
    cases k with
    | zero=>simp [norm_iteratedFDeriv_zero]
    | succ k=>rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  have hh := H p hp hp₁ hpε hp₂ hKp μ μ univ univ
    (M₁:=1) (M₂:=1) zero_lt_one zero_lt_one
    (by simpa [hm] using hsupp) (by simpa [hm] using hsupp)
    (fun _=>1) (fun _=>1) measurable_const measurable_const
    (fun _=>contDiff_const) (fun _=>contDiff_const)
    (R:=R) (W:=1) (a:=1) (b:=1) (Qscale:=Q) (q:=Q⁻¹) (δ:=1) (Kpow:=0) (Loss:=2) (Tloss:=1)
    hR le_rfl zero_le_one zero_le_one hQ (by positivity) (inv_le_one₀ hQp |>.mpr hQ)
    (by rw [Real.rpow_neg hQp.le,Real.rpow_one]) hcontr
    (by
      have hj' : (1:ℝ)≤j := by exact_mod_cast hj
      push_cast
      linarith)
    (by simp) (by rw [Real.rpow_two]; exact hloss) hjet hjet (A:=1) (B:=1) zero_lt_one zero_lt_one 0 (fun i=>isEmptyElim i)
  dsimp only at hh
  have hcard : Fintype.card (ShellWordTag S (j+1))=0 := Fintype.card_eq_zero_iff.mpr inferInstance
  have hval (r:ℝ) : ‖shellPhysicalTargetAggregate μ μ (fun x=>D (shellCellFrame p x))
      (fun _=> (1:ℂ)) n P r‖ₑ^2=ENNReal.ofReal (gain^2) := by
    unfold shellPhysicalTargetAggregate
    dsimp [μ]
    rw [Measure.dirac_prod_dirac,integral_dirac]
    unfold shellPhysicalDistanceTarget
    rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    rw [mul_one,norm_mul,norm_realPhaseExp,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hgain]
  simp only [hm,star_one,mul_one,hcard,Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0),
    zero_mul,mul_zero,zero_add,one_mul,add_zero] at hh
  have hlhs : ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (R/2) (2*R),
      ‖shellPhysicalTargetAggregate μ μ (fun x=>D (shellCellFrame p x))
        (fun _=>(1:ℂ)) n P r‖ₑ^2) = ENNReal.ofReal (c*Q) := by
    simp_rw [hval]
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,
      ←ENNReal.ofReal_mul (sq_nonneg gain),←ENNReal.ofReal_mul (inv_nonneg.mpr hP.le)]
    congr 1
    dsimp [P,c,R]
    rw [inv_inv]
    ring
  have hright : 2*ENNReal.ofReal (err*Q^(-(1:ℝ)))≤ENNReal.ofReal (2*err) := by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hQp.le,Real.rpow_one]
    nlinarith only [mul_le_mul_of_nonneg_left (inv_le_one₀ hQp |>.mpr hQ) herr]
  have hstrict : 2*err<c*Q := by
    have hq' : 2*err/c+1≤Q := (le_max_right _ _).trans (le_max_right _ _)
    have hh := mul_le_mul_of_nonneg_left hq' hc.le
    have he : c*(2*err/c+1)=2*err+c := by field_simp [hc.ne'] <;> ring
    rw [he] at hh
    linarith
  change ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (R/2) (2*R),
      ‖shellPhysicalTargetAggregate μ μ (fun x=>D (shellCellFrame p x))
        (fun _=>(1:ℂ)) n P r‖ₑ^2)≤2*ENNReal.ofReal (err*Q^(-(1:ℝ))) at hh
  rw [hlhs] at hh
  exact (not_le_of_gt (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<c*Q) |>.mpr hstrict)) (hh.trans hright)
end
end Falconer
