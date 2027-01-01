import Falconer.ActualLiteralProjectionProfile
import Falconer.ActualOuterFibreMarkov
import Falconer.ActualProjectionPhaseInputs
import Falconer.ActualSuffixTestMeasurability
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {d : ℕ}

/-- Literal profile projection payment, with the actual mixed test and fixed root.
The residual cap is measured on the original subprobability, never renormalized. -/
theorem actualLiteral_projection_mixed_bad_uniform
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    {σ₀:ℝ} (hσ₀:0<σ₀) :
    ∃ N₀:ℕ, ∀ N≥N₀, 0<N → ∀ σ:ℝ, σ₀≤σ →
    ∀ (ρ:Measure E) [IsFiniteMeasure ρ] (m:ℕ→ℝ) (err:ℝ) (herr:0≤err)
    (p t:ℕ) (hpt:p≤t) (ht:t≤N) (P:List (Fin d→Bool)) (hP:P.length=p)
    (hlow:ENNReal.ofReal (((2:ℝ)^N)^(-m p-err))≤ρ (suffixPhysicalCube b o (C.descend P)))
    (hup:∀ a≤N,∀ q:List (Fin d→Bool),q.length=a→
      ρ (suffixPhysicalCube b o (C.descend q))≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err)))
    (Φ:E×E→ℝ) (J c:ℝ) (hJ:0<J) (hc:0<c) (Q:ℕ→ℕ→ℝ),
    let R := (2:ℝ)^N
    let S := (d:ℝ)/2
    let k := profileIntervalCost (actualDyadicCenteredProfile N d m) p p t
    let j : SuffixAnchorIndex d := ((p,t-p,true),P)
    ∀ (hodd : ∀ i (w : DirectionSphere E), suffixProjectionCovector Φ b o C i (-w)=
      -suffixProjectionCovector Φ b o C i w)
    (hgap : ∀ n i (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c i →
      ∀ xy∈suffixProjectionDomain b o C i,
      ‖suffixProjectionCovector Φ b o C i v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C i w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n i-suffixProjectionWidth R σ J (n+1) i)
    (PT:FullAnchorTests (SuffixAnchorIndex d) E)
    (hQ:R^(k+2*err+504*σ)≤Q p t)
    (hcont:Continuous (suffixProjectionCovector Φ b o C j))
    (hmag:∀ w, (1:ℝ)/2≤‖(InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)‖)
    (hInv:∀ w u:DirectionSphere E, dist w u≤2*dist
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)))
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u))))
    (ν:Measure (DirectionSphere E)) [IsFiniteMeasure ν],
    ν univ≤1 →
    (∀ w r,R⁻¹ ≤ r → r ≤ 1 → ν (closedBall w r)≤ENNReal.ofReal (R^σ*r^S)) →
    ν (((suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)).good 0 j)ᶜ)
      ≤ ENNReal.ofReal (R^(-σ)) := by
  let S : ℝ := d/2
  have hS : 0≤S := by positivity
  have hd : (Module.finrank ℝ E:ℝ)≤2*S := by
    rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]
    dsimp [S]
    linarith
  obtain ⟨Cstar,hCstar,HM⟩ := originalProjection_actual_fibre_bad_power (E:=E) (d:=d) hS hd
  let W₀ := 2/C.side
  let K₀ := (7:ℝ)^d*2^S
  let Cproj := ((2+2*W₀/(1/2:ℝ))*(1+Cstar.toReal*K₀*1*2^S))/((2/Real.pi)^2)
  obtain ⟨N₀,HN⟩ := actual_parallel_eventual_constants hσ₀ Cproj
  refine ⟨N₀,?_⟩
  intro N hN hNp σ hσlo ρ inst m err herr p t hpt ht P hP hlow hup Φ J c hJ hc Q
  dsimp only
  intro hodd hgap PT hQ hcont hmag hInv ν instν hν hcap
  let R := (2:ℝ)^N
  let k := profileIntervalCost (actualDyadicCenteredProfile N d m) p p t
  let j : SuffixAnchorIndex d := ((p,t-p,true),P)
  let H := (2:ℝ)^(t-p)
  let K := K₀*R^(k+2*err)
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hσ : 0<σ := hσ₀.trans_le hσlo
  have hσpow : R^σ₀≤R^σ := Real.rpow_le_rpow_of_exponent_le hR hσlo
  have hRp : 0<R := by positivity
  have hk : 0≤k := profileIntervalCost_nonneg _ le_rfl hpt
  have hK₀ : 1≤K₀ := by
    dsimp [K₀]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (Real.one_le_rpow (by norm_num) hS)
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hK₀ (Real.one_le_rpow hR (by positivity))
  have hL : 1≤R^σ := Real.one_le_rpow hR hσ.le
  have hH : H≤R := by
    dsimp [H,R]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hmin : R⁻¹*H≤4 := by
    calc
      _ ≤ R⁻¹*R := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = 1 := inv_mul_cancel₀ hRp.ne'
      _ ≤ 4 := by norm_num
  have hpos : ρ (suffixPhysicalCube b o (C.descend P))≠0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr (by positivity : 0<R^(-m p-err))).trans_le hlow)
  have hsp := (actualLiteral_projection_profile b o C ρ m err hNp hpt ht P hP hlow hup).2
  have hj : j.2.length=j.1.1 := hP
  have hjt : j.1.1+j.1.2.1=t := Nat.add_sub_of_le hpt
  have hQ' : 0≤Q j.1.1 (j.1.1+j.1.2.1) := by
    rw [hjt]
    exact (by positivity : 0≤R^(k+2*err+504*σ)).trans hQ
  have hbudget : Cproj*R^(k+2*err+503*σ)≤Q j.1.1 (j.1.1+j.1.2.1) := by
    rw [hjt]
    calc
      _ ≤ R^σ*R^(k+2*err+503*σ) := mul_le_mul_of_nonneg_right ((HN N hN).1.trans hσpow) (by positivity)
      _ = R^(k+2*err+504*σ) := by rw [←Real.rpow_add hRp]; congr 1; ring
      _ ≤ _ := hQ
  have hn : (j.1.2.1:ℝ)≤R^σ := by
    apply le_trans _ ((HN N hN).2.trans hσpow)
    dsimp [j]
    exact_mod_cast (show t-p≤N+1 by omega)
  have hb := HM Φ b o C ρ R σ J c hR hσ.le hJ hc Q hodd hgap j hj hQ'
    hpos hcont (by norm_num : 0<(1:ℝ)/2) hmag hInv ν (K:=K) (L:=R^σ) (rmin:=R⁻¹)
    hK hL (by positivity) hν hmin hsp hcap
    (k:=k) (loss:=2*err) (a₀:=1/2) (W₀:=W₀) (K₀:=K₀) (L₀:=1)
    hk (by positivity) (by norm_num) (div_nonneg (by norm_num) C.pos.le) (zero_le_one.trans hK₀)
    zero_le_one le_rfl (le_of_eq (original_projection_width_at_root hRp C j hj))
    le_rfl (by simp) hn hbudget
  simpa [j,suffixMixedTests] using hb
end
end Falconer
