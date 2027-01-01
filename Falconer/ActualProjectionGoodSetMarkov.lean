import Falconer.ActualProjectionDirectionData
import Falconer.ActualPhysicalRegularProjection

open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- The exact full original physical projection-test bad set obeys
the original finite-scale Markov bound. The covector's inverse
Lipschitz property transfers the original angular cap estimate,
paying only the explicit fixed factor 2^S. -/
theorem suffixOriginalProjection_bad_Markov {S : ℝ} (hS : 0≤S)
    (hd : (Module.finrank ℝ E:ℝ)≤2*S) :
    ∃ Cstar : ℝ≥0∞, Cstar<⊤ ∧
    ∀ (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (ρ : Measure E) [IsFiniteMeasure ρ] (R σ J c : ℝ)
    (hR : 0<R) (hJ : 0<J) (hc : 0<c) (Q : ℕ→ℕ→ℝ)
    (hodd : ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ b o C j (-w)=
      -suffixProjectionCovector Φ b o C j w)
    (hgap : ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
      ∀ xy∈suffixProjectionDomain b o C j,
      ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j)
    (j : SuffixAnchorIndex d) (hj : j.2.length=j.1.1)
    (hQ : 0≤Q j.1.1 (j.1.1+j.1.2.1)),
    let Y := suffixPhysicalCube b o (C.descend j.2)
    let τ := originalProjectionNormalizedLaw ρ Y
      (suffixPhysicalCentre b o (C.descend j.2)) (C.descend j.2).side
    let W := suffixProjectionWidth R σ J 0 j
    let T := ENNReal.ofReal (Q j.1.1 (j.1.1+j.1.2.1)*((2:ℝ)^j.1.2.1)⁻¹)
    (hpos : ρ Y≠0) →
    Continuous (suffixProjectionCovector Φ b o C j) →
    ∀ {a : ℝ}, 0<a →
    (∀ w, a≤‖(InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)‖) →
    (∀ w u : DirectionSphere E, dist w u≤2*dist
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)))
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u)))) →
    ∀ (ν : Measure (DirectionSphere E)) [IsFiniteMeasure ν] {K L rmin : ℝ},
    1≤K → 1≤L → 0≤rmin → ν univ≤1 → rmin*(2:ℝ)^j.1.2.1≤4 →
    (∀ x : E, ∀ r : ℝ, ((2:ℝ)^j.1.2.1)⁻¹≤r → r≤1 → τ (closedBall x r)≤ENNReal.ofReal (K*r^S)) →
    (∀ w r, rmin≤r → r≤1 → ν (closedBall w r)≤ENNReal.ofReal (L*r^S)) →
    ENNReal.ofReal ((2/Real.pi)^2)*T*
      ν (((suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap).good 0 j)ᶜ) ≤
      ENNReal.ofReal (2/(2:ℝ)^j.1.2.1+2*(W/(C.descend j.2).side)/a)*
        (ν univ+j.1.2.1*(Cstar*ENNReal.ofReal (K*(L*2^S)))) := by
  let R₀ := max 1 (Real.sqrt d)
  obtain ⟨Cstar,hCstar,HC⟩ := originalProjection_actual_Markov (E:=E) (Ω:=DirectionSphere E)
    R₀ (zero_lt_one.trans_le (le_max_left _ _)) hS hd
  refine ⟨Cstar,hCstar,?_⟩
  intro Φ b o C ρ instρ R σ J c hR hJ hc Q hodd hgap j hj hQ
  dsimp only
  intro hpos hcont a ha hmag hInv ν instν K L rmin hK hL hrmin hν hmin hsp hcap
  let Y := suffixPhysicalCube b o (C.descend j.2)
  let W := suffixProjectionWidth R σ J 0 j
  let T := ENNReal.ofReal (Q j.1.1 (j.1.1+j.1.2.1)*((2:ℝ)^j.1.2.1)⁻¹)
  let s := (C.descend j.2).side
  let z := suffixPhysicalCentre b o (C.descend j.2)
  let τ := originalProjectionNormalizedLaw ρ Y z s
  have hW : 0≤W := by
    dsimp [W,suffixProjectionWidth,directionTestWidth]
    simp only [Nat.cast_zero,zero_div,sub_zero]
    positivity
  haveI : IsProbabilityMeasure τ := originalProjectionNormalizedLaw_probability ρ Y
    (suffixPhysicalCube_measurable b o _) z s hpos
  have hsupp : ∀ᵐ x ∂τ, ‖x‖≤R₀ :=
    (originalProjectionNormalized_support_cube b o (C.descend j.2) ρ).mono
      (fun x hx => hx.trans (le_max_right _ _))
  obtain ⟨v,cv,hv,hcv,hu,hcn,hB,hvdef⟩ := actualProjection_covector_data
    (suffixProjectionCovector Φ b o C j) hcont.measurable a ha hmag
  have hInv' : ∀ w u : DirectionSphere E, dist w u≤2*dist (v w) (v u) := by
    intro w u
    rw [hvdef,hvdef]
    exact hInv w u
  have hcap' := actualProjection_direction_cap ν hν v hInv' hS hL hrmin hcap
  have hL' : 1≤L*2^S := by
    have hpow := Real.one_le_rpow (show (1:ℝ)≤2 by norm_num) hS
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hpow)]
  have H := HC ρ Y (suffixPhysicalCube_measurable b o _) z (C.descend j.2).pos hpos hsupp
    ν (suffixProjectionCovector Φ b o C j) v hv hu cv hcv hB ha hcn hW
    (by positivity : 0<(2:ℝ)^j.1.2.1) hrmin hK hL' hν hmin hsp hcap' j.1.2.1 le_rfl T
  have hmass : T*(ρ Y)^2=ENNReal.ofReal
    (Q j.1.1 (j.1.1+j.1.2.1)*((2:ℝ)^j.1.2.1)⁻¹*(ρ Y).toReal^2) := by
    have Hρ : ENNReal.ofReal ((ρ Y).toReal^2)=(ρ Y)^2 := by
      rw [ENNReal.ofReal_pow (by positivity : 0≤(ρ Y).toReal),ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← Hρ]
    exact (ENNReal.ofReal_mul (by positivity)).symm
  have hevent : ((suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap).good 0 j)ᶜ =
      {w | T*(ρ Y)^2<(ρ.prod ρ) {xy∈Y×ˢY |
        |suffixProjectionCovector Φ b o C j w (xy.1-xy.2)|≤W}} := by
    ext w
    simp only [suffixOriginalProjectionTests,fullAnchorProjectionTests,
      suffixProjectionDomain,hj,if_true,if_pos rfl,Set.mem_compl_iff,Set.mem_setOf_eq,Real.norm_eq_abs,not_le,
      hmass,Y,W]
  rw [hevent]
  exact H

end
end Falconer
