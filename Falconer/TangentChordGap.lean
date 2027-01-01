import Falconer.AngularFlatSeparation
import Falconer.ZoomAngularGradient

/-! Sharp two-cap chord separation tested by a single tangent vector.
No division by the length of that test vector is needed. -/
open Set
open scoped InnerProductSpace ContDiff

namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def flatChordTest (θ q : E) : E :=
  θ - ⟪θ,q⟫_ℝ • q

theorem flatChordTest_tangent {θ q : E} (hq : ‖q‖ = 1) :
    ⟪q,flatChordTest θ q⟫_ℝ = 0 := by
  rw [flatChordTest, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hq, one_pow, mul_one, real_inner_comm θ q, sub_self]

theorem flatChordTest_flat_apply {θ q : E} (hθ : ‖θ‖ = 1) (hq : ‖q‖ = 1) :
    ⟪θ,flatChordTest θ q⟫_ℝ = ‖flatChordTest θ q‖ ^ 2 := by
  rw [flatChordTest, flat_projection_norm_sq hθ hq, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hθ, one_pow]
  ring

theorem flatChordTest_sq_lower {θ q : E} (hθ : ‖θ‖ = 1) (hq : ‖q‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hp : ρ ≤ ‖q - θ‖) (hm : ρ ≤ ‖q + θ‖) :
    ρ^2 * (1 - ρ^2/4) ≤ ‖flatChordTest θ q‖^2 := by
  have hps := pow_le_pow_left₀ hρ hp 2
  have hms := pow_le_pow_left₀ hρ hm 2
  rw [norm_sub_sq_real, hq,hθ, real_inner_comm θ q] at hps
  rw [norm_add_sq_real, hq,hθ, real_inner_comm θ q] at hms
  have hab : |⟪θ,q⟫_ℝ| ≤ 1 - ρ^2/2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at hs
  rw [flatChordTest, flat_projection_norm_sq hθ hq]
  nlinarith

/-- A bound on only tangent directions suffices. The estimate gives a
positive directional derivative with a quantitative margin even at the
closed cap thresholds. -/
theorem tangentChordGap_positive {θ q : E} (hθ : ‖θ‖ = 1) (hq : ‖q‖ = 1)
    {ρ η : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hp : ρ ≤ ‖q - θ‖)
    (hm : ρ ≤ ‖q + θ‖) (hη : η ≤ ρ/4) (L : E →L[ℝ] ℝ)
    (herr : ∀ v : E, ⟪q,v⟫_ℝ = 0 → |L v - ⟪θ,v⟫_ℝ| ≤ η * ‖v‖) :
    ρ^2/8 ≤ L (flatChordTest θ q) := by
  let v := flatChordTest θ q
  have hsq : ρ^2 * (1 - ρ^2/4) ≤ ‖v‖^2 := flatChordTest_sq_lower hθ hq hρ.le hp hm
  have hρsq := pow_le_pow_left₀ hρ.le hρ₁ 2
  have hh : ρ^2/4 ≤ ‖v‖^2 := by
    have hscale := mul_le_mul_of_nonneg_left (show (1/4:ℝ) ≤ 1 - ρ^2/4 by nlinarith [hρsq]) (sq_nonneg ρ)
    nlinarith
  have hv : ρ/2 ≤ ‖v‖ := by
    by_contra! hn
    have hs := sq_lt_sq' (show - (ρ/2) < ‖v‖ by linarith [norm_nonneg v]) hn
    nlinarith [hs]
  have he := (abs_le.mp (herr v (flatChordTest_tangent hq))).1
  rw [flatChordTest_flat_apply hθ hq] at he
  have ht : η * ‖v‖ ≤ (‖v‖ / 2) * ‖v‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  nlinarith

/-- Scalar endpoint smoke for the sharp chord factor and a quarter-radius error. -/
example : 0 < (1 : ℝ)^2 * (1 - 1^2/4) - (1/4) * (Real.sqrt 3/2) := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  nlinarith [Real.sqrt_nonneg 3]


/-- On the extended zoom collar the tested covector has the same uniform
margin, including at zero displacement. -/
theorem zoomAngular_tangentChordGap [CompleteSpace E] [FiniteDimensional ℝ E]
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Set.Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    {K : Set (AngularSegmentInput E)} (hK : IsCompact K)
    (hKV : K ⊆ angularSegmentDomain O B)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ ε > (0 : ℝ), ∀ e, |e| < ε → ∀ p ∈ K, ‖p.1.1‖ = 1 → ‖p.2.2‖ = 1 →
      ρ ≤ ‖p.1.1 - p.2.2‖ → ρ ≤ ‖p.1.1 + p.2.2‖ →
      ρ^2/8 ≤ fderiv ℝ (fun q => zoomSegmentPhase Ψ (e,((q,p.1.2),p.2))) p.1.1
        (flatChordTest p.2.2 p.1.1) := by
  obtain ⟨ε,hε,H⟩ := zoomAngularGradient_uniform_flat hδ hO hB hcB hΨ hflat hK hKV
    (show 0 < ρ/4 by positivity)
  refine ⟨ε,hε,?_⟩
  intro e he p hp hq hθ hn hs
  apply tangentChordGap_positive hθ hq hρ hρ₁ hn hs (η := ρ/4) le_rfl
  intro v hv
  have h := (abs_real_inner_le_norm
    (zoomAngularGradient Ψ e p - flatChordTest p.2.2 p.1.1) v).trans
    (mul_le_mul_of_nonneg_right (H e he p hp hq).le (norm_nonneg _))
  have heq : ⟪flatChordTest p.2.2 p.1.1,v⟫_ℝ = ⟪p.2.2,v⟫_ℝ := by
    rw [flatChordTest,inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]
  rw [inner_sub_left,heq,zoomAngularGradient,InnerProductSpace.toDual_symm_apply] at h
  exact h

end Falconer
