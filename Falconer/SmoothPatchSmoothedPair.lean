import Falconer.SmoothPatchOperatorPair
import Falconer.SmoothPatchSignedSmoothing

/-! Actual independent signed smoothings on both chart restrictions have
the normalized radial squared-energy bound, conditional only on the
polynomial bound for the actual adjoint kernel of the chosen amplitude.
The smoothing energy is derived rather than separately postulated. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
variable {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]

theorem smoothPatch_smoothed_pair_energy
    (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (σ : Measure E) [σ.IsAddHaarMeasure] (η : Measure Y) [η.IsAddHaarMeasure]
    (K : SchwartzMap E ℂ) (L : SchwartzMap Y ℂ)
    (S : Set E) (T : Set Y) (hS : σ S < ⊤) (hT : η T < ⊤)
    (k : ℕ) (hkE : Module.finrank ℝ E = k) (hkY : Module.finrank ℝ Y = k)
    (s B₁ B₂ : ℝ) (hs : 0 ≤ s) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hF₁ : ∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s))
    (hF₂ : ∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s))
    (A : ℝ → ((Y × ℝ) × E) → ℂ)
    (hA : ∀ R, Measurable (A R))
    (M : ℝ) (hM : 0 ≤ M) (hAb : ∀ R q, ‖A R q‖ ≤ M)
    (hAzero : ∀ R v u, u ∉ S → A R (v,u) = 0)
    (m C : ℝ) (hm : (k:ℝ) < m) (hC : 0 ≤ C)
    (hK : ∀ R > 0, ∀ x ∈ S, ∀ y ∈ S,
      ‖smoothPatchAdjointKernel ((η.restrict T).prod
        (volume.restrict (Ioc ((1:ℝ)/2) 2))) (A R) (x,y)‖ ≤
      C*(1+R*dist x y)^(-m)) :
    ∃ D ≥ (0:ℝ), ∀ R > 0,
      (∫⁻ t in Ioc ((1:ℝ)/2) 2,
        ‖∫ v, smoothPatchOperator (σ.restrict S) (A R)
          (smoothPatchSignedDensity μ K R) (v,t) * smoothPatchSignedDensity ν L R v ∂η.restrict T‖ₑ^2)
        ≤ ENNReal.ofReal (D*R^((k:ℝ)-2*s)) := by
  obtain ⟨_, L₁, D₁, _, hL₁, hD₁, hsm₁⟩ :=
    smoothPatch_schwartz_signed_smoothing μ σ K s B₁ hs hB₁ hF₁
  obtain ⟨_, _, D₂, _, _, hD₂, hsm₂⟩ :=
    smoothPatch_schwartz_signed_smoothing ν η L s B₂ hs hB₂ hF₂
  let P := C*(σ (ball 0 1)).toReal*(2:ℝ)^(k:ℝ)/(1-(2:ℝ)^((k:ℝ)-m))
  have hden : 0 < 1-(2:ℝ)^((k:ℝ)-m) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2:ℝ)) (by linarith : (k:ℝ)-m < 0)
    linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let D := P*(D₁*μ.real univ)*(D₂*ν.real univ)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro R hR
  letI : IsFiniteMeasure (η.restrict T) := ⟨by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]⟩
  let ρ := volume.restrict (Ioc ((1:ℝ)/2) 2)
  letI : IsFiniteMeasure ρ := ⟨by
    dsimp [ρ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hconv (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ^2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm_eq_enorm]
  have hμ : μ univ = ENNReal.ofReal (μ.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hν : ν univ = ENNReal.ofReal (ν.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hb₁ : (∫⁻ x, ‖smoothPatchSignedDensity μ K R x‖ₑ^2 ∂σ.restrict S) ≤
      ENNReal.ofReal ((D₁*μ.real univ)*R^((k:ℝ)-s)) := by
    have hh := (hsm₁ R hR).2.2
    rw [hkE,hμ,← ENNReal.ofReal_mul (by positivity),mul_right_comm] at hh
    simp only [hconv] at hh
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hh
  have hb₂ : (∫⁻ x, ‖smoothPatchSignedDensity ν L R x‖ₑ^2 ∂η.restrict T) ≤
      ENNReal.ofReal ((D₂*ν.real univ)*R^((k:ℝ)-s)) := by
    have hh := (hsm₂ R hR).2.2
    rw [hkY,hν,← ENNReal.ofReal_mul (by positivity),mul_right_comm] at hh
    simp only [hconv] at hh
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hh
  have H := smoothPatch_pair_adjoint_radial σ (η.restrict T) ρ S hS (A R) (hA R)
    (smoothPatchSignedDensity μ K R) (smoothPatch_signed_density_measurable μ K K.continuous R)
    (smoothPatchSignedDensity ν L R) (smoothPatch_signed_density_measurable ν L L.continuous R)
    M (L₁*R^((k:ℝ)-s)) hM (by positivity) (hAb R) (by simpa [hkE] using (hsm₁ R hR).1)
    (hAzero R) R m C hR (by simpa [hkE] using hm) hC (hK R hR)
    _ _ hb₁ hb₂ ENNReal.ofReal_ne_top
  rw [hkE] at H
  change _ ≤ ENNReal.ofReal ((D₂*ν.real univ)*R^((k:ℝ)-s)) *
    (ENNReal.ofReal (P*R^(-(k:ℝ))) * ENNReal.ofReal ((D₁*μ.real univ)*R^((k:ℝ)-s))) at H
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ P*R^(-(k:ℝ))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (D₂*ν.real univ)*R^((k:ℝ)-s))] at H
  have hpow := smoothPatch_operator_exponent R (k:ℝ) s P (D₁*μ.real univ) (D₂*ν.real univ) hR
  have he : (D₂*ν.real univ)*R^((k:ℝ)-s) *
      (P*R^(-(k:ℝ)) * ((D₁*μ.real univ)*R^((k:ℝ)-s))) =
      D*R^((k:ℝ)-2*s) := by
    rw [← hpow]
    ring
  rw [he] at H
  exact H

end Falconer
