import Falconer.CompactSchwartzAmplitude
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! One fixed cutoff equal to one on the normalized spatial support,
with a uniform polynomial majorant for its Fourier transform. -/
open MeasureTheory Metric Set
open scoped ContDiff SchwartzMap FourierTransform
namespace Falconer
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem exists_fixedSpatialSmoothingCutoff :
    ∃ χ : 𝓢(V,ℂ), ∀ x : V, ‖x‖ ≤ 1 → χ x = 1 := by
  let β : ContDiffBump (0:V) := ⟨1,2,by norm_num,by norm_num⟩
  let f : V → ℂ := fun x => (β x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hs : Function.support f = Function.support (⇑β) := by
    ext x
    simp [f,Function.mem_support]
  have hc : HasCompactSupport f := by
    unfold HasCompactSupport tsupport
    rw [hs]
    exact β.hasCompactSupport
  refine ⟨compactSchwartzAmplitude f hf hc, fun x hx => ?_⟩
  have hb : x ∈ closedBall (0:V) β.rIn := by simpa [mem_closedBall,dist_zero_right,β] using hx
  simp [f,β.one_of_mem_closedBall hb]

theorem exists_fixedSpatialSmoothingCutoff_radius (R : ℝ) (hR : 0 < R) :
    ∃ χ : 𝓢(V,ℂ), ∀ x : V, ‖x‖ ≤ R → χ x = 1 := by
  let β : ContDiffBump (0:V) := ⟨R,2*R,hR,by linarith⟩
  let f : V → ℂ := fun x => (β x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hs : Function.support f = Function.support (⇑β) := by
    ext x
    simp [f,Function.mem_support]
  have hc : HasCompactSupport f := by
    unfold HasCompactSupport tsupport
    rw [hs]
    exact β.hasCompactSupport
  refine ⟨compactSchwartzAmplitude f hf hc, fun x hx => ?_⟩
  have hb : x ∈ closedBall (0:V) β.rIn := by simpa [mem_closedBall,dist_zero_right,β] using hx
  simp [f,β.one_of_mem_closedBall hb]

/-- The Fourier transform of the fixed cutoff is bounded by a fixed
inverse polynomial. For near frequencies use order zero; for far
frequencies use the selected Schwartz seminorm. -/
theorem fixedSpatialSmoothingCutoff_decay
    (χ : 𝓢(V,ℂ)) (m : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ x : V, ‖(𝓕 χ) x‖ ≤ A*(1+‖x‖)⁻¹^m := by
  let f := SchwartzMap.fourierTransformCLM ℂ χ
  let C₀ := SchwartzMap.seminorm ℝ 0 0 f
  let Cₘ := SchwartzMap.seminorm ℝ m 0 f
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _
  have hCₘ : 0 ≤ Cₘ := apply_nonneg _ _
  refine ⟨(2:ℝ)^m*(C₀+Cₘ),by positivity,fun x => ?_⟩
  have h₀ : ‖f x‖ ≤ C₀ := by
    simpa [C₀] using SchwartzMap.norm_pow_mul_le_seminorm ℝ f 0 x
  have hₘ : ‖x‖^m*‖f x‖ ≤ Cₘ := by
    simpa [Cₘ] using SchwartzMap.norm_pow_mul_le_seminorm ℝ f m x
  change ‖f x‖ ≤ _
  have hp : 0 < (1+‖x‖ : ℝ) := by positivity
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  by_cases hx : ‖x‖ ≤ 1
  · have h : (1+‖x‖)^m ≤ (2:ℝ)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ C₀ * (2:ℝ)^m := mul_le_mul h₀ h (by positivity) hC₀
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m) hCₘ]
  · have h : (1+‖x‖)^m ≤ (2*‖x‖)^m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ‖f x‖ * (2*‖x‖)^m := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = (2:ℝ)^m * (‖x‖^m*‖f x‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hₘ.trans (by linarith)) (by positivity)

end
end Falconer
