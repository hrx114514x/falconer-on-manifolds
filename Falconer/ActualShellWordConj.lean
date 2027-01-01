import Falconer.ActualShellWordEnergyInputs
open Set
open scoped ContDiff
namespace Falconer
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem directionalWord_const_conj (axis : I→E) (w : List I) (f : E→ℂ)
    (hf : ContDiff ℝ ∞ f) :
    directionalWord (fun i _ => axis i) w (fun x => star (f x)) =
      fun x => star (directionalWord (fun i _ => axis i) w f x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    ext x
    simp only [directionalWord,ih]
    have h := (contDiff_directionalWord (fun i _ => axis i) (fun _ => contDiff_const) w f hf).differentiable (by simp) x
    change fderiv ℝ ((Complex.conjCLE : ℂ→L[ℝ] ℂ) ∘ directionalWord (fun i _ => axis i) w f) x (axis i) = _
    rw [((Complex.conjCLE : ℂ→L[ℝ] ℂ).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
    rfl

theorem normalizedEndpointWord_conj (axis : I→E) (w : List I) (f : E→ℂ)
    (hf : ContDiff ℝ ∞ f) (W : ℝ) (x : E) :
    normalizedEndpointWord axis w (fun z => star (f z)) W x =
      star (normalizedEndpointWord axis w f W x) := by
  unfold normalizedEndpointWord
  rw [directionalWord_const_conj axis w f hf]
  simp [star_div₀]
end
end Falconer
