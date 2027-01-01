import Falconer.PlateTransverseRows
import Falconer.PlateTransverseCount

/-! Join the selected transverse normal and the frozen full coordinate
block to the quantitative nonlinear target-box diameter bound. -/
namespace Falconer
open Set Metric
noncomputable section
variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open scoped InnerProductSpace

theorem plate_frozen_square_lower
    (P : E →L[ℝ] E) (hp : P.comp P = P) (hs : ContinuousLinearMap.adjoint P = P)
    (D : E →L[ℝ] F) (A : E →L[ℝ] H) (n : E) (hn : ‖n‖ = 1)
    {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hcross : Δ ≤ ‖P n‖)
    (hblock : ∀ x, c*‖x-P x‖ ≤ ‖D x‖)
    (hD : ∀ x, ‖D x‖ ≤ ‖A x‖)
    (hrow : ∀ x, |⟪n,x⟫_ℝ| ≤ ‖A x‖)
    (hZ : ∀ x, ‖P x - ⟪‖P n‖⁻¹ • P n,P x⟫_ℝ • (‖P n‖⁻¹ • P n)‖ ≤ ‖A x‖) :
    ∀ x, (Δ/(2/c+2))*‖x‖ ≤ ‖A x‖ := by
  intro x
  have h := plate_frozen_full_map_inverse P hp hs D n x hn hc hΔ hΔ1 hcross
    (hblock x) (hD x) (hrow x) (hZ x)
  have h' := (le_div_iff₀ hΔ).mp h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2/c+2)).mpr
  simpa [mul_comm] using h'

/-- The actual full-map lower singular bound controls every pair in a
target box once the Taylor remainder is at most half that lower bound. -/
theorem plate_frozen_square_box_diameter
    (P : E →L[ℝ] E) (hp : P.comp P = P) (hs : ContinuousLinearMap.adjoint P = P)
    (D : E →L[ℝ] F) (A : E →L[ℝ] H) (n : E) (hn : ‖n‖ = 1)
    {c Δ r K : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hcross : Δ ≤ ‖P n‖)
    (hblock : ∀ x, c*‖x-P x‖ ≤ ‖D x‖)
    (hD : ∀ x, ‖D x‖ ≤ ‖A x‖)
    (hrow : ∀ x, |⟪n,x⟫_ℝ| ≤ ‖A x‖)
    (hZ : ∀ x, ‖P x - ⟪‖P n‖⁻¹ • P n,P x⟫_ℝ • (‖P n‖⁻¹ • P n)‖ ≤ ‖A x‖)
    (f : E → H) (U V : Set E)
    (hTaylor : ∀ x ∈ U, ∀ y ∈ U,
      ‖(f x-f y)-A (x-y)‖ ≤ (Δ/(2/c+2)/2)*‖x-y‖)
    (hV : V ⊆ U)
    (hbox : ∀ x ∈ V, ∀ y ∈ V, dist (f x) (f y) ≤ K*r) :
    ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ 2*K*r*(2/c+2)/Δ := by
  intro x hx y hy
  have h := plate_frozen_preimage_diameter f A U V
    (a:=Δ/(2/c+2)) (r:=r) (C:=K) (by positivity)
    (plate_frozen_square_lower P hp hs D A n hn hc hΔ hΔ1 hcross hblock hD hrow hZ)
    hTaylor hV hbox x hx y hy
  convert h using 1
  field_simp <;> simp [mul_comm]

end
end Falconer
