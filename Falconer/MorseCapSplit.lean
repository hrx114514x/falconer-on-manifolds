import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Exact cap/complement integral bookkeeping. The two cap errors and the
remote bound add; the one-branch version is the specialization with the
other cap contribution identically zero. -/
open Set MeasureTheory

namespace Falconer

theorem integral_two_morse_caps {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (χp χm : X → ℝ)
    (hp : Integrable (fun x => (χp x : ℂ) * f x) μ)
    (hm : Integrable (fun x => (χm x : ℂ) * f x) μ)
    (hr : Integrable (fun x => ((1 : ℂ) - χp x - χm x) * f x) μ) :
    (∫ x, f x ∂μ) = (∫ x, (χp x : ℂ) * f x ∂μ) +
      (∫ x, (χm x : ℂ) * f x ∂μ) + ∫ x, ((1 : ℂ) - χp x - χm x) * f x ∂μ := by
  let P : X → ℂ := fun x => (χp x : ℂ) * f x
  let Q : X → ℂ := fun x => (χm x : ℂ) * f x
  let R : X → ℂ := fun x => ((1 : ℂ) - χp x - χm x) * f x
  have he : f = (P + Q) + R := by
    funext x
    change f x = _ + _ + _
    dsimp [P,Q,R]
    ring
  calc
    _ = ∫ x, ((P + Q) + R) x ∂μ := congrArg (fun g => ∫ x, g x ∂μ) he
    _ = (∫ x, (P + Q) x ∂μ) + ∫ x, R x ∂μ := integral_add (hp.add hm) hr
    _ = _ := by rw [show (∫ x, (P + Q) x ∂μ) = (∫ x, P x ∂μ) + ∫ x, Q x ∂μ
                       from integral_add hp hm]

theorem morse_cap_integral_sum_error {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (χp χm : X → ℝ)
    (hp : Integrable (fun x => (χp x : ℂ) * f x) μ)
    (hm : Integrable (fun x => (χm x : ℂ) * f x) μ)
    (hr : Integrable (fun x => ((1 : ℂ) - χp x - χm x) * f x) μ)
    (Ip Im : ℂ) (εp εm εᵣ : ℝ)
    (hpE : ‖(∫ x, (χp x : ℂ) * f x ∂μ) - Ip‖ ≤ εp)
    (hmE : ‖(∫ x, (χm x : ℂ) * f x ∂μ) - Im‖ ≤ εm)
    (hᵣ : ‖∫ x, ((1 : ℂ) - χp x - χm x) * f x ∂μ‖ ≤ εᵣ) :
    ‖(∫ x, f x ∂μ) - (Ip + Im)‖ ≤ εp + εm + εᵣ := by
  rw [integral_two_morse_caps μ f χp χm hp hm hr]
  let P := ∫ x, (χp x : ℂ) * f x ∂μ
  let Q := ∫ x, (χm x : ℂ) * f x ∂μ
  let R := ∫ x, ((1 : ℂ) - χp x - χm x) * f x ∂μ
  change ‖P + Q + R - (Ip + Im)‖ ≤ _
  rw [show P + Q + R - (Ip + Im) = (P - Ip) + (Q - Im) + R by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hpE hmE)) hᵣ)

end Falconer
