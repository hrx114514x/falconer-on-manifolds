import Mathlib
import Falconer.CommonPhase

/-! Local positive suffix Taylor transfer. The second endpoint
covector is the same distance first variation as in the common
phase. A frozen actual witness, not a separately selected angle
for each endpoint, determines the linear projection. -/
open Set Metric
open scoped ContDiff
namespace Falconer

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The full derivative perturbation yields the exact Taylor error
from the same signed endpoint covector. -/
theorem suffix_linearization_from_covector
    {D : E → ℝ} {B : E → W → E →L[ℝ] ℝ} {w : E → W}
    {U : Set E} (hU : Convex ℝ U) {z y : E} (hz : z ∈ U) (hy : y ∈ U)
    (w₀ : W) {r K L : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hball : ∀ x ∈ U, ‖x-z‖ ≤ r)
    (hd : ∀ x ∈ U, HasFDerivAt D (-B x (w x)) x)
    (hphase : ∀ x ∈ U, ‖B x (w x)-B z w₀‖ ≤ K*(‖x-z‖+‖w x-w₀‖))
    (hw : ∀ x ∈ U, ‖w x-w₀‖ ≤ L*r) :
    |D y-(D z-B z w₀ (y-z))| ≤ K*(1+L)*r^2 := by
  let f : E → ℝ := fun x => D x+B z w₀ (x-z)
  have hf (x : E) (hx : x ∈ U) :
      HasFDerivAt f (-B x (w x)+B z w₀) x :=
    (hd x hx).add ((B z w₀).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z))
  have hfd (x : E) (hx : x ∈ U) : ‖fderiv ℝ f x‖ ≤ K*(1+L)*r := by
    rw [(hf x hx).fderiv,show -B x (w x)+B z w₀ = -(B x (w x)-B z w₀) by abel,norm_neg]
    calc
      _ ≤ K*(‖x-z‖+‖w x-w₀‖) := hphase x hx
      _ ≤ K*(r+L*r) := mul_le_mul_of_nonneg_left (add_le_add (hball x hx) (hw x hx)) hK
      _ = _ := by ring
  have H := hU.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hf x hx).differentiableAt) hfd hz hy
  calc
    _ = ‖f y-f z‖ := by simp [f,Real.norm_eq_abs]; ring_nf
    _ ≤ K*(1+L)*r*‖y-z‖ := H
    _ ≤ _ := by rw [pow_two,← mul_assoc]; exact mul_le_mul_of_nonneg_left (hball y hy) (by positivity)

/-- In cell depth units, the endpoint displacement costs 2^-p
and the common witness angular error costs 2^(a-p). The Taylor
error is therefore of the required order 2^(a-2p). -/
theorem suffix_linearization_depth_scale
    {D : E → ℝ} {B : E → W → E →L[ℝ] ℝ} {w : E → W}
    {U : Set E} (hU : Convex ℝ U) {z y : E} (hz : z ∈ U) (hy : y ∈ U)
    (w₀ : W) (a p : ℕ) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hball : ∀ x ∈ U, ‖x-z‖ ≤ (2:ℝ)^(-(p:ℝ)))
    (hd : ∀ x ∈ U, HasFDerivAt D (-B x (w x)) x)
    (hphase : ∀ x ∈ U, ‖B x (w x)-B z w₀‖ ≤ K*(‖x-z‖+‖w x-w₀‖))
    (hw : ∀ x ∈ U, ‖w x-w₀‖ ≤ L*(2:ℝ)^((a:ℝ)-p)) :
    |D y-(D z-B z w₀ (y-z))| ≤ K*(1+L)*(2:ℝ)^((a:ℝ)-2*p) := by
  let r := (2:ℝ)^(-(p:ℝ))
  have hr : 0 ≤ r := by positivity
  have H := suffix_linearization_from_covector hU hz hy w₀ hr hK
    (show 0 ≤ L*(2:ℝ)^(a:ℝ) by positivity) hball hd hphase ?_
  · refine H.trans ?_
    have ha : 1 ≤ (2:ℝ)^(a:ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
    have he : (2:ℝ)^((a:ℝ)-2*p) = (2:ℝ)^(a:ℝ)*r^2 := by
      unfold r
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      push_cast
      ring
    rw [he]
    have H' : 1+L*(2:ℝ)^(a:ℝ) ≤ (1+L)*(2:ℝ)^(a:ℝ) := by nlinarith
    calc
      _ ≤ K*((1+L)*(2:ℝ)^(a:ℝ))*r^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' hK) (sq_nonneg _)
      _ = _ := by ring
  · intro x hx
    simpa only [r,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),mul_assoc]
      using hw x hx

/-- The strict suffix condition makes the Taylor error fit the fine
collision width without one additional power of R. -/
theorem suffix_depth_taylor_error_le (a p t : ℕ) (h : a+t ≤ 2*p) :
    (2:ℝ)^((a:ℝ)-2*p) ≤ (2:ℝ)^(-(t:ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have H : (a:ℝ)+t ≤ 2*p := by exact_mod_cast h
  linarith

/-- Replacing the two distance values by their translated frozen
projection retains a collision only within the increased fixed
tolerance. The offset D(x,z)-D(x',z) is unrestricted. -/
theorem suffix_collision_translated {D₁ D₂ A₁ A₂ p₁ p₂ ε C B : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h₁ : |D₁-(A₁-p₁)| ≤ B*ε) (h₂ : |D₂-(A₂-p₂)| ≤ B*ε)
    (hnear : |D₁-D₂| ≤ C*ε) :
    |(p₁-p₂)-(A₁-A₂)| ≤ (C+2*B)*ε := by
  have he : (p₁-p₂)-(A₁-A₂) = -(D₁-D₂)+(D₁-(A₁-p₁))-(D₂-(A₂-p₂)) := by ring
  rw [he]
  calc
    _ ≤ |-(D₁-D₂)+(D₁-(A₁-p₁))|+|D₂-(A₂-p₂)| := by
      have H := abs_add_le (-(D₁-D₂)+(D₁-(A₁-p₁))) (-(D₂-(A₂-p₂)))
      rw [abs_neg,← sub_eq_add_neg] at H
      exact H
    _ ≤ (|-(D₁-D₂)|+|D₁-(A₁-p₁)|)+|D₂-(A₂-p₂)| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ (C*ε+B*ε)+B*ε := by rw [abs_neg]; exact add_le_add (add_le_add hnear h₁) h₂
    _ = _ := by ring

end Falconer
