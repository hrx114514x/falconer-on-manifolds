import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Schur's bound for the absolute adjoint-composition kernel. This
positive version avoids any L² operator completion: the actual pairing
is bounded using Tonelli and the scalar inequality 2ab ≤ a²+b². -/
open MeasureTheory
open scoped ENNReal
namespace Falconer
variable {X : Type*} [MeasurableSpace X]

theorem smoothPatch_schur_positive
    (μ : Measure X) [SFinite μ] (K : X × X → ℝ≥0∞) (hK : Measurable K)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ≥0∞)
    (hrow : ∀ x, ∫⁻ y, K (x,y) ∂μ ≤ M)
    (hcol : ∀ y, ∫⁻ x, K (x,y) ∂μ ≤ M) :
    ∫⁻ p, K p * ENNReal.ofReal (|f p.1| * |f p.2|) ∂(μ.prod μ) ≤
      M * ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ := by
  let a : X → ℝ≥0∞ := fun x => ENNReal.ofReal ((f x)^2)
  have ha : Measurable a := (hf.pow_const _).ennreal_ofReal
  let U : X × X → ℝ≥0∞ := fun p => K p * a p.1
  let V : X × X → ℝ≥0∞ := fun p => K p * a p.2
  have hU : Measurable U := hK.mul (ha.comp measurable_fst)
  have hV : Measurable V := hK.mul (ha.comp measurable_snd)
  have hboundU : ∫⁻ p, U p ∂(μ.prod μ) ≤ M * ∫⁻ x, a x ∂μ := by
    rw [lintegral_prod _ hU.aemeasurable, ← lintegral_const_mul _ ha]
    apply lintegral_mono
    intro x
    dsimp [U]
    rw [lintegral_mul_const _ (show Measurable (fun y => K (x,y)) from hK.comp measurable_prodMk_left)]
    exact mul_le_mul_right' (hrow x) _
  have hboundV : ∫⁻ p, V p ∂(μ.prod μ) ≤ M * ∫⁻ y, a y ∂μ := by
    rw [lintegral_prod_symm _ hV.aemeasurable, ← lintegral_const_mul _ ha]
    apply lintegral_mono
    intro y
    dsimp [V]
    rw [lintegral_mul_const _ (show Measurable (fun x => K (x,y)) from hK.comp measurable_prodMk_right)]
    exact mul_le_mul_right' (hcol y) _
  have hp (p : X × X) :
      K p * ENNReal.ofReal (|f p.1| * |f p.2|) ≤ (2:ℝ≥0∞)⁻¹ * (U p + V p) := by
    have hval : |f p.1| * |f p.2| ≤ ((f p.1)^2+(f p.2)^2)/2 := by
      nlinarith [sq_nonneg (|f p.1| - |f p.2|),sq_abs (f p.1),sq_abs (f p.2)]
    have h := mul_le_mul_left' (ENNReal.ofReal_le_ofReal hval) (K p)
    refine h.trans_eq ?_
    dsimp [U,V,a]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ)),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_ofNat,div_eq_mul_inv,mul_add]
    simp only [mul_add,add_mul]
    ac_rfl
  calc
    _ ≤ ∫⁻ p, (2:ℝ≥0∞)⁻¹ * (U p + V p) ∂(μ.prod μ) := lintegral_mono hp
    _ = (2:ℝ≥0∞)⁻¹ * ((∫⁻ p, U p ∂(μ.prod μ)) + ∫⁻ p, V p ∂(μ.prod μ)) := by
      rw [lintegral_const_mul _ (hU.add hV),lintegral_add_left hU]
    _ ≤ (2:ℝ≥0∞)⁻¹ * ((M * ∫⁻ x, a x ∂μ) + M * ∫⁻ x, a x ∂μ) :=
      mul_le_mul_left' (add_le_add hboundU hboundV) _
    _ = M * ∫⁻ x, a x ∂μ := by
      rw [←two_mul,←mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

end Falconer
