import Falconer.RenScalarLiConfiguration

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

theorem renLiCollisionLambda_pos {η : ℝ} (hη : 0<η) (J : ℕ) :
    0<renLiCollisionLambda η J := by unfold renLiCollisionLambda; positivity

theorem renLiCollisionD_pos {b : ℝ} (hb : 0<b) : 0<renLiCollisionD b := by
  unfold renLiCollisionD
  have H := Int.ceil_nonneg (inv_nonneg.mpr hb.le)
  exact_mod_cast (show 0<(2*⌈b⁻¹⌉+3).toNat by omega)

theorem renLiCollisionRho_pos {η b : ℝ} (hη : 0<η) (hb : 0<b) (J : ℕ) :
    0<renLiCollisionRho η b J := by
  unfold renLiCollisionRho
  have H : 0<(((2*⌈2*(2/b+2)⌉+3).toNat):ℝ) := by
    have H' := Int.ceil_nonneg (show 0≤2*(2/b+2) by positivity)
    exact_mod_cast (show 0<(2*⌈2*(2/b+2)⌉+3).toNat by omega)
  have hL := renLiCollisionLambda_pos hη J
  positivity

theorem renLiCollisionL_pos {η b E : ℝ} (hη : 0<η) (hb : 0<b) (hE : 0<E) (J : ℕ) :
    0<renLiCollisionL η b E J := by
  unfold renLiCollisionL
  have hL := renLiCollisionLambda_pos hη J
  have hD := renLiCollisionD_pos hb
  have hρ := renLiCollisionRho_pos hη hb J
  positivity

theorem renLiCollisionL_scale (η b E : ℝ) (J : ℕ) :
    renLiCollisionL η b E J=renLiCollisionL η b 1 J/E := by
  unfold renLiCollisionL
  rw [mul_one,div_div]

theorem renLiCollisionU_scale {η b E : ℝ} (hη : 0<η) (hb : 0<b) (hE : 0<E) (J : ℕ) :
    renLiCollisionU η b E J=renLiCollisionU η b 1 J/E := by
  unfold renLiCollisionU
  rw [mul_one]
  let lam := renLiCollisionLambda η J
  let D := renLiCollisionD b
  have hL : 0<lam := renLiCollisionLambda_pos hη J
  have hD : 0<D := renLiCollisionD_pos hb
  have H : (50/(lam*E))*(10*D/(lam*E))=((50/lam)*(10*D/lam))/E^2 := by ring
  rw [H,Real.sqrt_div (by positivity),Real.sqrt_sq hE.le]
  ring

theorem renLiCollisionW_scale (H : ℕ) {η b E : ℝ} (hη : 0<η) (hb : 0<b) (hE : 0<E) (J : ℕ) :
    renLiCollisionW H η b E J=renLiCollisionW H η b 1 J/E := by
  unfold renLiCollisionW
  rw [renLiCollisionU_scale hη hb hE J,renLiCollisionL_scale η b E J]
  have hL : 0<renLiCollisionL η b 1 J := renLiCollisionL_pos hη hb zero_lt_one J
  field_simp [hE.ne',hL.ne']
  ring

/-- Every mixed-sum growth budget is independent of the magnitude of
the original self-collision after the exact homogeneous cancellation. -/
theorem renLiCollision_growth_budget_scale (H : ℕ) {η b E K : ℝ}
    (hη : 0<η) (hb : 0<b) (hE : 0<E) (J : ℕ) :
    (renSliceRuzsaCost 1*(renLiCollisionW H η b E J)^2≤K*(renLiCollisionL η b E J)^2 ∧
      renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*(renLiCollisionW H η b E J)^4≤
        K*(renLiCollisionL η b E J)^4) ↔
    (renSliceRuzsaCost 1*(renLiCollisionW H η b 1 J)^2≤K*(renLiCollisionL η b 1 J)^2 ∧
      renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*(renLiCollisionW H η b 1 J)^4≤
        K*(renLiCollisionL η b 1 J)^4) := by
  rw [renLiCollisionW_scale H hη hb hE J,renLiCollisionL_scale η b E J]
  simp_rw [div_pow,←mul_div_assoc]
  exact and_congr (div_le_div_iff_of_pos_right (pow_pos hE 2)) (div_le_div_iff_of_pos_right (pow_pos hE 4))

end
end Falconer
