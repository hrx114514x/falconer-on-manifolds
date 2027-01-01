import Falconer.RenScalarFiniteFejer
import Falconer.TranslatedBinCollision
import Falconer.ActualConditionalProjection

namespace Falconer
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

def renAtomLaw (w x : ι→ℝ) : Measure ℝ :=
  Measure.sum (fun i=>ENNReal.ofReal (w i) • Measure.dirac (x i))

theorem renAtomLaw_lintegral (w x : ι→ℝ) {f : ℝ→ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂renAtomLaw w x = ∑i,ENNReal.ofReal (w i)*f (x i) := by
  rw [renAtomLaw,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hf,tsum_fintype,smul_eq_mul]

theorem renAtomLaw_finitemeasure (w x : ι→ℝ) : IsFiniteMeasure (renAtomLaw w x) := by
  constructor
  rw [←lintegral_one,renAtomLaw_lintegral w x measurable_const]
  simp

theorem renAtomLaw_pair (w x : ι→ℝ) {f : ℝ×ℝ→ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(renAtomLaw w x).prod (renAtomLaw w x) =
      ∑i,∑j,ENNReal.ofReal (w i)*ENNReal.ofReal (w j)*f (x i,x j) := by
  letI := renAtomLaw_finitemeasure w x
  rw [lintegral_prod _ hf.aemeasurable]
  rw [renAtomLaw_lintegral _ _ (hf.lintegral_prod_right')]
  apply Finset.sum_congr rfl
  intro i _
  rw [renAtomLaw_lintegral w x (f:=fun y => f (x i,y)) (hf.comp measurable_prodMk_left),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def renCollisionMass (w x : ι→ℝ) (h a : ℝ) :=
  ∑ i,∑j, if |x i-x j-a|≤h then w i*w j else 0

theorem renCollisionMass_nonneg (w x : ι→ℝ) (hw : ∀i,0≤w i) (h a : ℝ) :
    0≤renCollisionMass w x h a := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact mul_nonneg (hw _) (hw _)
  · exact le_rfl

theorem renAtomLaw_collision (w x : ι→ℝ) (hw : ∀i,0≤w i) (h C a : ℝ) :
    (renAtomLaw w x).prod (renAtomLaw w x) (TranslatedBinCollision.collision h C a) =
      ENNReal.ofReal (renCollisionMass w x (C*h) a) := by
  have hs := TranslatedBinCollision.measurableSet_collision h C a
  rw [←lintegral_indicator_one hs,renAtomLaw_pair w x (f:=(TranslatedBinCollision.collision h C a).indicator (1:ℝ×ℝ→ℝ≥0∞)) (measurable_const.indicator hs)]
  unfold renCollisionMass
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases H : |x i-x j-a|≤C*h
      · simp [H,TranslatedBinCollision.collision,ENNReal.ofReal_mul (hw i)]
      · simp [H,TranslatedBinCollision.collision]
    · intro j _
      split
      · exact mul_nonneg (hw _) (hw _)
      · exact le_rfl
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hw _) (hw _)
    · exact le_rfl

/-- Shift-uniform collision bound preserving the exact finite law.
The arbitrary shift is not a new sample or a density. -/
theorem renCollisionMass_shift_bound (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h C : ℝ} (hh : 0<h) (hC : 0≤C) (a : ℝ) :
    renCollisionMass w x (C*h) a ≤
      ((2*⌈C⌉+3).toNat:ℝ)*renCollisionMass w x h 0 := by
  let μ := renAtomLaw w x
  letI := renAtomLaw_finitemeasure w x
  have H := TranslatedBinCollision.collision_cross_bound (a:=a) hh hC μ μ
  dsimp [μ] at H
  rw [renAtomLaw_collision _ _ hw,renAtomLaw_collision _ _ hw,one_mul,
    ←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at H
  norm_num at H
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (renCollisionMass_nonneg w x hw _ _))).mp H

end
end Falconer
