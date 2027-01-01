import Falconer.RenScalarMixedEnergy

namespace Falconer
noncomputable section
open Set Finset MeasureTheory
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000
variable {ι : Type*} [Fintype ι]

theorem renMixedEnergy_le_energy (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    {T : ℝ} (hT : 0≤T) :
    renMixedEnergy w x T≤renScalarEnergy w x T := by
  unfold renMixedEnergy renScalarEnergy
  apply intervalIntegral.integral_mono_on hT
  · apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro i _
    exact (continuous_const.mul ((renFiniteChar_continuous w x).norm.pow 2)).mul
      (((renFiniteChar_continuous w x).comp (continuous_id.mul continuous_const)).norm.pow 2)
  · exact ((renFiniteChar_continuous w x).norm.pow _).intervalIntegrable _ _
  · intro ξ _
    calc
      _ ≤ ∑i,w i*‖renFiniteChar w x ξ‖^2*1 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (sq_nonneg _))
        exact pow_le_one₀ (norm_nonneg _) (renFiniteChar_norm_le w x hw ht _)
      _ = _ := by simp [←Finset.sum_mul,ht]

theorem renScalarMoment_step_low (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) {T β : ℝ} (hT : 0<T) :
    let u := renDifferenceSumWeight w r
    let p := renDifferenceSumValue x r
    let v := renDifferenceSumWeight (renPairWeight w) r
    let q := renDifferenceSumValue (renPairProd x) r
    let σ := renMixWeight u v
    let z := renMixValue p q
    renCollisionMass σ z T⁻¹ 0≤T^(β-1) →
    renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T ≤
      256*(∑' j : ℤ,TranslatedBinCollision.offsetWeight j)*T^β := by
  dsimp only
  let u := renDifferenceSumWeight w r
  let p := renDifferenceSumValue x r
  let v := renDifferenceSumWeight (renPairWeight w) r
  let q := renDifferenceSumValue (renPairProd x) r
  let σ := renMixWeight u v
  let z := renMixValue p q
  have hu : ∀p,0≤u p := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg w hw) _
  have hv : ∀p,0≤v p := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg _ (renPairWeight_nonneg w hw)) _
  have hut : ∑p,u p=1 := renFiniteSumWeight_total _ (renPairWeight_total w ht) _
  have hvt : ∑p,v p=1 := renFiniteSumWeight_total _ (renPairWeight_total _ (renPairWeight_total w ht)) _
  have hσ := renMixWeight_nonneg u v hu hv
  have hσt := renMixWeight_total u v hut hvt
  intro hlow
  have H : renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T≤32*renMixedEnergy σ z T := by
    unfold renScalarMoment renMixedEnergy
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT.le
    · exact ((renFiniteChar_continuous _ _).norm.pow _).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      apply continuous_const.mul
      apply continuous_finset_sum
      intro p _
      exact (continuous_const.mul ((renFiniteChar_continuous σ z).norm.pow 2)).mul
        (((renFiniteChar_continuous σ z).comp (continuous_id.mul continuous_const)).norm.pow 2)
    · intro ξ _
      exact renFiniteChar_mixedIteration w x hw ht r ξ
  let C := ∑' j : ℤ,TranslatedBinCollision.offsetWeight j
  have hC : 0≤C := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  have H' := (renMixedEnergy_le_energy σ z hσ hσt hT.le).trans (renScalarEnergy_collision σ z hσ hT).2
  apply H.trans
  apply (mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ)≤32)).trans
  calc
    _ ≤ 32*(8*C*T*T^(β-1)) := by gcongr
    _ = _ := by
      have he : T*T^(β-1)=T^β := by
        calc
          _ = T^(1:ℝ)*T^(β-1) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hT]; congr 1; ring
      calc
        _ = 256*C*(T*T^(β-1)) := by ring
        _ = _ := by rw [he]

theorem renScalarMoment_nonneg (w x : ι→ℝ) (r : ℕ) {T : ℝ} (hT : 0≤T) :
    0≤renScalarMoment w x r T :=
  intervalIntegral.integral_nonneg hT (fun ξ _=>pow_nonneg (norm_nonneg _) _)

theorem renScalarMoment_le_bandwidth (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (r : ℕ) {T : ℝ} (hT : 0≤T) :
    renScalarMoment w x r T≤T := by
  unfold renScalarMoment
  calc
    _ ≤ ∫ ξ in (0:ℝ)..T,(1:ℝ) := intervalIntegral.integral_mono_on hT
      (((renFiniteChar_continuous _ _).norm.pow _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun ξ _=>pow_le_one₀ (norm_nonneg _)
        (renFiniteChar_norm_le w x hw ht ξ))
    _ = _ := by simp

end
end Falconer
