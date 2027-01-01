import Falconer.RenFinnerFinite

/-! Finite Finner with counting measure, and complementary-address Hölder.
This is the dimension-free one-step inequality underlying the nonendpoint
near-axis multilinear Kakeya grid induction. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000

variable {X Z : Type*} [Fintype X] [Fintype Z] [Nonempty X]
variable [MeasurableSpace X] [MeasurableSingletonClass X]
variable [MeasurableSpace Z] [MeasurableSingletonClass Z]

def renGridDelete {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → X) : Fin n → X :=
  fun j => x (i.succAbove j)

theorem renPiMeasure_count (n : ℕ) :
    renPiMeasure (Measure.count : Measure X) n = Measure.count := by
  apply Measure.ext_of_singleton
  intro a
  rw [← Set.univ_pi_singleton a,renPiMeasure,Measure.pi_pi]
  rw [Set.univ_pi_singleton]
  simp

theorem renGridDelete_count (n : ℕ) (i : Fin (n+1)) (g : (Fin n → X) → ℝ≥0∞) :
    (∑ x : Fin (n+1) → X, g (renGridDelete i x)) =
      (Fintype.card X : ℝ≥0∞)*∑ z : Fin n → X, g z := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
  have h (x : Fin (n+1) → X) : renGridDelete i x = (e x).2 := rfl
  simp_rw [h]
  calc
    _ = ∑ p : X × (Fin n → X), g p.2 := Fintype.sum_equiv e.toEquiv _ _ (fun x => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp

theorem renGridFinner_count (n : ℕ)
    (g : Fin (n+2) → (Fin (n+1) → X) → ℝ≥0∞) :
    (∑ x : Fin (n+2) → X, ∏ i, g i (renGridDelete i x)^(1/((n:ℝ)+1))) ≤
      ∏ i, (∑ z : Fin (n+1) → X, g i z)^(1/((n:ℝ)+1)) := by
  let μ : Measure X := Measure.count
  have hμ : 0 < μ univ := by simp [μ,Measure.count_apply_finite,Fintype.card_pos]
  let x₀ : X := Classical.choice inferInstance
  have h := renFinner_finite μ hμ x₀ n (fun i x => g i (renGridDelete i x))
    (fun i => measurable_of_countable _) (fun i x y hxy => by
      apply congrArg (g i)
      funext j
      exact hxy _ (Fin.succAbove_ne _ _))
    (fun i => ∑ z, g i z) (fun i => by
      dsimp [μ]
      rw [renPiMeasure_count,lintegral_count,tsum_fintype,renGridDelete_count]
      simp [Measure.count_apply_finite])
  dsimp [μ] at h
  rw [renPiMeasure_count,lintegral_count,tsum_fintype] at h
  exact h

theorem renGridFinner_slice (n : ℕ)
    (g : Fin (n+2) → (Fin (n+1) → X) → Z → ℝ≥0∞) :
    (∑ z : Z, ∑ x : Fin (n+2) → X, ∏ i, g i (renGridDelete i x) z^(1/((n:ℝ)+1))) ≤
      ∏ i, (∑ z : Z, ∑ x : Fin (n+1) → X, g i x z)^(1/((n:ℝ)+1)) := by
  let p : ℝ := 1/((n:ℝ)+1)
  let q : ℝ := 1/((n:ℝ)+2)
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hpq : 0 ≤ p-q := by
    dsimp [p,q]; apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsumq : ∑ _ : Fin (n+2), q = 1 := by
    simp [q,nsmul_eq_mul]; field_simp
  let A := fun (i : Fin (n+2)) (z : Z) => ∑ x, g i x z
  let N := fun i => ∑ z, A i z
  have hA (i : Fin (n+2)) (z : Z) : A i z ≤ N i := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ z)
  have hAp (i : Fin (n+2)) (z : Z) : A i z^p ≤ (N i)^(p-q)*A i z^q := by
    calc
      _ = A i z^((p-q)+q) := by congr 1; ring
      _ = _ := ENNReal.rpow_add_of_nonneg _ _ hpq hq
      _ ≤ _ := mul_le_mul_right' (ENNReal.rpow_le_rpow (hA i z) hpq) _
  have hholder : (∑ z, ∏ i, A i z^q) ≤ ∏ i, (N i)^q := by
    have h := ENNReal.lintegral_prod_norm_pow_le (μ := (Measure.count : Measure Z))
      (f := A) Finset.univ (fun i _ => (measurable_of_countable _).aemeasurable) hsumq (fun _ _ => hq)
    simp_rw [lintegral_count,tsum_fintype] at h
    exact h
  change (∑ z, ∑ x, ∏ i, g i (renGridDelete i x) z^p) ≤ ∏ i, (N i)^p
  calc
    _ ≤ ∑ z, ∏ i, A i z^p := Finset.sum_le_sum fun z _ => renGridFinner_count n (fun i x => g i x z)
    _ ≤ ∑ z : Z, (∏ i, (N i)^(p-q))*∏ i, A i z^q := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => hAp i z
    _ = (∏ i, (N i)^(p-q))*∑ z, ∏ i, A i z^q := by rw [Finset.mul_sum]
    _ ≤ (∏ i, (N i)^(p-q))*∏ i, (N i)^q := mul_le_mul_left' hholder _
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← ENNReal.rpow_add_of_nonneg _ _ hpq hq,sub_add_cancel]

end
end Falconer
