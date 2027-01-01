import Falconer.RenGridFinner

/-! Finite child-grid incidence payment and its recursive iteration.
The only geometric hypothesis is a fixed bound on the number of projected
bins hit by each individual tube in a parent. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000

variable {X Z ι : Type*} [Fintype X] [Fintype Z] [Nonempty X]
variable [MeasurableSpace X] [MeasurableSingletonClass X]
variable [MeasurableSpace Z] [MeasurableSingletonClass Z]
variable {n : ℕ}

abbrev RenGridAddress (n : ℕ) (X Z : Type*) := (Fin (n+2) → X) × Z

def renGridWeight (T : Fin (n+2) → Finset ι) : ℝ≥0∞ :=
  ∏ i, ((T i).card:ℝ≥0∞)^(1/((n:ℝ)+1))

def renGridProjCount (T : Fin (n+2) → Finset ι)
    (B : Fin (n+2) → ι → Finset ((Fin (n+1) → X) × Z))
    (i : Fin (n+2)) (x : Fin (n+1) → X) (z : Z) : ℝ≥0∞ :=
  ((T i).filter (fun t => (x,z)∈B i t)).card

theorem renGridProjCount_sum (T : Fin (n+2) → Finset ι)
    (B : Fin (n+2) → ι → Finset ((Fin (n+1) → X) × Z))
    (i : Fin (n+2)) (K : ℕ) (hB : ∀ t ∈ T i, (B i t).card ≤ K) :
    (∑ z : Z, ∑ x : Fin (n+1) → X, renGridProjCount T B i x z) ≤
      (T i).card*(K:ℝ≥0∞) := by
  have h (x : Fin (n+1) → X) (z : Z) :
      renGridProjCount T B i x z = ∑ t ∈ T i, if (x,z)∈B i t then 1 else (0:ℝ≥0∞) := by
    unfold renGridProjCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> rfl
  simp_rw [h]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n+1) → X))) (t := T i)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := T i)]
  calc
    _ ≤ ∑ _t ∈ T i, (K:ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro t ht
      have hcount : (∑ z : Z, ∑ x : Fin (n+1) → X, if (x,z)∈B i t then (1:ℝ≥0∞) else 0) =
          (B i t).card := by
        have hprod : (∑ p : Z × (Fin (n+1) → X), if (p.2,p.1)∈B i t then (1:ℝ≥0∞) else 0) =
            ∑ z : Z, ∑ x : Fin (n+1) → X, if (x,z)∈B i t then (1:ℝ≥0∞) else 0 :=
          Fintype.sum_prod_type _
        rw [← hprod]
        have he : (∑ p : Z × (Fin (n+1) → X), if (p.2,p.1)∈B i t then (1:ℝ≥0∞) else 0) =
            ∑ p : (Fin (n+1) → X) × Z, if p∈B i t then (1:ℝ≥0∞) else 0 :=
          Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
        rw [he,← Finset.sum_filter]
        simp
      rw [hcount]
      exact_mod_cast hB t ht
    _ = _ := by simp

def renGridStepFactor (n K : ℕ) : ℝ≥0∞ :=
  (K:ℝ≥0∞)^(1+1/((n:ℝ)+1))

theorem renGridStep (T : Fin (n+2) → Finset ι)
    (child : RenGridAddress n X Z → Fin (n+2) → Finset ι)
    (B : Fin (n+2) → ι → Finset ((Fin (n+1) → X) × Z))
    (K : ℕ) (hB : ∀ i t, t∈T i → (B i t).card ≤ K)
    (hc : ∀ x z i t, t∈child (x,z) i → t∈T i ∧ (renGridDelete i x,z)∈B i t) :
    (∑ a, renGridWeight (child a)) ≤ renGridStepFactor n K * renGridWeight T := by
  let p : ℝ := 1/((n:ℝ)+1)
  have hp : 0 ≤ p := by positivity
  have hpN : p*(n+2:ℕ) = 1+p := by dsimp [p]; push_cast; field_simp; ring
  have hchild (x : Fin (n+2) → X) (z : Z) (i : Fin (n+2)) :
      ((child (x,z) i).card:ℝ≥0∞) ≤ renGridProjCount T B i (renGridDelete i x) z := by
    unfold renGridProjCount
    exact_mod_cast Finset.card_le_card (fun t ht => Finset.mem_filter.mpr (hc x z i t ht))
  rw [Fintype.sum_prod_type_right]
  calc
    _ ≤ ∑ z : Z, ∑ x : Fin (n+2) → X, ∏ i, renGridProjCount T B i (renGridDelete i x) z ^ p := by
      apply Finset.sum_le_sum
      intro z _
      apply Finset.sum_le_sum
      intro x _
      exact Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow (hchild x z i) hp
    _ ≤ ∏ i, (∑ z : Z, ∑ x : Fin (n+1) → X, renGridProjCount T B i x z)^p :=
      renGridFinner_slice n (renGridProjCount T B)
    _ ≤ ∏ i, (((T i).card:ℝ≥0∞)*K)^p :=
      Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow (renGridProjCount_sum T B i K (hB i)) hp
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,hpN]
      exact mul_comm _ _

def renGridLeafHits (T : List (RenGridAddress n X Z) → Fin (n+2) → Finset ι) :
    ℕ → List (RenGridAddress n X Z) → ℝ≥0∞
  | 0, a => if ∀ i, (T a i).Nonempty then 1 else 0
  | h+1, a => ∑ b, renGridLeafHits T h (b::a)

theorem renGridLeafHits_base (T : List (RenGridAddress n X Z) → Fin (n+2) → Finset ι)
    (a : List (RenGridAddress n X Z)) :
    renGridLeafHits T 0 a ≤ renGridWeight (T a) := by
  rw [renGridLeafHits]
  by_cases h : ∀ i, (T a i).Nonempty
  · rw [if_pos h]
    unfold renGridWeight
    rw [← Finset.prod_const_one]
    exact Finset.prod_le_prod' fun i _ => by
      have hc : (1:ℝ≥0∞) ≤ ((T a i).card:ℝ≥0∞) := by exact_mod_cast Finset.Nonempty.card_pos (h i)
      simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hc (by positivity : 0 ≤ 1/((n:ℝ)+1))
  · rw [if_neg h]; exact bot_le

theorem renGridLeafHits_bound
    (T : List (RenGridAddress n X Z) → Fin (n+2) → Finset ι)
    (B : List (RenGridAddress n X Z) → Fin (n+2) → ι → Finset ((Fin (n+1) → X) × Z))
    (K : ℕ) (hB : ∀ a i t, t∈T a i → (B a i t).card ≤ K)
    (hc : ∀ a x z i t, t∈T ((x,z)::a) i →
      t∈T a i ∧ (renGridDelete i x,z)∈B a i t)
    (h : ℕ) (a : List (RenGridAddress n X Z)) :
    renGridLeafHits T h a ≤ (renGridStepFactor n K)^h*renGridWeight (T a) := by
  induction h generalizing a with
  | zero => simpa using renGridLeafHits_base T a
  | succ h ih =>
    rw [renGridLeafHits]
    calc
      _ ≤ ∑ b, (renGridStepFactor n K)^h*renGridWeight (T (b::a)) :=
        Finset.sum_le_sum fun b _ => ih (b::a)
      _ = (renGridStepFactor n K)^h*∑ b, renGridWeight (T (b::a)) := by rw [Finset.mul_sum]
      _ ≤ (renGridStepFactor n K)^h*(renGridStepFactor n K * renGridWeight (T a)) :=
        mul_le_mul_left' (renGridStep (T a) (fun b => T (b::a)) (B a) K (hB a) (hc a)) _
      _ = _ := by rw [pow_succ,mul_assoc]

end
end Falconer
