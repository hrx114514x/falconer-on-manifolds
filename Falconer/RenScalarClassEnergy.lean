import Falconer.RenScalarDyadicWeights

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem renCollisionMass_weight_bound (w v x : ι→ℝ)
    (hw : ∀i,0≤w i) (hv : ∀i,0≤v i) {C : ℝ} (hC : 0≤C)
    (H : ∀i,w i≤C*v i) (h a : ℝ) :
    renCollisionMass w x h a≤C^2*renCollisionMass v x h a := by
  unfold renCollisionMass
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases Hij : |x i-x j-a|≤h
  · simp only [if_pos Hij]
    exact (mul_le_mul (H i) (H j) (hw j) (mul_nonneg hC (hv i))).trans_eq (by ring)
  · simp [Hij]

theorem renCollisionMass_total_bound (w x : ι→ℝ) (hw : ∀i,0≤w i) (h a : ℝ) :
    renCollisionMass w x h a≤(∑i,w i)^2 := by
  unfold renCollisionMass
  rw [pow_two,Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact mul_nonneg (hw i) (hw j)

theorem renMassPart_nonneg (w : ι→ℝ) (label : ι→κ) (hw : ∀i,0≤w i)
    (j : κ) (i : ι) :
    0≤renMassPart w label j i := by
  unfold renMassPart
  split
  · exact hw i
  · exact le_rfl

theorem renMassPart_le (w : ι→ℝ) (label : ι→κ) (hw : ∀i,0≤w i)
    (j : κ) (i : ι) :
    renMassPart w label j i≤w i := by
  unfold renMassPart
  split
  · exact le_rfl
  · exact hw i

theorem renPairMassPart_nonneg (w : ι→ℝ) (label : ι→κ) (hw : ∀i,0≤w i)
    (p : κ×κ) (q : ι×ι) :
    0≤renPairMassPart w label p q :=
  mul_nonneg (renMassPart_nonneg w label hw _ _) (renMassPart_nonneg w label hw _ _)

theorem renPairMassPart_le (w : ι→ℝ) (label : ι→κ) (hw : ∀i,0≤w i)
    (p : κ×κ) (q : ι×ι) :
    renPairMassPart w label p q≤renPairWeight w q :=
  mul_le_mul (renMassPart_le w label hw _ _) (renMassPart_le w label hw _ _)
    (renMassPart_nonneg w label hw _ _) (hw _)

theorem renPairMassPart_mass (w : ι→ℝ) (label : ι→κ) (p : κ×κ) :
    ∑q,renPairMassPart w label p q =
      (∑i,renMassPart w label p.1 i)*(∑j,renMassPart w label p.2 j) := by
  unfold renPairMassPart
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]

theorem renAffineCollision_class_upper (w x : ι→ℝ) (label : ι→κ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (p : κ×κ) {B : ℝ} (hB : 0≤B)
    (hm : (∑i,renMassPart w label p.1 i)≤B ∨ (∑i,renMassPart w label p.2 i)≤B)
    (h y : ℝ) :
    renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0 ≤ B^2 := by
  apply (renCollisionMass_total_bound _ _ (renPairMassPart_nonneg w label hw p) h 0).trans
  rw [renPairMassPart_mass]
  have hnon (j : κ) : 0≤∑i,renMassPart w label j i :=
    Finset.sum_nonneg fun i _=>renMassPart_nonneg w label hw j i
  have hsum (j : κ) : ∑i,renMassPart w label j i≤1 := by
    rw [←ht]
    exact Finset.sum_le_sum fun i _=>renMassPart_le w label hw j i
  apply pow_le_pow_left₀ (mul_nonneg (hnon _) (hnon _)) _ 2
  rcases hm with H|H
  · exact (mul_le_mul H (hsum p.2) (hnon _) hB).trans_eq (mul_one _)
  · exact (mul_le_mul (hsum p.1) H (hnon _) zero_le_one).trans_eq (one_mul _)

/-- Nonempty selected dyadic classes cannot be the low-mass tail when
the genuine averaged collision exceeds the square of its mass. -/
theorem renDyadicWeight_selected_nontail (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,(label i).val=J→w i≤renDyadicWeightFloor J)
    (p : Fin (J+1)×Fin (J+1)) (h y : ℝ)
    (H : ((Fintype.card ι:ℝ)*renDyadicWeightFloor J)^2 <
      renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0) :
    p.1.val≠J ∧ p.2.val≠J := by
  have ht' := renDyadicWeight_tail_mass w hw J label hlabel
  have hproper : 0≤(Fintype.card ι:ℝ)*renDyadicWeightFloor J :=
    mul_nonneg (Nat.cast_nonneg _) (renDyadicWeightFloor_pos _).le
  constructor
  · intro he
    have hp : p.1=⟨J,Nat.lt_succ_self _⟩ := Fin.ext he
    exact (not_lt_of_ge (renAffineCollision_class_upper w x label hw ht p hproper
      (Or.inl (by rw [hp]; exact ht')) h y)) H
  · intro he
    have hp : p.2=⟨J,Nat.lt_succ_self _⟩ := Fin.ext he
    exact (not_lt_of_ge (renAffineCollision_class_upper w x label hw ht p hproper
      (Or.inr (by rw [hp]; exact ht')) h y)) H

/-- A selected pair's true weighted energy is at most the unweighted
energy of its indicator law times the fourth power of the weight
ceilings. No external approximation of weights. -/
theorem renAffineCollision_class_unweighted (w x : ι→ℝ) (label : ι→κ)
    (hw : ∀i,0≤w i) (p : κ×κ) {U V : ℝ} (hU : 0≤U) (hV : 0≤V)
    (h₁ : ∀i,label i=p.1→w i≤U) (h₂ : ∀i,label i=p.2→w i≤V)
    (h y : ℝ) :
    renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0 ≤
      (U*V)^2 * renCollisionMass (renPairMassPart (fun _=>1) label p) (renPairAffine x y) h 0 := by
  apply renCollisionMass_weight_bound _ _ _ (renPairMassPart_nonneg w label hw p)
    (renPairMassPart_nonneg _ label (fun _=>zero_le_one) p) (mul_nonneg hU hV) _ h 0
  intro q
  unfold renPairMassPart renMassPart
  by_cases H1 : label q.1=p.1 <;> by_cases H2 : label q.2=p.2 <;> simp [H1,H2]
  exact mul_le_mul (h₁ _ H1) (h₂ _ H2) (hw _) hU

end
end Falconer
