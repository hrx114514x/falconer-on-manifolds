import Falconer.RenScalarMomentTree
import Falconer.RenScalarProductFourierDense

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000
universe u

def renProductTreeLeaves : ℕ→Type
  | 0 => Unit
  | k+1 => renProductTreeLeaves k ⊕ renProductTreeLeaves k

instance renProductTreeLeavesFintype (k : ℕ) : Fintype (renProductTreeLeaves k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    change Fintype (renProductTreeLeaves k ⊕ renProductTreeLeaves k)
    exact @instFintypeSum _ _ ih ih

theorem renProductTreeLeaves_card (k : ℕ) : Fintype.card (renProductTreeLeaves k)=2^k := by
  induction k with
  | zero => simp [renProductTreeLeaves,renProductTreeLeavesFintype]
  | succ k ih =>
    change Fintype.card (renProductTreeLeaves k ⊕ renProductTreeLeaves k)=2^(k+1)
    rw [Fintype.card_sum,ih,pow_succ]
    omega

def renProductTreeLeafEquiv (ι : Type u) :
    (k : ℕ)→ renProductTreeIndex ι k ≃ (renProductTreeLeaves k→ι)
  | 0 => (Equiv.funUnique Unit ι).symm
  | k+1 => ((renProductTreeLeafEquiv ι k).prodCongr (renProductTreeLeafEquiv ι k)).trans
      (Equiv.sumArrowEquivProdArrow (renProductTreeLeaves k) (renProductTreeLeaves k) ι).symm

theorem renProductTreeWeight_leaves {ι : Type u} (w : ι→ℝ) (k : ℕ) :
    ∀ p, renProductTreeWeight w k p = ∏i, w (renProductTreeLeafEquiv ι k p i) := by
  induction k with
  | zero =>
    intro p
    change w p=∏i : Unit,w p
    simp
  | succ k ih =>
    intro p
    change renPairWeight (renProductTreeWeight w k) p = ∏i : renProductTreeLeaves k ⊕ renProductTreeLeaves k, _
    rw [Fintype.prod_sum_type]
    simp only [renProductTreeLeafEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl,Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    exact congrArg₂ (·*·) (ih p.1) (ih p.2)

theorem renProductTreeValue_eq_weight {ι : Type u} (x : ι→ℝ) (k : ℕ) :
    renProductTreeValue x k=renProductTreeWeight x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext p
    change renProductTreeValue x k p.1*renProductTreeValue x k p.2=
      renProductTreeWeight x k p.1*renProductTreeWeight x k p.2
    rw [ih]

theorem renProductTreeValue_leaves {ι : Type u} (x : ι→ℝ) (k : ℕ) :
    ∀ p, renProductTreeValue x k p = ∏i, x (renProductTreeLeafEquiv ι k p i) :=
  by rw [renProductTreeValue_eq_weight]; exact renProductTreeWeight_leaves x k

def renProductTreeFinEquiv (ι : Type u) (k : ℕ) :
    renProductTreeIndex ι k ≃ (Fin (2^k)→ι) :=
  (renProductTreeLeafEquiv ι k).trans
    (Equiv.arrowCongr (Fintype.equivFinOfCardEq (renProductTreeLeaves_card k)) (Equiv.refl ι))

theorem renProductTreeWeight_fin {ι : Type u} (w : ι→ℝ) (k : ℕ) (p : renProductTreeIndex ι k) :
    renProductTreeWeight w k p=renFiniteSumWeight w (2^k) (renProductTreeFinEquiv ι k p) := by
  rw [renProductTreeWeight_leaves]
  unfold renFiniteSumWeight
  let e := Fintype.equivFinOfCardEq (renProductTreeLeaves_card k)
  exact Fintype.prod_equiv e _ _ (fun i=>by simp [renProductTreeFinEquiv,e])

theorem renProductTreeValue_fin {ι : Type u} (x : ι→ℝ) (k : ℕ) (p : renProductTreeIndex ι k) :
    renProductTreeValue x k p=renFiniteProductValue x (2^k) (renProductTreeFinEquiv ι k p) :=
  by rw [renProductTreeValue_eq_weight]; exact renProductTreeWeight_fin x k p

theorem renProductTreeChar_fin {ι : Type u} [Fintype ι] (w x : ι→ℝ) (k : ℕ) (ξ : ℝ) :
    renFiniteChar (renProductTreeWeight w k) (renProductTreeValue x k) ξ =
      renFiniteChar (renFiniteSumWeight w (2^k)) (renFiniteProductValue x (2^k)) ξ := by
  unfold renFiniteChar
  exact Fintype.sum_equiv (renProductTreeFinEquiv ι k) _ _ (fun p=>by rw [renProductTreeWeight_fin,renProductTreeValue_fin])

end
end Falconer
