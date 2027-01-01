import Falconer.RenScalarClassEnergy
import Falconer.RenScalarApproxGridBSG

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem renFinite_masked_sum (P : ι→Prop) [DecidablePred P] (f : ι→ℝ) :
    (∑i,if P i then f i else 0) = ∑i : Subtype P,f i := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun i=>by simp) f

theorem renCollisionMass_mask (P : ι→Prop) [DecidablePred P] (x : ι→ℝ) (h a : ℝ) :
    renCollisionMass (fun i=>if P i then 1 else 0) x h a =
      renCollisionMass (fun _ : Subtype P=>1) (fun i=>x i) h a := by
  unfold renCollisionMass
  have H (i j : ι) : (if |x i-x j-a|≤h then (if P i then (1:ℝ) else 0)*(if P j then 1 else 0) else 0) =
      if P i then (if P j then (if |x i-x j-a|≤h then 1 else 0) else 0) else 0 := by
    by_cases hi : P i <;> by_cases hj : P j <;> by_cases hx : |x i-x j-a|≤h <;> simp [hi,hj,hx]
  simp_rw [H]
  have H' (i : ι) : (∑j,if P i then (if P j then (if |x i-x j-a|≤h then (1:ℝ) else 0) else 0) else 0) =
      if P i then (∑j : Subtype P,if |x i-x j-a|≤h then 1 else 0) else 0 := by
    by_cases hi : P i
    · simp only [if_pos hi]
      exact renFinite_masked_sum P _
    · simp [hi]
  simp_rw [H']
  rw [renFinite_masked_sum]
  simp

theorem renAffineCollision_mask_subtype (w x : ι→ℝ) (label : ι→κ) (p : κ×κ) (h y : ℝ) :
    renCollisionMass (renPairMassPart (fun _=>1) label p) (renPairAffine x y) h 0 =
      renCollisionMass (fun _ : ({i : ι // label i=p.1}×{j : ι // label j=p.2})=>1)
        (fun q=>x q.1+y*x q.2) h 0 := by
  let P := fun q : ι×ι=>label q.1=p.1 ∧ label q.2=p.2
  have hw : renPairMassPart (fun _=>1) label p = fun q=>if P q then 1 else 0 := by
    funext q
    unfold renPairMassPart renMassPart P
    by_cases H1 : label q.1=p.1 <;> by_cases H2 : label q.2=p.2 <;> simp [H1,H2]
  rw [hw,renCollisionMass_mask]
  let e : Subtype P ≃ ({i : ι // label i=p.1}×{j : ι // label j=p.2}) :=
    { toFun := fun q=>(⟨q.val.1,q.property.1⟩,⟨q.val.2,q.property.2⟩)
      invFun := fun q=>⟨(q.1.val,q.2.val),q.1.property,q.2.property⟩
      left_inv := by intro q; rfl
      right_inv := by intro q; rfl }
  unfold renCollisionMass
  apply Fintype.sum_equiv e
  intro q
  apply Fintype.sum_equiv e
  intro q'
  rfl

theorem renCollisionMass_diagonal (w x : ι→ℝ) (hw : ∀i,0≤w i) {h : ℝ} (hh : 0≤h) :
    ∑i,w i^2≤renCollisionMass w x h 0 := by
  unfold renCollisionMass
  apply Finset.sum_le_sum
  intro i _
  have H : (if |x i-x i-0|≤h then w i*w i else 0)≤
      ∑j,if |x i-x j-0|≤h then w i*w j else 0 := by
    apply Finset.single_le_sum (f:=fun j=>if |x i-x j-0|≤h then w i*w j else 0) _ (Finset.mem_univ i)
    intro j _
    dsimp only
    split
    · exact mul_nonneg (hw _) (hw _)
    · exact le_rfl
  simpa [hh,pow_two] using H

/-- A regular dyadic class has bounded upper-weight times cardinal and
upper-weight squared times cardinal, from the original mass and its
genuine collision. -/
theorem renDyadicWeight_class_upper (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (j : Fin (J+1)) (hj : j.val≠J) {h : ℝ} (hh : 0≤h) :
    let U := renDyadicWeightFloor j.val
    let M := (Fintype.card {i : ι // label i=j}:ℝ)
    U*M≤2 ∧ U^2*M≤4*renCollisionMass w x h 0 := by
  dsimp only
  let U := renDyadicWeightFloor j.val
  let L := renDyadicWeightFloor (j.val+1)
  let S := Finset.univ.filter (fun i=>label i=j)
  have hS : S.card=Fintype.card {i : ι // label i=j} := by rw [Fintype.card_subtype]
  have hU : U=2*L := renDyadicWeightFloor_succ _
  have hL : 0<L := renDyadicWeightFloor_pos _
  have hsum : L*(S.card:ℝ)≤∑i,renMassPart w label j i := by
    rw [hS]
    exact (renDyadicWeight_class_size w J label hlabel j hj).1
  have hmass : ∑i,renMassPart w label j i≤1 := by
    rw [←ht]
    exact Finset.sum_le_sum fun i _=>renMassPart_le w label hw _ _
  have hsquare : L^2*(S.card:ℝ) ≤ ∑i,w i^2 := by
    calc
      _ = ∑_i∈S,L^2 := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ∑i∈S,w i^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have H := hlabel i
        rw [(mem_filter.mp hi).2,if_neg hj] at H
        exact pow_le_pow_left₀ hL.le H.1.le 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=>sq_nonneg _)
  change U*(Fintype.card {i : ι // label i=j}:ℝ)≤2 ∧ U^2*(Fintype.card {i : ι // label i=j}:ℝ)≤_
  rw [←hS,hU]
  constructor
  · linarith [hsum.trans hmass]
  · have H := mul_le_mul_of_nonneg_left (hsquare.trans (renCollisionMass_diagonal w x hw hh)) (by norm_num : (0:ℝ)≤4)
    convert H using 1 <;> ring

/-- The weighted fourth-power scale of two regular density classes is
at most sixteen times the original self-collision. This normalizes
large selected weighted energy to the exact BSG threshold. -/
theorem renDyadicClass_energy_normalizer {U V M N E : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hM : 0≤M) (hN : 0≤N) (hE : 0≤E)
    (hUM : U*M≤2) (hVN : V*N≤2)
    (hUM2 : U^2*M≤4*E) (hVN2 : V^2*N≤4*E) :
    (U*V)^2*(M*N)^(3/2:ℝ)≤16*E := by
  have h1 : U*Real.sqrt M≤2*Real.sqrt E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM,mul_pow,Real.sq_sqrt hE]
    linarith
  have h2 : V*Real.sqrt N≤2*Real.sqrt E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hN,mul_pow,Real.sq_sqrt hE]
    linarith
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity : 0≤2*Real.sqrt E)
  have h4 := mul_le_mul hUM hVN (by positivity) (by norm_num : (0:ℝ)≤2)
  have h5 := mul_le_mul h3 h4 (by positivity) (by positivity : 0≤(2*Real.sqrt E)*(2*Real.sqrt E))
  have he : (M*N)^(3/2:ℝ)=M*N*(Real.sqrt M*Real.sqrt N) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add_of_nonneg (mul_nonneg hM hN) (by norm_num) (by norm_num),
      Real.rpow_one,←Real.sqrt_eq_rpow,Real.sqrt_mul hM]
  rw [he]
  calc
    _ = (U*Real.sqrt M*(V*Real.sqrt N))*(U*M*(V*N)) := by ring
    _ ≤ _ := h5.trans_eq (by rw [show (2*Real.sqrt E*(2*Real.sqrt E))*(2*2)=16*(Real.sqrt E)^2 by ring,Real.sq_sqrt hE])

end
end Falconer
