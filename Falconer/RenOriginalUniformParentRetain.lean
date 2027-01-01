import Falconer.RenWeightedParentBin
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {X Q : Type*} [DecidableEq X] [DecidableEq Q]

/-- In a nearly uniform original parent tree, select a complete-fiber
dyadic bin of any large retained subset. Then every occupied selected
parent retains a controlled fraction of its own original leaf fiber,
and the selected parent image is a controlled fraction of the true
original parent image. This is the propagation mechanism for the
same-original-edge multiscale chain. -/
theorem renOriginal_uniform_parent_retain (G P : Finset X) (π : X→Q)
    (hG : G.Nonempty) (hP : P.Nonempty) (hPG : P⊆G)
    (K L U : ℝ) (hK : 1≤K) (hL : 0<L)
    (hSize : (G.card:ℝ)≤K*P.card)
    (hUniform : ∀ q∈G.image π,
      L≤((G.filter fun p=>π p=q).card:ℝ) ∧ ((G.filter fun p=>π p=q).card:ℝ)≤U) :
    let J := ((Nat.log 2 P.card+1:ℕ):ℝ)
    ∃ P'⊆P,P'.Nonempty ∧ (P.card:ℝ)≤J*P'.card ∧
      ((G.image π).card:ℝ)≤(K*J*(U/L))*(P'.image π).card ∧
      ∀ q∈P'.image π,
        ((G.filter fun p=>π p=q).card:ℝ)≤
        (2*K*J*(U/L))*((P'.filter fun p=>π p=q).card:ℝ) := by
  dsimp only
  let J := ((Nat.log 2 P.card+1:ℕ):ℝ)
  obtain ⟨P',A,hP',hsub,hA,hsize,hbin⟩ := ren_weighted_parent_bin P π hP
  have hP'G := hsub.trans hPG
  let Q₀ := G.image π
  let Q₁ := P'.image π
  have hQ₁sub : Q₁⊆Q₀ := Finset.image_subset_image hP'G
  have hSize' : (P.card:ℝ)≤J*P'.card := by unfold J; exact_mod_cast hsize
  have hGsum : (G.card:ℝ)=∑ q∈Q₀,((G.filter fun p=>π p=q).card:ℝ) := by
    have hh := Finset.sum_fiberwise_of_maps_to (show ∀ p∈G,π p∈Q₀ from fun p hp=>Finset.mem_image_of_mem _ hp)
      (fun _=>1:X→ℝ)
    simpa using hh.symm
  have hPsum : (P'.card:ℝ)=∑ q∈Q₁,((P'.filter fun p=>π p=q).card:ℝ) := by
    have hh := Finset.sum_fiberwise_of_maps_to (show ∀ p∈P',π p∈Q₁ from fun p hp=>Finset.mem_image_of_mem _ hp)
      (fun _=>1:X→ℝ)
    simpa using hh.symm
  have htotal : L*Q₀.card≤(G.card:ℝ) := by
    rw [hGsum]
    calc
      _ = ∑ _q∈Q₀,L := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun q hq=>(hUniform q hq).1)
  have hQ1 : (Q₁.card:ℝ)≤Q₀.card := by exact_mod_cast Finset.card_le_card hQ₁sub
  have hJ : 1≤J := by unfold J; exact_mod_cast (show 1≤Nat.log 2 P.card+1 by omega)
  have hU : 0≤U := by
    obtain ⟨q,hq⟩ := hG.image π
    exact hL.le.trans ((hUniform q hq).1.trans (hUniform q hq).2)
  have hPupper : (P'.card:ℝ)≤U*Q₁.card := by
    rw [hPsum]
    calc
      _ ≤ ∑ _q∈Q₁,U := by
        apply Finset.sum_le_sum
        intro q hq
        have hh : ((P'.filter fun p=>π p=q).card:ℝ)≤(G.filter fun p=>π p=q).card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hP'G)
        exact hh.trans (hUniform q (hQ₁sub hq)).2
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hCount : (Q₀.card:ℝ)≤(K*J*(U/L))*Q₁.card := by
    apply (le_of_mul_le_mul_left _ hL)
    calc
      _ ≤ (G.card:ℝ) := htotal
      _ ≤ K*P.card := hSize
      _ ≤ K*(J*P'.card) := mul_le_mul_of_nonneg_left hSize' (by linarith)
      _ ≤ K*(J*(U*Q₁.card)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPupper (by linarith)) (by linarith)
      _ = _ := by field_simp [hL.ne']; ring
  have hQ₀pos : 0<(Q₀.card:ℝ) := by exact_mod_cast (hG.image π).card_pos
  have hbin' (q : Q) (hq : q∈Q₁) :
      (A:ℝ)≤((P'.filter fun p=>π p=q).card:ℝ) ∧ ((P'.filter fun p=>π p=q).card:ℝ)≤2*A := by
    exact ⟨by exact_mod_cast (hbin q hq).1,by exact_mod_cast (hbin q hq).2.1.le⟩
  have hPbin : (P'.card:ℝ)≤(2*(A:ℝ))*Q₁.card := by
    rw [hPsum]
    calc
      _ ≤ ∑ _q∈Q₁,2*(A:ℝ) := Finset.sum_le_sum (fun q hq=>(hbin' q hq).2)
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hAlower : L≤2*K*J*A := by
    apply (le_of_mul_le_mul_right _ hQ₀pos)
    calc
      _ ≤ (G.card:ℝ) := htotal
      _ ≤ K*P.card := hSize
      _ ≤ K*(J*P'.card) := mul_le_mul_of_nonneg_left hSize' (by linarith)
      _ ≤ K*(J*((2*(A:ℝ))*Q₁.card)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPbin (by linarith)) (by linarith)
      _ ≤ K*(J*((2*(A:ℝ))*Q₀.card)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQ1 (by positivity)) (by linarith)) (by linarith)
      _ = _ := by ring
  refine ⟨P',hsub,hP',hSize',hCount,?_⟩
  intro q hq
  have hAq := (hbin' q hq).1
  apply (le_of_mul_le_mul_left _ hL)
  calc
    _ ≤ L*U := mul_le_mul_of_nonneg_left (hUniform q (hQ₁sub hq)).2 hL.le
    _ ≤ (2*K*J*A)*U := mul_le_mul_of_nonneg_right hAlower hU
    _ ≤ (2*K*J*((P'.filter fun p=>π p=q).card:ℝ))*U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAq (by positivity)) hU
    _ = _ := by
      change _=L*((2*K*J*(U/L))*((P'.filter fun p=>π p=q).card:ℝ))
      field_simp [hL.ne'] <;> ring

end
end Falconer
