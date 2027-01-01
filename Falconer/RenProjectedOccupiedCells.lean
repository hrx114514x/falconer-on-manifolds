import Falconer.RenWeightedParentBin

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Select occupied projected cells by complete-fiber weighted bin.
The cardinal lower bound pays only the genuine maximal original
cell occupancy and one logarithm. All tests transfer with normalized
original mass, including rank-k plate tests. -/
theorem ren_projected_occupied_cells
    (P : Finset X) (π : X→Y) (hP : P.Nonempty)
    (U : ℝ) (hU : 0≤U)
    (hmax : ∀ y,((renParentFibre P π y).card:ℝ)≤U*P.card) :
    let J : ℝ := (Nat.log 2 P.card+1:ℕ)
    ∃ S : Finset X,∃ Z : Finset Y,
      S.Nonempty ∧ S⊆P ∧ Z=S.image π ∧
      1≤U*J*Z.card ∧
      (∀ z∈Z,∃ p∈S,π p=z) ∧
      ∀ (V : Y→Prop) [DecidablePred V] (H : X→Prop) [DecidablePred H] (K : ℝ),0≤K →
        (∀ p∈S,V (π p) →H p) →
        ((P.filter H).card:ℝ)≤K*P.card →
        ((Z.filter V).card:ℝ)≤2*J*K*Z.card := by
  dsimp only
  let J : ℝ := (Nat.log 2 P.card+1:ℕ)
  obtain ⟨S,L,hS,hsub,hL,hsize,hbin⟩ := ren_weighted_parent_bin P π hP
  let Z := S.image π
  have hP0 : 0<(P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hJ : 0<J := by dsimp [J]; positivity
  have hSct : (S.card:ℝ)≤Z.card*(U*P.card) := by
    calc
      _ = ∑ z∈Z,((renParentFibre S π z).card:ℝ) := by exact_mod_cast Finset.card_eq_sum_card_image π S
      _ ≤ ∑ _z∈Z,U*P.card := Finset.sum_le_sum fun z hz=>by rw [(hbin z hz).2.2]; exact hmax z
      _ = _ := by simp
  have hsize' : (P.card:ℝ)≤J*S.card := by dsimp [J]; exact_mod_cast hsize
  have hh : (P.card:ℝ)≤(U*J*Z.card)*P.card := hsize'.trans
    ((mul_le_mul_of_nonneg_left hSct hJ.le).trans_eq (by ring))
  have hcard : 1≤U*J*Z.card := by
    apply le_of_mul_le_mul_right _ hP0
    simpa using hh
  refine ⟨S,Z,hS,hsub,rfl,hcard,?_,?_⟩
  · intro z hz
    exact Finset.mem_image.mp hz
  · intro V instV H instH K hK hpull hct
    exact ren_parent_relative_transfer P S π L hsub hL hsize
      (fun z hz=>⟨(hbin z hz).1,(hbin z hz).2.1⟩)
      V H hpull K hK hct

end
end Falconer
