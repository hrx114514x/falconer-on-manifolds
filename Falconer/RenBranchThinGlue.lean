import Falconer.RenBranchLocalProfileHelpers

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}

/-- Disjoint complete actual selected-child subtrees glue into a
uniform branching tree, preserving exact original address labels. -/
theorem renBranch_thin_glue (T k : ℕ) (q : Fin d→ℤ)
    (V : Finset (Fin d→ℤ)) (H : (Fin d→ℤ)→Finset (Fin d→ℤ))
    (hV : V.Nonempty) (hVp : ∀ v∈V,renBranchAddr T 1 v=q)
    (hH : ∀ v∈V,(H v).Nonempty)
    (hTop : ∀ v∈V,∀ x∈H v,renBranchAddr T k x=v)
    (br : ℕ→ℕ)
    (hbr : ∀ v∈V,∀ i<k,∀ u∈(H v).image (renBranchAddr T (i+1)),
      (renBranchDescendants (H v) T i (i+1) u).card=2^(br i)) :
    let W := V.biUnion H
    W.Nonempty ∧ W.image (renBranchAddr T (k+1))={q} ∧
    W.image (renBranchAddr T k)=V ∧
    (∀ i<k,∀ u∈W.image (renBranchAddr T (i+1)),
      (renBranchDescendants W T i (i+1) u).card=2^(br i)) := by
  dsimp only
  let W := V.biUnion H
  have hW : W.Nonempty := by
    obtain ⟨v,hv⟩ := hV
    obtain ⟨x,hx⟩ := hH v hv
    exact ⟨x,Finset.mem_biUnion.mpr ⟨v,hv,hx⟩⟩
  have hWtop (x) (hx : x∈W) : renBranchAddr T (k+1) x=q := by
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
    rw [←renBranchAddr_add,hTop v hv x hxv,hVp v hv]
  have hWtop' : W.image (renBranchAddr T (k+1))={q} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_singleton.mpr (hWtop x hx)
    · intro hz
      have hz' := Finset.mem_singleton.mp hz
      subst z
      obtain ⟨x,hx⟩ := hW
      exact Finset.mem_image.mpr ⟨x,hx,hWtop x hx⟩
  have hWmid : W.image (renBranchAddr T k)=V := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
      rwa [hTop v hv x hxv]
    · intro hz
      obtain ⟨x,hx⟩ := hH z hz
      exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨z,hz,hx⟩,hTop z hz x hx⟩
  refine ⟨hW,hWtop',hWmid,?_⟩
  intro i hi u hu
  obtain ⟨x,hx,hxu⟩ := Finset.mem_image.mp hu
  obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
  have he : renBranchDescendants W T i (i+1) u=renBranchDescendants (H v) T i (i+1) u := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hz
      obtain ⟨hyW,hyu⟩ := Finset.mem_filter.mp hy
      obtain ⟨v',hv',hyv'⟩ := Finset.mem_biUnion.mp hyW
      have he := renBranchAddr_nested T (i+1) k (by omega) y x (hyu.trans hxu.symm)
      rw [hTop v' hv' y hyv',hTop v hv x hxv] at he
      subst v'
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hyv',hyu⟩,hyz⟩
    · intro hz
      obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hz
      obtain ⟨hyv,hyu⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hyv⟩,hyu⟩,hyz⟩
  rw [he]
  exact hbr v hv i hi u (Finset.mem_image.mpr ⟨x,hxv,hxu⟩)

/-- Exact finite child sums for disjoint original branch children. -/
theorem renBranch_thin_glue_sum (T k : ℕ) (V : Finset (Fin d→ℤ))
    (H : (Fin d→ℤ)→Finset (Fin d→ℤ))
    (hTop : ∀ v∈V,∀ x∈H v,renBranchAddr T k x=v)
    (f : (Fin d→ℤ)→ℝ) :
    ∑ x∈V.biUnion H,f x=∑ v∈V,∑ x∈H v,f x := by
  rw [Finset.sum_biUnion]
  intro v hv u hu hne
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact hne ((hTop v hv x hx).symm.trans (hTop u hu x hx'))

end
end Falconer
