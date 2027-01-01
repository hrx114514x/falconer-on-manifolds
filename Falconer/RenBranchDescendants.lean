import Falconer.RenUniformBranchingActual

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators

/-- True original descendants between two occupied address depths. -/
def renBranchDescendants {d : ℕ} (G : Finset (Fin d→ℤ)) (T a b : ℕ) (q : Fin d→ℤ) :
    Finset (Fin d→ℤ) :=
  (G.filter fun p=>renBranchAddr T b p=q).image (renBranchAddr T a)

/-- Partition all actual descendants by their immediate true parent,
without losing or duplicating any original occupied address. -/
theorem renBranchDescendants_partition {d : ℕ} (G : Finset (Fin d→ℤ)) (T a k : ℕ) (q : Fin d→ℤ) :
    (renBranchDescendants G T a (a+k+1) q).card =
      ∑ v∈renBranchDescendants G T (a+k) (a+k+1) q,
        (renBranchDescendants G T a (a+k) v).card := by
  let U := renBranchDescendants G T a (a+k+1) q
  let V := renBranchDescendants G T (a+k) (a+k+1) q
  let π := renBranchAddr (d:=d) T k
  have hmap : ∀ x∈U,π x∈V := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [show π (renBranchAddr T a p)=renBranchAddr T (a+k) p by exact renBranchAddr_add T a k p]
    exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have hfiber (v : Fin d→ℤ) (hv : v∈V) :
      U.filter (fun x=>π x=v)=renBranchDescendants G T a (a+k) v := by
    obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp hv
    have hvq : renBranchAddr T 1 v=q := by
      rw [←hpv,renBranchAddr_add]
      exact (Finset.mem_filter.mp hp).2
    ext x
    constructor
    · intro hx
      obtain ⟨hxU,hxv⟩ := Finset.mem_filter.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hxU
      have he := renBranchAddr_add T a k z
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        he.symm.trans hxv⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      have hzv := (Finset.mem_filter.mp hz).2
      have hzq : renBranchAddr T (a+k+1) z=q := by
        rw [←renBranchAddr_add,hzv]
        exact hvq
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).1,hzq⟩,rfl⟩,
        (renBranchAddr_add T a k z).trans hzv⟩
  have hh := Finset.sum_fiberwise_of_maps_to hmap (fun _=>1 : (Fin d→ℤ)→ℕ)
  have hs : (∑ v∈V,(U.filter fun x=>π x=v).card)=U.card := by simpa using hh
  rw [←hs]
  exact Finset.sum_congr rfl (fun v hv=>congrArg Finset.card (hfiber v hv))

/-- Every local occupied descendant count has the same exponential
branching profile, with at most one bit loss per retained block. -/
theorem renBranchDescendants_bounds {d : ℕ} (G : Finset (Fin d→ℤ)) (T m : ℕ)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ q∈G.image (renBranchAddr T (n+1)),
      2^(br n)≤(renBranchDescendants G T n (n+1) q).card ∧
      (renBranchDescendants G T n (n+1) q).card≤2^(br n+1)) :
    ∀ a k, a+k ≤ m → ∀ q∈G.image (renBranchAddr T (a+k)),
      2^(∑ j∈Finset.range k,br (a+j)) ≤ (renBranchDescendants G T a (a+k) q).card ∧
      (renBranchDescendants G T a (a+k) q).card≤2^((∑ j∈Finset.range k,br (a+j))+k) := by
  intro a k
  induction k with
  | zero =>
      intro h q hq
      have he : renBranchDescendants G T a a q={q} := by
        ext z
        simp only [renBranchDescendants,Finset.mem_image,Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨x,⟨hx,he⟩,rfl⟩; exact he
        · intro hz
          subst z
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
          exact ⟨x,⟨hx,rfl⟩,rfl⟩
      simpa [he] using (show (1:ℕ)≤1 ∧ 1≤1 from ⟨le_rfl,le_rfl⟩)
  | succ k ih =>
      intro h q hq
      let V := renBranchDescendants G T (a+k) (a+k+1) q
      let b := ∑ j∈Finset.range k,br (a+j)
      have hq' : q∈G.image (renBranchAddr T (a+k+1)) := by rwa [Nat.add_assoc]
      have hVc := hbr (a+k) (by omega) q hq'
      have hV (v) (hv : v∈V) := ih (by omega) v (by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1)
      change 2^(∑ j∈Finset.range (k+1),br (a+j)) ≤ (renBranchDescendants G T a (a+k+1) q).card ∧
        (renBranchDescendants G T a (a+k+1) q).card≤2^((∑ j∈Finset.range (k+1),br (a+j))+(k+1))
      rw [renBranchDescendants_partition,Finset.sum_range_succ]
      constructor
      · calc
          _ = 2^(br (a+k))*2^b := by unfold b; rw [pow_add]; ring
          _ ≤ V.card*2^b := Nat.mul_le_mul_right _ hVc.1
          _ = ∑ _v∈V,2^b := by simp
          _ ≤ _ := Finset.sum_le_sum (fun v hv=>(hV v hv).1)
      · calc
          _ ≤ ∑ _v∈V,2^(b+k) := Finset.sum_le_sum (fun v hv=>(hV v hv).2)
          _ = V.card*2^(b+k) := by simp
          _ ≤ 2^(br (a+k)+1)*2^(b+k) := Nat.mul_le_mul_right _ hVc.2
          _ = _ := by unfold b; rw [←pow_add]; congr 1 <;> omega

end
end Falconer
