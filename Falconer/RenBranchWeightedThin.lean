import Falconer.RenBranchThinGlue
import Falconer.RenWeightedSubsetAverage

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}

set_option maxHeartbeats 2500000 in
/-- Exact actual high-slope branching reduction, with original
nonnegative leaf weights. Every reduced level has exactly the desired
power-of-two branching, and the fraction of original leaf weight is
at least the exact reduced branching product divided by the original
upper branching product. -/
theorem renBranch_weighted_thin
    (G : Finset (Fin d→ℤ)) (T m : ℕ) (br red : ℕ→ℕ)
    (hbr : ∀ i < m,∀ q∈G.image (renBranchAddr T (i+1)),
      2^(br i)  ≤  (renBranchDescendants G T i (i+1) q).card ∧
      (renBranchDescendants G T i (i+1) q).card  ≤  2^(br i+1))
    (hred : ∀ i < m,red i ≤ br i)
    (f : (Fin d→ℤ)→ℝ) (hf : ∀ x,0 ≤ f x) :
    ∀ a k,a+k ≤ m → ∀ q∈G.image (renBranchAddr T (a+k)),
      ∃ H⊆renBranchDescendants G T a (a+k) q,
        H.Nonempty ∧ H.card=2^(∑ i∈Finset.range k,red (a+i)) ∧
        (∀ i < k,∀ u∈H.image (renBranchAddr T (i+1)),
          (renBranchDescendants H T i (i+1) u).card=2^(red (a+i))) ∧
        (2:ℝ)^((∑ i∈Finset.range k,br (a+i))+k)*(∑ x∈H,f x)  ≥
          (2:ℝ)^(∑ i∈Finset.range k,red (a+i))*(∑ x∈renBranchDescendants G T a (a+k) q,f x) := by
  intro a k
  induction k with
  | zero =>
    intro ha q hq
    have hR : renBranchDescendants G T a (a+0) q={q} := by
      ext z
      simp only [Nat.add_zero,renBranchDescendants,Finset.mem_image,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨x,⟨hx,he⟩,rfl⟩; exact he
      · intro hz; subst z
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
        exact ⟨x,⟨hx,rfl⟩,rfl⟩
    refine ⟨{q},by rw [hR],Finset.singleton_nonempty _,by simp,?_,?_⟩
    · intro i hi; omega
    · rw [hR]; simp
  | succ k ih =>
    intro ha q hq
    let R := renBranchDescendants G T a (a+k+1) q
    let V := renBranchDescendants G T (a+k) (a+k+1) q
    let π := renBranchAddr (d:=d) T k
    have hq' : q∈G.image (renBranchAddr T (a+k+1)) := by simpa [Nat.add_assoc] using hq
    have hVc := hbr (a+k) (by omega) q hq'
    have hv (v : Fin d→ℤ) (hv : v∈V) : v∈G.image (renBranchAddr T (a+k)) := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
    have HH (v : Fin d→ℤ) (hv' : v∈V) := ih (by omega) v (hv v hv')
    let H (v : Fin d→ℤ) : Finset (Fin d→ℤ) := if hv : v∈V then Classical.choose (HH v hv) else ∅
    have hH (v : Fin d→ℤ) (hv : v∈V) :
        H v ⊆ renBranchDescendants G T a (a+k) v ∧ (H v).Nonempty ∧
        (H v).card=2^(∑ i∈Finset.range k,red (a+i)) ∧
        (∀ i < k,∀ u∈(H v).image (renBranchAddr T (i+1)),
          (renBranchDescendants (H v) T i (i+1) u).card=2^(red (a+i))) ∧
        (2:ℝ)^((∑ i∈Finset.range k,br (a+i))+k)*(∑ x∈H v,f x) ≥
          (2:ℝ)^(∑ i∈Finset.range k,red (a+i))*(∑ x∈renBranchDescendants G T a (a+k) v,f x) := by
      unfold H
      rw [dif_pos hv]
      exact Classical.choose_spec (HH v hv)
    have hHsub (v) (hv : v∈V) := (hH v hv).1
    have hHn (v) (hv : v∈V) := (hH v hv).2.1
    have hHcard (v) (hv : v∈V) := (hH v hv).2.2.1
    have hHbr (v) (hv : v∈V) := (hH v hv).2.2.2.1
    have hHavg (v) (hv : v∈V) := (hH v hv).2.2.2.2
    let L := (2:ℝ)^(∑ i∈Finset.range k,red (a+i))
    let U := (2:ℝ)^((∑ i∈Finset.range k,br (a+i))+k)
    let K := 2^(red (a+k))
    let M := 2^(br (a+k)+1)
    let g := fun v=>∑ x∈H v,f x
    have hg (v) : 0 ≤ g v := by unfold g; exact Finset.sum_nonneg (fun x _=>hf x)
    have hK : K ≤ V.card := (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (hred _ (by omega))).trans hVc.1
    obtain ⟨A,hA,hAcard,hAvg⟩ := renWeighted_subset_average V g K (fun v _=>hg v) hK
    let W := A.biUnion H
    have hRR : R.image π=V := by
      have he := renBranchDescendants_image G T a (a+k) (a+k+1) (by omega) (by omega) q
      rw [show a+k-a=k by omega] at he
      exact he
    have hTop (v) (hvA : v∈A) (x) (hx : x∈H v) : renBranchAddr T k x=v := by
      have hx' := hHsub v (hA hvA) hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx'
      rw [renBranchAddr_add]
      exact (Finset.mem_filter.mp hy).2
    have hVp (v) (hvA : v∈A) : renBranchAddr T 1 v=q := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (hA hvA)
      rw [renBranchAddr_add]
      exact (Finset.mem_filter.mp hy).2
    have hAn : A.Nonempty := Finset.card_pos.mp (by rw [hAcard]; unfold K; positivity)
    obtain ⟨hWn,hWTop,hWmid,hWbr⟩ := renBranch_thin_glue T k q A H hAn hVp
      (fun v hv=>hHn v (hA hv)) hTop (fun i=>red (a+i)) (fun v hv i hi u hu=>hHbr v (hA hv) i hi u hu)
    have hWsub : W⊆R := by
      intro x hx
      obtain ⟨v,hvA,hxv⟩ := Finset.mem_biUnion.mp hx
      have hv' : v∈R.image π := by rw [hRR]; exact hA hvA
      have he := renBranchDescendants_fibre G T a (a+k) (a+k+1) (by omega) (by omega) q v (by simpa [show a+k-a=k by omega,π,R] using hv')
      have hx' := hHsub v (hA hvA) hxv
      rw [←he] at hx'
      exact (Finset.mem_filter.mp hx').1
    have hWdisj : ∀ v∈A,∀ u∈A,v≠u→Disjoint (H v) (H u) := by
      intro v hv u hu hne
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact hne ((hTop v hv x hx).symm.trans (hTop u hu x hx'))
    have hWcard : W.card=2^(∑ i∈Finset.range (k+1),red (a+i)) := by
      unfold W
      rw [Finset.card_biUnion hWdisj,Finset.sum_range_succ,pow_add]
      calc
        _ = ∑ _v∈A,2^(∑ i∈Finset.range k,red (a+i)) := Finset.sum_congr rfl (fun v hv=>hHcard v (hA hv))
        _ = _ := by simp [hAcard,K,Nat.mul_comm]
    have hRsum : ∑ x∈R,f x=∑ v∈V,∑ x∈renBranchDescendants G T a (a+k) v,f x := by
      have hmaps : ∀ x∈R,π x∈V := by rw [←hRR]; exact fun x hx=>Finset.mem_image_of_mem _ hx
      rw [←Finset.sum_fiberwise_of_maps_to hmaps f]
      apply Finset.sum_congr rfl
      intro v hv
      have hv' : v∈R.image π := by rwa [hRR]
      have he := renBranchDescendants_fibre G T a (a+k) (a+k+1) (by omega) (by omega) q v (by simpa [show a+k-a=k by omega,π,R] using hv')
      rw [show R.filter (fun x=>π x=v)=renBranchDescendants G T a (a+k) v from by simpa [show a+k-a=k by omega,π,R] using he]
    have hSum : L*(∑ x∈R,f x) ≤ U*(∑ v∈V,g v) := by
      rw [hRsum,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum (fun v hv=>hHavg v hv)
    have hM : (V.card:ℝ) ≤ (M:ℝ) := by exact_mod_cast hVc.2
    have hWA : ∑ x∈W,f x=∑ v∈A,g v := renBranch_thin_glue_sum T k A H hTop f
    have hAvg' : (K:ℝ)*(∑ v∈V,g v) ≤ (M:ℝ)*(∑ x∈W,f x) := by
      rw [hWA]
      exact hAvg.trans (mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg (fun v _=>hg v)))
    have hGain : (L*(K:ℝ))*(∑ x∈R,f x) ≤ (U*(M:ℝ))*(∑ x∈W,f x) := by
      calc
        _ = (K:ℝ)*(L*(∑ x∈R,f x)) := by ring
        _  ≤  (K:ℝ)*(U*(∑ v∈V,g v)) := mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)
        _ = U*((K:ℝ)*(∑ v∈V,g v)) := by ring
        _  ≤  U*((M:ℝ)*(∑ x∈W,f x)) := mul_le_mul_of_nonneg_left hAvg' (by unfold U; positivity)
        _ = _ := by ring
    refine ⟨W,by simpa [R,Nat.add_assoc] using hWsub,hWn,by simpa using hWcard,?_,?_⟩
    · intro i hi u hu
      by_cases hik : i < k
      · exact hWbr i hik u hu
      have hik' : i=k := by omega
      subst i
      rw [hWTop] at hu
      have hu' := Finset.mem_singleton.mp hu
      subst u
      have he : renBranchDescendants W T k (k+1) q=A := by
        unfold renBranchDescendants
        have hfilter : W.filter (fun x=>renBranchAddr T (k+1) x=q)=W := by
          apply Finset.filter_true_of_mem
          intro x hx
          have hh : renBranchAddr T (k+1) x∈W.image (renBranchAddr T (k+1)) := Finset.mem_image_of_mem _ hx
          rw [hWTop] at hh
          exact Finset.mem_singleton.mp hh
        rw [hfilter,hWmid]
      rw [he,hAcard]
    · rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have hL : (2:ℝ)^((∑ i∈Finset.range k,red (a+i))+red (a+k))=L*K := by
        unfold L K; push_cast; rw [pow_add]
      have hU : (2:ℝ)^((∑ i∈Finset.range k,br (a+i))+br (a+k)+(k+1))=U*M := by
        unfold U M; push_cast; rw [show (∑ i∈Finset.range k,br (a+i))+br (a+k)+(k+1)=(∑ i∈Finset.range k,br (a+i))+k+(br (a+k)+1) by omega,pow_add]
      rw [hL,hU]
      simpa [R,Nat.add_assoc] using hGain

end
end Falconer
