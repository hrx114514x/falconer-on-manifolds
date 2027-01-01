import Falconer.RenBranchSuffixContact
import Mathlib.Data.Finset.Sort

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Ordered original high intervals and complementary gaps. The sum
of all lengths is literally the original depth; no uncharged segment
is hidden in the partition. The first gap starts from zero, every
other gap starts at an original contact endpoint. -/
theorem renBranch_contact_gap_schedule (H : Finset ℕ) (L N : ℕ) (u v : ℕ→ℕ)
    (hL : 0<L) (hH : ∀ i∈H,i*L≤u i ∧ u i<v i ∧ v i<(i+1)*L ∧ v i≤N) :
    ∃ a b : ℕ→ℕ,
      (∀ i < H.card, a i < b i ∧ b i≤N) ∧
      a H.card=N ∧
      (∀ i < H.card, b i≤a (i+1)) ∧
      (∀ i∈H, ∃ j < H.card,a j=u i ∧ b j=v i) ∧
      (∀ j < H.card, ∃ i∈H,a j=u i ∧ b j=v i) ∧
      (∑ i∈Finset.range H.card,((b i:ℝ)-a i))=
        ∑ i∈H,((v i:ℝ)-u i) ∧
      (∑ i∈Finset.range H.card,((b i:ℝ)-a i))+
        (∑ i∈Finset.range (H.card+1),((a i:ℝ)-(if i=0 then 0 else b (i-1))))=N := by
  let F := H.orderEmbOfFin rfl
  let a := fun i=>if hi : i<H.card then u (F ⟨i,hi⟩) else N
  let b := fun i=>if hi : i<H.card then v (F ⟨i,hi⟩) else N
  have hFa (i : ℕ) (hi : i<H.card) : F ⟨i,hi⟩∈H := H.orderEmbOfFin_mem rfl _
  have ha (i : ℕ) (hi : i<H.card) : a i=u (F ⟨i,hi⟩) := dif_pos hi
  have hb (i : ℕ) (hi : i<H.card) : b i=v (F ⟨i,hi⟩) := dif_pos hi
  have hAend : a H.card=N := dif_neg (lt_irrefl _)
  have hBA (i : ℕ) (hi : i<H.card) : b i≤a (i+1) := by
    rw [hb i hi]
    by_cases hnext : i+1<H.card
    · rw [ha _ hnext]
      have hF : F ⟨i,hi⟩<F ⟨i+1,hnext⟩ := F.strictMono (by exact Nat.lt_succ_self _)
      have hblock : (F ⟨i,hi⟩+1)*L≤F ⟨i+1,hnext⟩*L := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr hF)
      exact (hH _ (hFa i hi)).2.2.1.le.trans (hblock.trans (hH _ (hFa _ hnext)).1)
    · have he : a (i+1)=N := dif_neg hnext
      rw [he]
      exact (hH _ (hFa i hi)).2.2.2
  have hsum (f : ℕ→ℝ) :
      ∑ i:Fin H.card,f (F i)=∑ i∈H,f i := by
    calc
      _ = ∑ i∈Finset.univ.map F.toEmbedding,f i := (Finset.sum_map _ _ _).symm
      _ = _ := congrArg (fun S=>∑ i∈S,f i) (H.map_orderEmbOfFin_univ rfl)
  have hsumHi : (∑ i∈Finset.range H.card,((b i:ℝ)-a i))=∑ i∈H,((v i:ℝ)-u i) := by
    rw [←Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i:Fin H.card,((v (F i):ℝ)-u (F i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ha i i.isLt,hb i i.isLt]
      _ = _ := hsum (fun i=>(v i:ℝ)-u i)
  have hshift : ∑ i∈Finset.range (H.card+1),((if i=0 then 0 else b (i-1):ℕ):ℝ)=
      ∑ i∈Finset.range H.card,(b i:ℝ) := by
    rw [Finset.sum_range_succ']
    simp
  have htotal : (∑ i∈Finset.range H.card,((b i:ℝ)-a i))+
        (∑ i∈Finset.range (H.card+1),((a i:ℝ)-(if i=0 then 0 else b (i-1))))=N := by
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hshift,Finset.sum_range_succ,hAend]
    ring
  refine ⟨a,b,?_,hAend,hBA,?_,?_,hsumHi,htotal⟩
  · intro i hi
    rw [ha i hi,hb i hi]
    exact ⟨(hH _ (hFa i hi)).2.1,(hH _ (hFa i hi)).2.2.2⟩
  · intro i hi
    have hh : i∈Set.range F := by rw [H.range_orderEmbOfFin rfl]; exact hi
    obtain ⟨j,rfl⟩ := hh
    exact ⟨j,j.isLt,ha _ j.isLt,hb _ j.isLt⟩
  · intro j hj
    exact ⟨F ⟨j,hj⟩,hFa j hj,ha j hj,hb j hj⟩

/-- Complement gap begins at a true contact, except the initial gap
which starts at zero and inherits the original global prefix error. -/
theorem renBranch_contact_gap_problem
    (f : ℕ→ℝ) (N n : ℕ) (q err : ℝ) (a b : ℕ→ℕ)
    (h0 : f 0=0)
    (hPrefix : ∀ x ≤ N,q*(x:ℝ)-err≤f x)
    (hContact : ∀ i < n,renBranchSuffixMin N (fun x=>f x-q*x) (b i)=f (b i)-q*b i)
    (hOrd : ∀ i < n,b i≤a (i+1))
    (hbound : ∀ i ≤ n,a i≤N)
    (herr : 0≤err) :
    ∀ i ≤ n,
      let c := if i=0 then 0 else b (i-1)
      c≤a i ∧ ∀ x:ℕ,c ≤ x → x≤a i → f c+q*((x:ℝ)-c)-err≤f x := by
  intro i hi
  dsimp only
  by_cases h : i=0
  · rw [if_pos h]
    refine ⟨Nat.zero_le _,?_⟩
    intro x hx hx'
    simp only [h0,Nat.cast_zero,sub_zero,zero_add]
    exact hPrefix x (hx'.trans (hbound i hi))
  · rw [if_neg h]
    have hprev : i-1<n := by omega
    have he : (i-1)+1=i := by omega
    have hstart : b (i-1)≤a i := by rw [←he]; exact hOrd _ hprev
    refine ⟨hstart,?_⟩
    intro x hx hx'
    have hh := renBranchSuffixMin_gap_superlinear N f q (b (i-1)) (a i) hstart (hbound i hi)
      (hContact _ hprev) x hx hx'
    linarith

/-- Discarding only intervals shorter than a prescribed minimum
depth costs at most their count times that minimum depth. -/
theorem renBranch_short_gap_depth (n : ℕ) (a b : ℕ→ℕ) (r : ℝ) (hr : 0≤r) :
    let S := (Finset.range (n+1)).filter fun i=>((a i:ℝ)-(if i=0 then 0 else b (i-1)))<r
    (∑ i∈S,((a i:ℝ)-(if i=0 then 0 else b (i-1))))≤(n+1:ℕ)*r := by
  dsimp only
  let S := (Finset.range (n+1)).filter fun i=>((a i:ℝ)-(if i=0 then 0 else b (i-1)))<r
  have hc : S.card≤n+1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  change (∑ i∈S,((a i:ℝ)-(if i=0 then 0 else b (i-1))))≤(n+1:ℕ)*r
  calc
    _ ≤ ∑ _i∈S,r := Finset.sum_le_sum fun i hi=>(Finset.mem_filter.mp hi).2.le
    _ = (S.card:ℝ)*r := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hr

end
end Falconer
