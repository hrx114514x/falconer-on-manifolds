import Falconer.RenBranchHighDepth
import Falconer.RenBranchGapSchedule

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Deterministic structured branching decomposition at an exact
integer block depth. The endpoints are genuine contact labels of the
original path. The high intervals give a uniform positive fraction
of total depth and local linearity; all intermediate gaps satisfy
baseline superlinearity. All length losses are explicit. -/
theorem renBranchStructured_exact_depth_with_original_error
    (f : ℕ→ℝ) (D q t e eOrig η : ℝ) (l r m : ℕ)
    (hD : 0<D) (hq : 0≤q) (hqt : q<t) (he : 0≤e) (hη : 0<η) (heOrig0 : 0≤eOrig) (heOrig : eOrig≤e)
    (hl : 0<l) (hr : 0<r) (hm : 0<m)
    (hres : D≤η*r) (hbad : D^2/((m:ℝ)*η^2)≤e)
    (hlong : 2*D<(t-q)/2*(l:ℝ))
    (h0 : f 0=0)
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤D*((b:ℝ)-a))
    (hPrefix : ∀ i ≤ l*r^m,(t:ℝ)*i-eOrig*((l*r^m:ℕ):ℝ)≤f i) :
    let N := l*r^m
    ∃ n : ℕ, n≤r^m ∧ ∃ a b : ℕ→ℕ,
      a n=N ∧
      (∀ i < n,a i<b i ∧ b i≤N ∧ b i≤a (i+1)) ∧
      (∀ i < n,(t-q)/2*(l:ℝ)/(2*D)≤(b i:ℝ)-a i ∧
        q+(t-q)/4≤(f (b i)-f (a i))/((b i:ℝ)-a i) ∧
        ∀ x:ℕ,a i ≤ x → x≤b i →
          |f x-f (a i)-((f (b i)-f (a i))/((b i:ℝ)-a i))*((x:ℝ)-a i)|≤
            (32*D*η/(t-q))*((b i:ℝ)-a i)) ∧
      ((t-q)/(4*D))*(((t-q)/2-(1+D)*e)/D)*(N:ℝ)≤
        ∑ i∈Finset.range n,((b i:ℝ)-a i) ∧
      (∀ i ≤ n,
        let c := if i=0 then 0 else b (i-1)
        c≤a i ∧ ∀ x:ℕ,c ≤ x → x≤a i →
          f c+q*((x:ℝ)-c)-eOrig*(N:ℝ)≤f x) ∧
      (∑ i∈Finset.range n,((b i:ℝ)-a i))+
        (∑ i∈Finset.range (n+1),((a i:ℝ)-(if i=0 then 0 else b (i-1))))=N := by
  dsimp only
  let N := l*r^m
  obtain ⟨j,hjm,hsmall⟩ := renBranchBlock_choose_level f D η l r m hl hr hm hD.le hη hLip
  let L := l*r^(m-j)
  let w := l*r^(m-j-1)
  let M := r^j
  let B := renBranchBadBlocks f w r M η
  let g := fun i:ℕ=>f i-q*i
  let h := renBranchSuffixMin N g
  let H := (Finset.range M).filter fun i=>i∉B ∧ (t-q)/2*(L:ℝ)≤h ((i+1)*L)-h (i*L)
  have hL : 0<L := by positivity
  have hw : 0<w := by positivity
  have hLlarg : l≤L := by unfold L; exact le_mul_of_one_le_right' (Nat.succ_le_of_lt (pow_pos hr (m-j)))
  have hMN : M*L=N := by
    unfold M L N
    calc
      _ = l*(r^j*r^(m-j)) := by ring
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le hjm.le]
  have hW : r*w=L := by
    calc
      _ = l*r^((m-j-1)+1) := by unfold w; rw [pow_succ]; ring
      _ = _ := by unfold L; congr 2; omega
  have hB : B⊆Finset.range M := Finset.filter_subset _ _
  have hH : H⊆Finset.range M := Finset.filter_subset _ _
  have hBsmall : (B.card:ℝ)*L≤e*((M*L:ℕ):ℝ) := by
    change (B.card:ℝ)*L≤_ at hsmall
    rw [hMN]
    apply hsmall.trans
    calc
      _ = (D^2/((m:ℝ)*η^2))*(N:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg _)
  have hTotal : (t-e)*((M*L:ℕ):ℝ)≤f (M*L) := by
    rw [hMN]
    have hh := hPrefix N le_rfl
    linarith only [hh,mul_le_mul_of_nonneg_right heOrig (Nat.cast_nonneg N)]
  have hHigh := renBranchHighBlocks_depth f D q t e L M hD hq hqt he hL h0 hTotal hLip B hB hBsmall
  rw [hMN] at hHigh
  change (((t-q)/2-(1+D)*e)/D)*(N:ℝ)≤(H.card:ℝ)*L at hHigh
  have hlong' : 2*D<(t-q)/2*(L:ℝ) :=
    hlong.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hLlarg) (by linarith))
  have hGood (i : ℕ) (hi : i∈H) :
      i∉B ∧ ∀ x:ℕ,i*L ≤ x → x≤(i+1)*L →
        |f x-f (i*L)-renBranchBlockSlope f L i*((x:ℝ)-i*L)|≤2*η*(L:ℝ) := by
    have hB' := (Finset.mem_filter.mp hi).2.1
    refine ⟨hB',?_⟩
    intro x hx hx'
    have hh := renBranchBlock_good_linear f D η w r M i hw hr hD.le hη hres hLip
      (Finset.mem_range.mp (hH hi)) hB' x (by rwa [hW]) (by rwa [hW])
    rwa [hW] at hh
  obtain ⟨u,v,hUV⟩ := renBranchHighBlocks_contacts f D q t (2*η*(L:ℝ)) L M hD hq hqt
    (by positivity) hL hlong' hLip B H hH hGood
    (fun i hi=>by rw [hMN]; exact (Finset.mem_filter.mp hi).2.2)
  have hUVN (i : ℕ) (hi : i∈H) : i*L≤u i ∧ u i<v i ∧ v i<(i+1)*L ∧ v i≤N := by
    obtain ⟨hu,hv,hv',_⟩ := hUV i hi
    exact ⟨hu,hv,hv',hv'.le.trans (by rw [←hMN]; exact Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr (Finset.mem_range.mp (hH hi))))⟩
  obtain ⟨a,b,hOrder,hEnd,hOrd,hCover,hOrig,hSum,hTot⟩ := renBranch_contact_gap_schedule H L N u v hL hUVN
  have hcard : H.card≤r^m := (Finset.card_le_card hH).trans (by simp [M]; exact Nat.pow_le_pow_right hr hjm.le)
  refine ⟨H.card,hcard,a,b,hEnd,fun i hi=>⟨(hOrder i hi).1,(hOrder i hi).2,hOrd i hi⟩,?_,?_,?_,hTot⟩
  · intro i hi
    obtain ⟨j,hj,ha,hb⟩ := hOrig i hi
    rw [ha,hb]
    obtain ⟨_,_,_,hLen,hSlope,_,_,hLin⟩ := hUV j hj
    refine ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hLlarg)
      (by linarith)) (by positivity)).trans hLen,hSlope,?_⟩
    intro x hx hx'
    have hh := hLin x hx hx'
    apply hh.trans_eq
    have hz : 0<((t-q)/2)*(L:ℝ) := mul_pos (by linarith) (by exact_mod_cast hL)
    field_simp [hz.ne',sub_ne_zero.mpr hqt.ne',show (L:ℝ)≠0 by exact_mod_cast hL.ne']
    ring
  · rw [hSum]
    calc
      _ = ((t-q)/(4*D))*((((t-q)/2-(1+D)*e)/D)*(N:ℝ)) := by ring
      _ ≤ ((t-q)/(4*D))*((H.card:ℝ)*L) := mul_le_mul_of_nonneg_left hHigh (div_nonneg (sub_nonneg.mpr hqt.le) (by positivity))
      _ = ∑ _i∈H,(t-q)/2*(L:ℝ)/(2*D) := by simp [nsmul_eq_mul]; field_simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun i hi=>(hUV i hi).2.2.2.1)
  · apply renBranch_contact_gap_problem f N H.card q (eOrig*(N:ℝ)) a b h0
      (fun x hx=>by have hh := hPrefix x hx; nlinarith only [hh,mul_le_mul_of_nonneg_right hqt.le (Nat.cast_nonneg x)])
    · intro i hi
      obtain ⟨j,hj,ha,hb⟩ := hOrig i hi
      rw [hb,←hMN]
      exact (hUV j hj).2.2.2.2.2.2.1
    · exact hOrd
    · intro i hi
      by_cases heq : i=H.card
      · rw [heq,hEnd]
      · exact (hOrder i (lt_of_le_of_ne hi heq)).1.le.trans (hOrder i (lt_of_le_of_ne hi heq)).2
    · positivity

end
end Falconer
