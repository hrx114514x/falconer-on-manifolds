import Falconer.RenBranchForwardPath

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical

/-- Balanced integer exponent deletion at each genuine original branch
depth. The same λ is used at every depth, and all floors are natural. -/
def renBranchThinnedExponent (br : ℕ→ℕ) (l : ℝ) (i:ℕ) : ℕ :=
  ⌊l*(br i:ℝ)⌋₊

theorem renBranchThinnedExponent_bounds (br : ℕ→ℕ) {l : ℝ}
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (i:ℕ) :
    renBranchThinnedExponent br l i ≤ br i ∧
    0 ≤ l*(br i:ℝ)-(renBranchThinnedExponent br l i:ℝ) ∧
    l*(br i:ℝ)-(renBranchThinnedExponent br l i:ℝ) ≤ 1 := by
  have hfloor : (renBranchThinnedExponent br l i:ℝ) ≤ l*(br i:ℝ) :=
    Nat.floor_le (by positivity)
  have hupper : l*(br i:ℝ) ≤ (renBranchThinnedExponent br l i:ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hle : l*(br i:ℝ) ≤ br i := mul_le_of_le_one_left (Nat.cast_nonneg _) hl1
  exact ⟨by exact_mod_cast hfloor.trans hle,sub_nonneg.mpr hfloor,by linarith⟩

/-- Exact error of every original forward secant after balanced branch
thinning. The error is one-sided and pays at most one bit per original
block, i.e. (b-a)/T at the true physical depth. -/
theorem renBranchThinned_secant (br : ℕ→ℕ) (m T a b : ℕ) {l : ℝ}
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hT : 0 < T) (hab : a ≤ b) (hbm : b ≤ m) :
    let red := renBranchThinnedExponent br l
    let f := renBranchForwardPath br m T
    let g := renBranchForwardPath red m T
    0 ≤ l*(f b-f a)-(g b-g a) ∧
      l*(f b-f a)-(g b-g a) ≤ ((b-a:ℕ):ℝ)/T := by
  dsimp only
  let red := renBranchThinnedExponent br l
  let f := renBranchForwardPath br m T
  let g := renBranchForwardPath red m T
  have hTR : 0 < (T:ℝ) := by exact_mod_cast hT
  have hf := renBranchForwardPath_sub br m T a b hab hbm hT
  have hg := renBranchForwardPath_sub red m T a b hab hbm hT
  change (f b-f a)*(T:ℝ)=((∑ j∈Finset.range (b-a),br (m-b+j):ℕ):ℝ) at hf
  change (g b-g a)*(T:ℝ)=((∑ j∈Finset.range (b-a),red (m-b+j):ℕ):ℝ) at hg
  have he : (l*(f b-f a)-(g b-g a))*(T:ℝ) =
      ∑ j∈Finset.range (b-a),(l*(br (m-b+j):ℝ)-(red (m-b+j):ℝ)) := by
    rw [show (l*(f b-f a)-(g b-g a))*(T:ℝ)=l*((f b-f a)*(T:ℝ))-(g b-g a)*(T:ℝ) by ring,hf,hg]
    push_cast
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
  have hlo : 0 ≤ ∑ j∈Finset.range (b-a),(l*(br (m-b+j):ℝ)-(red (m-b+j):ℝ)) :=
    Finset.sum_nonneg (fun j _=>(renBranchThinnedExponent_bounds br hl hl1 (m-b+j)).2.1)
  have hup : (∑ j∈Finset.range (b-a),(l*(br (m-b+j):ℝ)-(red (m-b+j):ℝ))) ≤ ((b-a:ℕ):ℝ) := by
    calc
      _  ≤  ∑ _j∈Finset.range (b-a),(1:ℝ) :=
        Finset.sum_le_sum (fun j _=>(renBranchThinnedExponent_bounds br hl hl1 (m-b+j)).2.2)
      _ = _ := by simp
  constructor
  · apply (le_of_mul_le_mul_right _ hTR)
    change (0:ℝ)*T ≤ (l*(f b-f a)-(g b-g a))*(T:ℝ)
    rw [zero_mul,he]
    exact hlo
  · apply (le_div_iff₀ hTR).mpr
    change (l*(f b-f a)-(g b-g a))*(T:ℝ) ≤ ((b-a:ℕ):ℝ)
    rw [he]
    exact hup

/-- The thinned forward secant remains near-linear at any smaller
specified positive target q. The exact coefficient is q/s, not an
independent new slope hypothesis. -/
theorem renBranchThinned_nearLinear (br : ℕ→ℕ) (m T A B : ℕ)
    {q s E : ℝ} (hq : 0<q) (hqs : q ≤ s) (hE : 0 ≤ E)
    (hT : 0 < T) (hAB : A ≤ B) (hBm : B ≤ m)
    (hlin : ∀ i,A ≤ i → i ≤ B →
      |renBranchForwardPath br m T i-renBranchForwardPath br m T A-s*((i:ℝ)-A)| ≤ E) :
    let l := q/s
    let red := renBranchThinnedExponent br l
    0 < l ∧ l ≤ 1 ∧ (∀ i,red i ≤ br i) ∧
    ∀ i,A ≤ i → i ≤ B →
      |renBranchForwardPath red m T i-renBranchForwardPath red m T A-q*((i:ℝ)-A)| ≤
        E+((B-A:ℕ):ℝ)/T := by
  dsimp only
  let l := q/s
  let red := renBranchThinnedExponent br l
  have hs : 0 < s := hq.trans_le hqs
  have hl : 0 < l := div_pos hq hs
  have hl1 : l ≤ 1 := (div_le_one hs).mpr hqs
  have hls : l*s=q := by dsimp [l]; field_simp [hs.ne']
  have hTR : 0 < (T:ℝ) := by exact_mod_cast hT
  refine ⟨hl,hl1,fun i=>(renBranchThinnedExponent_bounds br hl.le hl1 i).1,?_⟩
  intro i hAi hiB
  let F := renBranchForwardPath br m T i-renBranchForwardPath br m T A
  let G := renBranchForwardPath red m T i-renBranchForwardPath red m T A
  let L := (i:ℝ)-A
  have H := renBranchThinned_secant br m T A i hl.le hl1 hT hAi (hiB.trans hBm)
  change 0 ≤ l*F-G ∧ l*F-G ≤ ((i-A:ℕ):ℝ)/T at H
  have Hlin := hlin i hAi hiB
  change |F-s*L| ≤ E at Hlin
  have he : G-q*L=l*(F-s*L)-(l*F-G) := by
    calc
      _ = G-(l*s)*L := by rw [hls]
      _ = _ := by ring
  change |G-q*L| ≤ E+((B-A:ℕ):ℝ)/T
  rw [he]
  calc
    _  ≤  |l*(F-s*L)|+|l*F-G| := abs_sub _ _
    _  ≤  l*E+((i-A:ℕ):ℝ)/T := by
      rw [abs_mul,abs_of_nonneg hl.le,abs_of_nonneg H.1]
      exact add_le_add (mul_le_mul_of_nonneg_left Hlin hl.le) H.2
    _  ≤  _ := add_le_add (mul_le_of_le_one_left hE hl1)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hiB A) hTR.le)

/-- Exact codimension-one branch target for a high-slope original
interval. In particular, red ≤ br at every original block, and on
the thinned interval the slope is d−1 with only one bit per block. -/
theorem renBranchThinned_codim_one (br : ℕ→ℕ) (m T A B d : ℕ)
    {s E : ℝ} (hd : 1 < d) (hs : (d:ℝ)-1<s) (hE : 0 ≤ E)
    (hT : 0 < T) (hAB : A ≤ B) (hBm : B ≤ m)
    (hlin : ∀ i,A ≤ i → i ≤ B →
      |renBranchForwardPath br m T i-renBranchForwardPath br m T A-s*((i:ℝ)-A)| ≤ E) :
    let l := ((d:ℝ)-1)/s
    let red := renBranchThinnedExponent br l
    0 < l ∧ l<1 ∧ (∀ i,red i ≤ br i) ∧
    ∀ i,A ≤ i → i ≤ B →
      |renBranchForwardPath red m T i-renBranchForwardPath red m T A-((d:ℝ)-1)*((i:ℝ)-A)| ≤
        E+((B-A:ℕ):ℝ)/T := by
  have hdR : 0<(d:ℝ)-1 := by
    have H : (1:ℝ)<d := by exact_mod_cast hd
    linarith
  have H := renBranchThinned_nearLinear br m T A B hdR hs.le hE hT hAB hBm hlin
  exact ⟨H.1,(div_lt_one (hdR.trans hs)).mpr hs,H.2.2.1,H.2.2.2⟩

/-- A local raw branch interval reindexed at its actual bottom depth
has exactly the original forward secants, including every intermediate
integer level. No new path/entropy is constructed. -/
theorem renBranchForwardPath_reindex_local (red : ℕ→ℕ) (m T a b j : ℕ)
    (hab : a ≤ b) (hbm : b ≤ m) (hj : j ≤ b-a) (hT : 0 < T) :
    let k := b-a
    let A := m-b
    renBranchForwardPath (fun i=>red (a+i)) k T j =
      renBranchForwardPath red m T (A+j)-renBranchForwardPath red m T A := by
  dsimp only
  let k := b-a
  let A := m-b
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast hT
  have hjk : j ≤ k := hj
  have hAj : A+j ≤ m := by unfold A; omega
  have hl := renBranchForwardPath_sub (fun i=>red (a+i)) k T 0 j (Nat.zero_le _) hjk hT
  rw [renBranchForwardPath_zero,sub_zero,Nat.sub_zero] at hl
  have hg := renBranchForwardPath_sub red m T A (A+j) (Nat.le_add_right _ _) hAj hT
  rw [Nat.add_sub_cancel_left] at hg
  apply (mul_left_inj' hTpos.ne').mp
  rw [hl,hg]
  norm_cast
  apply Finset.sum_congr rfl
  intro i hi
  change red (a+(k-j+i))=red (m-(A+j)+i)
  congr 1
  unfold k A
  omega

end
end Falconer
