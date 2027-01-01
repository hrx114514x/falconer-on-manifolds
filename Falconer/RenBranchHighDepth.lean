import Falconer.RenBranchHighContact
import Falconer.RenBranchChooseLevel
import Falconer.RenMultiscaleDepthGain

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- The real suffix-envelope rise forces many good high-rise blocks;
the bounded nonlinear portion is the only discarded depth. -/
theorem renBranchHighBlocks_depth (f : ℕ→ℝ) (D q t e : ℝ) (L M : ℕ)
    (hD : 0<D) (hq : 0≤q) (hqt : q<t) (he : 0≤e) (hL : 0<L)
    (h0 : f 0=0) (hTotal : (t-e)*((M*L:ℕ):ℝ)≤f (M*L))
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤D*((b:ℝ)-a))
    (B : Finset ℕ) (hB : B⊆Finset.range M) (hBsmall : (B.card:ℝ)*L≤e*((M*L:ℕ):ℝ)) :
    let N := M*L
    let g := fun i:ℕ=>f i-q*i
    let h := renBranchSuffixMin N g
    let H := (Finset.range M).filter fun i=>i∉B ∧ (t-q)/2*(L:ℝ)≤h ((i+1)*L)-h (i*L)
    (((t-q)/2-(1+D)*e)/D)*N≤(H.card:ℝ)*L := by
  dsimp only
  let N := M*L
  let g := fun i:ℕ=>f i-q*i
  let h := renBranchSuffixMin N g
  let H := (Finset.range M).filter fun i=>i∉B ∧ (t-q)/2*(L:ℝ)≤h ((i+1)*L)-h (i*L)
  let S := fun i=> (h ((i+1)*L)-h (i*L))/(L:ℝ)
  have hL' : 0<(L:ℝ) := by exact_mod_cast hL
  have hstep : ∀ i < N,g (i+1)≤g i+D := by
    intro i hi
    have hh := (hLip i (i+1) (by omega)).2
    dsimp [g]
    push_cast at hh ⊢
    linarith
  have hS (i : ℕ) (hi : i∈Finset.range M) : S i≤D := by
    have hii : (i+1)*L≤N := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))
    have hh := renBranchSuffixMin_Lip N g D hD.le hstep (i*L) ((i+1)*L)
      (Nat.mul_le_mul_right L (Nat.le_succ i)) hii
    unfold S
    apply (div_le_iff₀ hL').mpr
    convert hh using 1 <;> push_cast <;> ring
  have hlo (i : ℕ) (hi : i∈Finset.range M) (hiH : i∉H) (hiB : i∉B) :
      S i≤(0+(t-q))/2 := by
    unfold S
    apply (div_le_iff₀ hL').mpr
    by_contra! Hbad
    exact hiH (Finset.mem_filter.mpr ⟨hi,hiB,by linarith only [Hbad]⟩)
  have h0' : h 0≤0 := by
    exact (renBranchSuffixMin_le N g 0 0 le_rfl (Nat.zero_le _)).trans_eq (by simp [g,h0])
  have hN : h N=g N := by
    obtain ⟨j,hj,hj',heq⟩ := renBranchSuffixMin_attained N g N le_rfl
    rwa [le_antisymm hj' hj] at heq
  have hSum : ∑ i∈Finset.range M,(L:ℝ)*S i=h N-h 0 := by
    unfold S
    simp_rw [mul_div_cancel₀ _ hL'.ne']
    have hh := renBranch_sum_step_telescoping h 0 L M
    simpa [N] using hh
  have hAvg : (t-q-e)*(N:ℝ)≤∑ i∈Finset.range M,(L:ℝ)*S i := by
    rw [hSum,hN]
    unfold g N
    linarith only [hTotal,h0']
  have hh := renMultiscale_high_depth (Finset.range M) H B (fun _=>(L:ℝ)) S (N:ℝ) D 0 (t-q) e
    hD (Nat.cast_nonneg _) (by norm_num) (sub_pos.mpr hqt) he (Finset.filter_subset _ _) hB
    (fun _ _=>hL'.le) hS hlo (by simp [N,nsmul_eq_mul]) (by simpa using hAvg)
    (by simpa [N,nsmul_eq_mul] using hBsmall)
  simpa [nsmul_eq_mul,H,N] using hh

/-- Actual high regular intervals at the chosen good level, all
retaining the original contact endpoints. Their total depth is a
fixed positive fraction when the nonlinear depth and Frostman error
are small. -/
theorem renBranchHighBlocks_contacts (f : ℕ→ℝ) (D q t E : ℝ) (L M : ℕ)
    (hD : 0<D) (hq : 0≤q) (hqt : q<t) (hE : 0≤E) (hL : 0<L)
    (hlong : 2*D<(t-q)/2*(L:ℝ))
    (hLip : ∀ a b:ℕ,a ≤ b → 0≤f b-f a ∧ f b-f a≤D*((b:ℝ)-a))
    (B : Finset ℕ) (H : Finset ℕ) (hH : H⊆Finset.range M)
    (hGood : ∀ i∈H, i∉B ∧ ∀ x:ℕ,i*L ≤ x → x≤(i+1)*L →
      |f x-f (i*L)-renBranchBlockSlope f L i*((x:ℝ)-i*L)|≤E)
    (hRise : ∀ i∈H, (t-q)/2*(L:ℝ)≤
      renBranchSuffixMin (M*L) (fun j=>f j-q*j) ((i+1)*L)-
      renBranchSuffixMin (M*L) (fun j=>f j-q*j) (i*L)) :
    ∃ u v : ℕ→ℕ, ∀ i∈H,
      i*L≤u i ∧ u i<v i ∧ v i<(i+1)*L ∧
      (t-q)/2*(L:ℝ)/(2*D)≤(v i:ℝ)-u i ∧
      q+(t-q)/4≤(f (v i)-f (u i))/((v i:ℝ)-u i) ∧
      renBranchSuffixMin (M*L) (fun j=>f j-q*j) (u i)=f (u i)-q*u i ∧
      renBranchSuffixMin (M*L) (fun j=>f j-q*j) (v i)=f (v i)-q*v i ∧
      ∀ x:ℕ,u i ≤ x → x≤v i →
        |f x-f (u i)-((f (v i)-f (u i))/((v i:ℝ)-u i))*((x:ℝ)-u i)|≤
          (8*D*E/((t-q)/2*(L:ℝ)))*((v i:ℝ)-u i) := by
  have Hexists (i : ℕ) (hi : i∈H) : ∃ u v,
      i*L≤u ∧ u<v ∧ v<(i+1)*L ∧
      (t-q)/2*(L:ℝ)/(2*D)≤(v:ℝ)-u ∧
      q+(t-q)/4≤(f v-f u)/((v:ℝ)-u) ∧
      renBranchSuffixMin (M*L) (fun j=>f j-q*j) u=f u-q*u ∧
      renBranchSuffixMin (M*L) (fun j=>f j-q*j) v=f v-q*v ∧
      ∀ x:ℕ,u ≤ x → x≤v →
        |f x-f u-((f v-f u)/((v:ℝ)-u))*((x:ℝ)-u)|≤
          (8*D*E/((t-q)/2*(L:ℝ)))*((v:ℝ)-u) := by
    have hdif : ((i+1)*L:ℕ)-(i*L)=L := by rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
    have hdifR : (((i+1)*L:ℕ):ℝ)-((i*L:ℕ):ℝ)=L := by
      rw [←Nat.cast_sub (Nat.mul_le_mul_right L (Nat.le_succ i)),hdif]
    have hL' : (i*L)<(i+1)*L := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hL
    have hB' : (i+1)*L≤M*L := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr (Finset.mem_range.mp (hH hi)))
    have hlin' : ∀ x:ℕ,i*L ≤ x → x≤(i+1)*L →
      |f x-f (i*L)-renBranchBlockSlope f L i*((x:ℝ)-((i*L:ℕ):ℝ))|≤E := by
      intro x h₁ h₂
      push_cast
      exact (hGood i hi).2 x h₁ h₂
    obtain ⟨u,v,hu,hv,hv',hl,hs,huc,hvc,hLin⟩ := renBranch_high_contact_block (M*L) f (i*L) ((i+1)*L)
      D q ((t-q)/2) E (renBranchBlockSlope f L i) hD hq (by linarith) hE hL' hB'
      (by rwa [hdifR]) hLip hlin' (by rw [hdifR]; exact hRise i hi)
    rw [hdifR] at hl hLin
    refine ⟨u,v,hu,hv,hv',hl,?_,huc,hvc,hLin⟩
    convert hs using 1 <;> ring
  choose u v hu using Hexists
  exact ⟨fun i=>if hi:i∈H then u i hi else 0,fun i=>if hi:i∈H then v i hi else 0,
    fun i hi=>by simpa only [dif_pos hi] using hu i hi⟩

end
end Falconer
