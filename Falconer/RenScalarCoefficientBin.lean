import Falconer.RenScalarRoundLaw

namespace Falconer
noncomputable section
open Finset Set Metric
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ω α : Type*} [Fintype ω] [DecidableEq α]

/-- Weighted pigeonhole on actual selected indices, preserving all
original weights in the chosen label fiber. -/
theorem renWeighted_fiber_select (S : Finset ω) (w : ω→ℝ) (z : ω→α)
    (hw : ∀i,0≤w i) (hS : S.Nonempty) {K : ℝ} (hK : 0<K)
    (hcard : ((S.image z).card:ℝ)≤K) :
    ∃ k∈S.image z, (∑i∈S,w i)/K≤∑i∈S.filter (fun i=>z i=k),w i := by
  let f := fun k=>∑i∈S.filter (fun i=>z i=k),w i
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (S.image z) f (hS.image _)
  refine ⟨k,hk,?_⟩
  have hnon : 0≤f k := Finset.sum_nonneg fun i _=>hw i
  apply (div_le_iff₀ hK).mpr
  calc
    _ = ∑a∈S.image z,f a := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun i hi=>mem_image_of_mem z hi) w
    _ ≤ ∑_a∈S.image z,f k := Finset.sum_le_sum hmax
    _ = ((S.image z).card:ℝ)*f k := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard hnon).trans_eq (mul_comm _ _)

/-- Bounded original multiplier labels occupy finitely many floor
cells at the chosen relative mesh, with an explicit cardinal bound. -/
theorem renCoefficientBins_card (S : Finset ω) (x : ω→ℝ) {B ℓ : ℝ}
    (hB : 0≤B) (hℓ : 0<ℓ) (hx : ∀i∈S,|x i|≤B) :
    ((S.image (fun i=>⌊x i/ℓ⌋)).card:ℝ)≤2*B/ℓ+2 := by
  have hsub : S.image (fun i=>⌊x i/ℓ⌋)⊆Finset.Icc ⌊-B/ℓ⌋ ⌊B/ℓ⌋ := by
    intro k hk
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hk
    rw [Finset.mem_Icc]
    obtain ⟨hl,hu⟩:=abs_le.mp (hx i hi)
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hℓ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hu hℓ.le)⟩
  have H := Finset.card_le_card hsub
  rw [Int.card_Icc] at H
  have hp : 0≤⌊B/ℓ⌋+1-⌊-B/ℓ⌋ := by
    have H' := Int.floor_mono (div_le_div_of_nonneg_right (by linarith : -B≤B) hℓ.le)
    omega
  have HH : ((S.image (fun i=>⌊x i/ℓ⌋)).card:ℝ)≤
      ((⌊B/ℓ⌋:ℤ):ℝ)+1-((⌊-B/ℓ⌋:ℤ):ℝ) := by
    exact_mod_cast (show ((S.image (fun i=>⌊x i/ℓ⌋)).card:ℤ)≤⌊B/ℓ⌋+1-⌊-B/ℓ⌋ by
      exact (Int.ofNat_le.mpr H).trans_eq (Int.toNat_of_nonneg hp))
  have h1 := Int.floor_le (B/ℓ)
  have h2 := Int.lt_floor_add_one (-B/ℓ)
  have he : -B/ℓ=-(B/ℓ) := neg_div _ _
  linarith [show 2*B/ℓ=2*(B/ℓ) by ring,he]

/-- A positive fraction of the genuine multiplier mass lies in a
single relative-width cell. All normalized ratios of retained
multipliers about any retained base lie in the prescribed
neighborhood of the identity. -/
theorem renCoefficientBin_select (S : Finset ω) (w x : ω→ℝ)
    (hw : ∀i,0≤w i) {B b r : ℝ} (hB : 0≤B) (hb : 0<b) (hr : 0<r)
    (hx : ∀i∈S,b≤|x i| ∧ |x i|≤B)
    (hm : 0<∑i∈S,w i) :
    ∃ T : Finset ω, T⊆S ∧ T.Nonempty ∧
      (∑i∈S,w i)/(4*B/(b*r)+2)≤∑i∈T,w i ∧
      ∀i∈T, ∀j∈T, |x i/x j-1|<r := by
  let ℓ := b*r/2
  have hℓ : 0<ℓ := by positivity
  have hS : S.Nonempty := by
    by_contra H
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty] at hm
    exact (lt_irrefl 0 hm)
  let K := 2*B/ℓ+2
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨k,hk,hMass⟩ := renWeighted_fiber_select S w (fun i=>⌊x i/ℓ⌋)
    hw hS hK (renCoefficientBins_card S x hB hℓ (fun i hi=>(hx i hi).2))
  let T := S.filter (fun i=>⌊x i/ℓ⌋=k)
  have he : K=4*B/(b*r)+2 := by dsimp [K,ℓ]; field_simp [hb.ne',hr.ne']; ring
  rw [he] at hMass
  refine ⟨T,Finset.filter_subset _ _,?_,hMass,?_⟩
  · obtain ⟨i,hi,rfl⟩:=mem_image.mp hk
    exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  · intro i hi j hj
    have hiS := (mem_filter.mp hi).1
    have hjS := (mem_filter.mp hj).1
    have hsame := TranslatedBinCollision.same_bin_distance hℓ
      (show x i∈TranslatedBinCollision.bin ℓ k from (mem_filter.mp hi).2)
      (show x j∈TranslatedBinCollision.bin ℓ k from (mem_filter.mp hj).2)
    have hja : 0 < |x j| := hb.trans_le (hx j hjS).1
    have he' : x i/x j-1=(x i-x j)/x j := by field_simp [abs_pos.mp hja]
    rw [he',abs_div]
    apply (div_lt_iff₀ hja).mpr
    apply hsame.trans_le
    dsimp [ℓ]
    nlinarith [mul_le_mul_of_nonneg_right (hx j hjS).1 hr.le,mul_pos hb hr]

end
end Falconer
