import Falconer.RenScalarCoverBridge
import Falconer.RenSliceMeasureOverlap

namespace Falconer
noncomputable section
open Finset Set Metric MeasureTheory
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace Ω]

/-- Actual finite index BSG selections have a common real reference
with uniformly small mixed sumsets. The overlap is an exact
intersection of original indices, not merely an abstract large
overlap assumption. -/
theorem renRealUniformMixed (x : ι→ℝ) (y : κ→ℝ)
    [Nonempty ι] [Nonempty κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Ω→Finset ι) (J : Ω→Finset κ) (a : Ω→ℝ)
    (hI : ∀S : Finset ι,MeasurableSet (I ⁻¹' {S}))
    (hJ : ∀S : Finset κ,MeasurableSet (J ⁻¹' {S}))
    {h b ρ τ L U : ℝ} (hh : 0<h) (hb : 0<b) (hb1 : b≤1)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (hτ : 0≤τ) (hτ1 : τ≤1)
    (hL : 0<L) (hU : 0≤U)
    (hsepX : ∀i j,i≠j→h≤|x i-x j|)
    (hsepY : ∀i j,i≠j→h≤|y i-y j|)
    (H : ℕ) (ha : ∀ω,b≤|a ω| ∧ |a ω|≤H ∧ |(a ω)⁻¹|≤H)
    (hdI : ∀ω,ρ*(Fintype.card ι:ℝ)≤(I ω).card)
    (hdJ : ∀ω,τ*(Fintype.card κ:ℝ)≤(J ω).card)
    (hanchorI : ((2*⌈b⁻¹⌉+3).toNat:ℝ)*L≤((ρ*τ)^2/2)*(Fintype.card ι:ℝ))
    (hanchorJ : ((2*⌈b⁻¹⌉+3).toNat:ℝ)*L≤((ρ*τ)^2/2)*(Fintype.card κ:ℝ))
    (hs : ∀ω,(renBSGBallNum h (((I ω).image x:Set ℝ)+a ω • ((J ω).image y:Set ℝ)):ℝ)≤U) :
    ∃ ω₀ : Ω, ∃ G : Set Ω, ω₀∈G ∧ MeasurableSet G ∧ (ρ*τ)^2/2≤μ.real G ∧
      ∀ω∈G,(renBSGBallNum h (((I ω₀).image x:Set ℝ)+a ω • ((J ω₀).image y:Set ℝ)):ℝ)≤
        renSliceRuzsaCost 1^8*renSliceDilationCost 1 H^3*
          renSliceDilationCost 1 1^4*U^9/L^8 := by
  let D := ((2*⌈b⁻¹⌉+3).toNat:ℝ)
  have hD5 : 5≤D := by
    dsimp [D]
    have Hi : 1≤b⁻¹ := (one_le_inv₀ hb).mpr hb1
    have Hi' : (1:ℤ)≤⌈b⁻¹⌉ := by exact_mod_cast Hi.trans (Int.le_ceil _)
    exact_mod_cast (show 5≤(2*⌈b⁻¹⌉+3).toNat by omega)
  have hD : 0<D := by linarith
  have hqρ : (ρ*τ)^2/2≤ρ := by
    have H' := mul_le_mul_of_nonneg_left hτ1 hρ
    have H'' := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hρ hτ)
    nlinarith [mul_nonneg (mul_nonneg hρ hτ) (show 0≤1-ρ*τ by linarith)]
  have hqτ : (ρ*τ)^2/2≤τ := by
    have H' := mul_le_mul_of_nonneg_right hρ1 hτ
    have H'' := mul_le_mul_of_nonneg_right hτ1 (mul_nonneg hρ hτ)
    nlinarith [mul_nonneg (mul_nonneg hρ hτ) (show 0≤1-ρ*τ by linarith)]
  obtain ⟨ω₀,G,hω₀,hG,hGmass,hGoverlap⟩ := renOverlap_product_selected μ
    (Finset.univ : Finset ι) (Finset.univ : Finset κ) Finset.univ_nonempty Finset.univ_nonempty
    I J hI hJ ρ τ hρ hτ hρ1 hτ1 (fun _=>Finset.subset_univ _) (fun _=>Finset.subset_univ _)
    (fun ω=>by simpa using hdI ω) (fun ω=>by simpa using hdJ ω)
  let X := fun ω=>renScalarRealEquiv '' ((I ω).image x:Set ℝ)
  let Y := fun ω=>renScalarRealEquiv '' ((J ω).image y:Set ℝ)
  have hXb : ∀ω,renSliceBounded (X ω) := fun ω=>renRealFinite_bounded _
  have hYb : ∀ω,renSliceBounded (Y ω) := fun ω=>renRealFinite_bounded _
  have hxLow (ω : Ω) : L≤renBSGBallNum h (X ω) := by
    rw [renScalarRealBallNum]
    have H' := renSeparated_cover_lower x (I ω) hh (C:=1) (by norm_num) hsepX
    norm_num [Int.toNat] at H'
    have H'' := hanchorI.trans (mul_le_mul_of_nonneg_right hqρ (Nat.cast_nonneg _))
    have Ht := H''.trans ((hdI ω).trans H')
    have HH := (mul_le_mul_of_nonneg_right hD5 hL.le).trans Ht
    exact le_of_mul_le_mul_left (by simpa using HH) (by norm_num : (0:ℝ)<5)
  have hyLow (ω : Ω) : L≤renBSGBallNum h (a ω • Y ω) := by
    rw [←renScalarRealEquiv_image_smul,renScalarRealBallNum]
    have H' := renSeparated_cover_lower_scaled y (J ω) hh hb (ha ω).1 hsepY
    have H'' := hanchorJ.trans (mul_le_mul_of_nonneg_right hqτ (Nat.cast_nonneg _))
    have Ht := H''.trans ((hdJ ω).trans H')
    exact le_of_mul_le_mul_left (by simpa using Ht) hD
  have hs' (ω : Ω) : (renBSGBallNum h (X ω+a ω • Y ω):ℝ)≤U := by
    dsimp [X,Y]
    rw [←renScalarRealEquiv_image_mixed,renScalarRealBallNum]
    exact hs ω
  refine ⟨ω₀,G,hω₀,hG,hGmass,?_⟩
  intro ω hω
  obtain ⟨hIx,hJy⟩ := hGoverlap ω hω
  simp only [Finset.card_univ] at hIx hJy
  let Zx := renScalarRealEquiv '' (((I ω₀∩I ω).image x):Set ℝ)
  let Zy := renScalarRealEquiv '' (((J ω₀∩J ω).image y):Set ℝ)
  have hZX₀ : renSliceNear h 1 (X ω₀) Zx :=
    renRealFinite_near (Finset.image_subset_image Finset.inter_subset_left) hh
  have hZX : renSliceNear h 1 (X ω) Zx :=
    renRealFinite_near (Finset.image_subset_image Finset.inter_subset_right) hh
  have hZY₀ : renSliceNear h 1 (Y ω₀) Zy :=
    renRealFinite_near (Finset.image_subset_image Finset.inter_subset_left) hh
  have hZY : renSliceNear h 1 (Y ω) Zy :=
    renRealFinite_near (Finset.image_subset_image Finset.inter_subset_right) hh
  have hZXlow : L≤renBSGBallNum h Zx := by
    dsimp [Zx]
    rw [renScalarRealBallNum]
    have H' := renSeparated_cover_lower x (I ω₀∩I ω) hh (C:=1) (by norm_num) hsepX
    norm_num [Int.toNat] at H'
    have Ht := (mul_le_mul_of_nonneg_right hD5 hL.le).trans (hanchorI.trans (hIx.trans H'))
    exact le_of_mul_le_mul_left (by simpa using Ht) (by norm_num : (0:ℝ)<5)
  have hZYlow : L≤renBSGBallNum h Zy := by
    dsimp [Zy]
    rw [renScalarRealBallNum]
    have H' := renSeparated_cover_lower y (J ω₀∩J ω) hh (C:=1) (by norm_num) hsepY
    norm_num [Int.toNat] at H'
    have Ht := (mul_le_mul_of_nonneg_right hD5 hL.le).trans (hanchorJ.trans (hJy.trans H'))
    exact le_of_mul_le_mul_left (by simpa using Ht) (by norm_num : (0:ℝ)<5)
  have HA (ω : Ω) : a ω≠0 := abs_pos.mp (hb.trans_le (ha ω).1)
  have H' := renSlice_claim2 hh hL hU H 1 (X ω₀) (X ω) (Y ω₀) (Y ω) Zx Zy
    (hXb _) (hXb _) (hYb _) (hYb _) hZX₀ hZX hZY₀ hZY (a ω₀) (a ω)
    (HA _) (HA _) (ha ω).2.1 (ha ω₀).2.2 (ha ω).2.2
    (hxLow _) (hxLow _) (hyLow _) (hyLow _) hZXlow hZYlow (hs' _) (hs' _)
  dsimp [X,Y] at H'
  rw [←renScalarRealEquiv_image_mixed,renScalarRealBallNum] at H'
  exact H'

end
end Falconer
