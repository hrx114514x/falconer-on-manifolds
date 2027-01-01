import Falconer.RenGraphMixedCoverSliceCount
import Falconer.RenSliceMobiusFiniteLaw

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped Pointwise
variable {d : ℕ}
namespace RenGraphNetTube

/-- A good normalized ratio band around an actual original scalar
reference contains an explicit real interval of physical slices.
This exactly connects the generated scalar interval to the actual
retained tube family's affine slice count. -/
theorem productSliceInterval_from_ratio_band
    (U : RenGraphNetTube d) (δ a b z₀ B s ℓ r R V : ℝ)
    (hδ : 0<δ) (hB : 0<B) (hs : 0<s) (hℓ : 0<ℓ)
    (ha : |a|≤B) (hb : |b|≤B) (hz₀ : |z₀|≤B)
    (hsep : ℓ≤|b-a|) (hza : s≤|z₀-a|) (hzb : s≤|b-z₀|)
    (hR : 0≤R) (hR1 : R≤1) (hRs : R≤s/2)
    (hRratio : 4*B*R/s^2≤r)
    (T : Finset (RenGraphNetTube d)) (X Y : Finset (Fin d→ℤ))
    (hX : ∀ t∈T,U.productSliceAddr δ a t∈X)
    (hY : ∀ t∈T,U.productSliceAddr δ b t∈Y)
    (H : ℕ) (hH : 2*((2*B+1)/ℓ)+1≤H)
    (hBand : ∀ w:ℝ,|w-1|≤r →
      (renBSGBallNum δ (renEndpointCorners δ X+(w*renSliceMobiusRatio a b z₀) • renEndpointCorners δ Y):ℝ)≤V) :
    |z₀-R|≤B+1 ∧ |z₀+R|≤B+1 ∧
    ∀ z∈Set.Icc (z₀-R) (z₀+R),
      ((T.image (U.productSliceAddr δ z)).card:ℝ)≤(3:ℝ)^d*(renSliceDilationCost d H)^2*V := by
  have hba : b-a≠0 := abs_pos.mp (hℓ.trans_le hsep)
  have hz₀a : z₀-a≠0 := abs_pos.mp (hs.trans_le hza)
  have hz₀b : b-z₀≠0 := abs_pos.mp (hs.trans_le hzb)
  have hf₀ : renSliceMobiusRatio a b z₀≠0 := div_ne_zero hz₀a hz₀b
  refine ⟨(abs_sub _ _).trans (by rw [abs_of_nonneg hR]; linarith),
    (abs_add_le _ _).trans (by rw [abs_of_nonneg hR]; linarith),?_⟩
  intro z hz
  have hdist : |z-z₀|≤R := abs_le.mpr (by constructor <;> linarith [hz.1,hz.2])
  have hzb' : s/2≤|b-z| := by
    have hh := abs_add_le (b-z) (z-z₀)
    rw [show b-z+(z-z₀)=b-z₀ by ring] at hh
    linarith
  have hzb0 : b-z≠0 := abs_pos.mp ((by positivity : 0<s/2).trans_le hzb')
  let w := renSliceMobiusRatio a b z/renSliceMobiusRatio a b z₀
  have hw : |w-1|≤r := by
    have hwform : w-1=(b-a)*(z-z₀)/((b-z)*(z₀-a)) := by
      unfold w renSliceMobiusRatio
      field_simp [hz₀a,hz₀b,hzb0]
      ring
    rw [hwform,abs_div,abs_mul,abs_mul]
    have hba' : |b-a|≤2*B := (abs_sub _ _).trans (by linarith)
    have hnum : |b-a| * |z-z₀|≤2*B*R := mul_le_mul hba' hdist (abs_nonneg _) (by positivity)
    have hden : (s/2)*s≤|b-z| * |z₀-a| := mul_le_mul hzb' hza hs.le (abs_nonneg _)
    calc
      _ ≤ (2*B*R)/(|b-z| * |z₀-a|) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2*B*R)/((s/2)*s) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4*B*R/s^2 := by field_simp <;> ring
      _ ≤ _ := hRratio
  let l := (b-z)/(b-a)
  have hl : l≠0 := div_ne_zero hzb0 hba
  have hl' : (1-l)/l=renSliceMobiusRatio a b z := by unfold l renSliceMobiusRatio; field_simp [hba,hzb0] <;> ring
  have hparam : l*a+(1-l)*b=z := by unfold l; field_simp [hba] <;> ring
  have hzB : |z|≤B+1 := by
    have hh := abs_add_le (z-z₀) z₀
    rw [sub_add_cancel] at hh
    linarith
  have hla : |l|≤(2*B+1)/ℓ := by
    unfold l
    rw [abs_div]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hℓ hsep)
  have hla' : |1-l|≤(2*B+1)/ℓ := by
    rw [show 1-l=(z-a)/(b-a) by unfold l; field_simp [hba] <;> ring,abs_div]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hℓ hsep)
  have hH' : |l|+|1-l|+1≤H := by linarith
  have hCount := productSliceCount_from_reference_mixed U δ a b l hδ hl H
    (by linarith [abs_nonneg (1-l)]) hH' T X Y hX hY
  rw [hparam,hl'] at hCount
  have hMix := hBand w hw
  rw [show w*renSliceMobiusRatio a b z₀=renSliceMobiusRatio a b z by unfold w; field_simp [hf₀]] at hMix
  exact hCount.trans (mul_le_mul_of_nonneg_left hMix (by positivity))

end RenGraphNetTube
end
end Falconer
