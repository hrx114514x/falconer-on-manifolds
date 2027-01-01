import Falconer.RenScalarClassSize
import Falconer.RenScalarLiGrowthHook
import Falconer.RenScalarReal
import Falconer.RenSliceTransfer

namespace Falconer
noncomputable section
open Finset Set Metric
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

theorem renSeparated_ball_card_width (x : ι→ℝ) {h C : ℝ} (hh : 0<h) (hC : 0≤C)
    (hx : ∀i j,i≠j→h≤|x i-x j|) (c : ℝ) :
    (Finset.univ.filter (fun i=>|x i-c|≤C*h)).card≤(2*⌈C⌉+3).toNat := by
  let S := Finset.univ.filter (fun i=>|x i-c|≤C*h)
  let z := fun i=>⌊x i/h⌋
  have hz : Function.Injective z := renFloor_injective_of_separated x hh hx
  have hsub : S.image z ⊆ Finset.Icc (⌊c/h⌋-⌈C⌉-1) (⌊c/h⌋+⌈C⌉+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have H := TranslatedBinCollision.translatedOffset_mem (s:=x i) (t:=c) (a:=0)
      hh hC (by simpa using (mem_filter.mp hi).2)
    unfold TranslatedBinCollision.offsets TranslatedBinCollision.binIndex at H
    rw [Finset.mem_Icc] at H ⊢
    dsimp [z]
    norm_num at H
    omega
  have H := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hz,Int.card_Icc] at H
  have he : ((⌊c/h⌋+⌈C⌉+1)+1-(⌊c/h⌋-⌈C⌉-1)).toNat=(2*⌈C⌉+3).toNat := by omega
  rw [he] at H
  exact H

theorem renSeparated_cover_lower (x : ι→ℝ) (S : Finset ι)
    {h C : ℝ} (hh : 0<h) (hC : 0≤C)
    (hx : ∀i j,i≠j→h≤|x i-x j|) :
    (S.card:ℝ)≤((2*⌈C⌉+3).toNat:ℝ)*
      renBSGBallNum (C*h) (S.image x:Set ℝ) := by
  have H := renFiniteBallMass_cover_lower (fun _ : ι=>1) x (fun _=>zero_le_one) S
    (mul_nonneg hC hh.le) (C:=((2*⌈C⌉+3).toNat:ℝ)) (by positivity)
    (fun c=>by
      unfold renFiniteBallMass
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast renSeparated_ball_card_width x hh hC hx c)
  simpa [nsmul_eq_mul] using H

theorem renSeparated_cover_lower_scaled (x : ι→ℝ) (S : Finset ι)
    {h b y : ℝ} (hh : 0<h) (hb : 0<b) (hy : b≤|y|)
    (hx : ∀i j,i≠j→h≤|x i-x j|) :
    (S.card:ℝ)≤((2*⌈b⁻¹⌉+3).toNat:ℝ)*
      renBSGBallNum h (y • (S.image x:Set ℝ)) := by
  have hsep (i j : ι) (hij : i≠j) : b*h≤|y*x i-y*x j| := by
    rw [←mul_sub,abs_mul]
    exact mul_le_mul hy (hx i j hij) hh.le (abs_nonneg y)
  have H := renSeparated_cover_lower (fun i=>y*x i) S (h:=b*h) (C:=b⁻¹)
    (by positivity) (inv_nonneg.mpr hb.le) hsep
  rw [show b⁻¹*(b*h)=h by rw [←mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]] at H
  have he : (S.image (fun i=>y*x i):Set ℝ)=y • (S.image x:Set ℝ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
      exact ⟨x i,mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩:=Set.mem_smul_set.mp hz
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      exact mem_image.mpr ⟨i,hi,rfl⟩
  rw [he] at H
  exact H

theorem renScalarRealEquiv_image_mixed (X Y : Set ℝ) (a : ℝ) :
    renScalarRealEquiv '' (X+a • Y) =
      (renScalarRealEquiv '' X)+a • (renScalarRealEquiv '' Y) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    change renScalarRealEquiv (x+a*y)∈_
    rw [renScalarRealEquiv_add,renScalarRealEquiv_smul]
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨x+a*y,⟨x,hx,a*y,⟨y,hy,rfl⟩,rfl⟩,?_⟩
    rw [renScalarRealEquiv_add,renScalarRealEquiv_smul]

theorem renScalarRealEquiv_image_smul (Y : Set ℝ) (a : ℝ) :
    renScalarRealEquiv '' (a • Y)=a • (renScalarRealEquiv '' Y) := by
  ext z
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change renScalarRealEquiv (a*y)∈_
    rw [renScalarRealEquiv_smul]
    exact ⟨_,⟨y,hy,rfl⟩,rfl⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨a*y,⟨y,hy,rfl⟩,renScalarRealEquiv_smul a y⟩

theorem renRealFinite_bounded (X : Finset ℝ) :
    renSliceBounded (renScalarRealEquiv '' (X:Set ℝ)) := by
  refine ⟨∑x∈X,|x|,?_⟩
  rintro z ⟨x,hx,rfl⟩ i
  rw [renScalarRealEquiv_apply]
  exact Finset.single_le_sum (fun y _=>abs_nonneg y) hx

theorem renRealFinite_near {X Z : Finset ℝ} (hZX : Z⊆X) {h : ℝ} (hh : 0<h) :
    renSliceNear h 1 (renScalarRealEquiv '' (X:Set ℝ)) (renScalarRealEquiv '' (Z:Set ℝ)) := by
  rintro z ⟨x,hx,rfl⟩
  refine ⟨renScalarRealEquiv x,⟨x,hZX hx,rfl⟩,?_⟩
  intro i
  simp [hh.le]

end
end Falconer
