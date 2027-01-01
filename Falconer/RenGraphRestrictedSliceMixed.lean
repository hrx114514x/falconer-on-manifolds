import Falconer.RenGraphProductSliceImage
import Falconer.RenGraphSharpPairPacking

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}
namespace RenGraphNetTube

/-- The original affine physical slice coordinate interpolates
exactly between any two original scalar levels. -/
theorem productSliceValue_affine (U t : RenGraphNetTube d) (δ a b l : ℝ) (i : Fin d) :
    U.productSliceValue δ (l*a+(1-l)*b) t i=
      l*U.productSliceValue δ a t i+(1-l)*U.productSliceValue δ b t i := by
  by_cases hi : i=U.chart
  · simp [productSliceValue,hi]
  · simp [productSliceValue,hi]
    ring

def productSliceCorner (U : RenGraphNetTube d) (δ a : ℝ) (t : RenGraphNetTube d) : Fin d→ℝ :=
  fun i=>δ*(U.productSliceAddr δ a t i:ℝ)

theorem productSliceCorner_close (U t : RenGraphNetTube d) (δ a : ℝ) (hδ : 0<δ) (i : Fin d) :
    |U.productSliceCorner δ a t i-U.productSliceValue δ a t i|≤δ := by
  have h := ((renBSGAddr_cell hδ (U.productSliceValue δ a t) _).mp (rfl :
      renBSGAddr δ (U.productSliceValue δ a t)=U.productSliceAddr δ a t)) i
  change (U.productSliceAddr δ a t i:ℝ)*δ ≤ U.productSliceValue δ a t i ∧
    U.productSliceValue δ a t i < ((U.productSliceAddr δ a t i:ℝ)+1)*δ at h
  change |δ*(U.productSliceAddr δ a t i:ℝ)-U.productSliceValue δ a t i|≤δ
  rw [abs_le]
  constructor <;> nlinarith [h.1,h.2]

def productSliceMixedCorner (U : RenGraphNetTube d) (δ a b l : ℝ) (t : RenGraphNetTube d) : Fin d→ℝ :=
  fun i=>l*U.productSliceCorner δ a t i+(1-l)*U.productSliceCorner δ b t i

/-- Actual restricted sum of the two original occupied endpoint
centres is close to the original third affine slice, with explicit
coefficient-dependent error and no assumption of a full product. -/
theorem productSliceMixedCorner_close
    (U t : RenGraphNetTube d) (δ a b l : ℝ) (hδ : 0<δ) (i : Fin d) :
    |U.productSliceMixedCorner δ a b l t i-U.productSliceCorner δ (l*a+(1-l)*b) t i|≤
      (|l|+|1-l|+1)*δ := by
  let c := l*a+(1-l)*b
  let x := U.productSliceCorner δ a t i-U.productSliceValue δ a t i
  let y := U.productSliceCorner δ b t i-U.productSliceValue δ b t i
  let z := U.productSliceValue δ c t i-U.productSliceCorner δ c t i
  have hx : |x|≤δ := productSliceCorner_close U t δ a hδ i
  have hy : |y|≤δ := productSliceCorner_close U t δ b hδ i
  have hz : |z|≤δ := by dsimp [z]; rw [abs_sub_comm]; exact productSliceCorner_close U t δ c hδ i
  have he : U.productSliceMixedCorner δ a b l t i-U.productSliceCorner δ c t i=
      l*x+(1-l)*y+z := by
    dsimp only [productSliceMixedCorner,x,y,z,c]
    rw [productSliceValue_affine]
    ring
  change |U.productSliceMixedCorner δ a b l t i-U.productSliceCorner δ c t i|≤_
  rw [he]
  have h₁ := abs_add_le (l*x) ((1-l)*y)
  have h₂ := abs_add_le (l*x+(1-l)*y) z
  rw [abs_mul,abs_mul] at h₁
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg l),mul_le_mul_of_nonneg_left hy (abs_nonneg (1-l))]

/-- The restricted mixed-sum occupied addresses are covered by fixed
integer neighbourhoods of the actual third-slice addresses, on the
same original tube family (which need not be Cartesian). -/
theorem productSliceRestrictedMixedCount
    (U : RenGraphNetTube d) (δ a b l : ℝ) (hδ : 0<δ)
    (T : Finset (RenGraphNetTube d)) :
    (T.image (fun t=>renBSGAddr δ (U.productSliceMixedCorner δ a b l t))).card≤
      (2*⌈|l|+|1-l|+2⌉₊+1)^(d-1)*(T.image (U.productSliceAddr δ (l*a+(1-l)*b))).card := by
  let c := l*a+(1-l)*b
  let π := U.productSliceAddr δ c
  let f := fun t=>renBSGAddr δ (U.productSliceMixedCorner δ a b l t)
  let A := T.image π
  let H := ⌈|l|+|1-l|+2⌉₊
  let F := fun z=>(T.filter fun t=>π t=z).image f
  have he : T.image f=A.biUnion F := by
    ext w
    simp only [Finset.mem_image,Finset.mem_biUnion,Finset.mem_filter,A,F]
    aesop
  have hF (z : Fin d→ℤ) (hz : z∈A) : (F z).card≤(2*H+1)^(d-1) := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    have hzero (u : RenGraphNetTube d) (r : ℝ) : U.productSliceAddr δ r u U.chart=0 := by simp [productSliceAddr,productSliceValue,renBSGAddr]
    apply index_box_card_fixed_chart U.chart (F (π t)) (π t) H
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      change renBSGAddr δ (U.productSliceMixedCorner δ a b l u) U.chart=_
      simp [renBSGAddr,productSliceMixedCorner,productSliceCorner,hzero,π]
    · intro w hw i
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      have huπ : π u=π t := (Finset.mem_filter.mp hu).2
      rw [←huπ]
      let m := U.productSliceMixedCorner δ a b l u
      let z := U.productSliceCorner δ c u
      have hround : |m i-δ*(f u i:ℝ)|≤δ := by
        have hcell : m∈renBSGCell δ (f u) := (renBSGAddr_cell hδ _ _).mp rfl
        rw [abs_le]
        constructor <;> nlinarith [(hcell i).1,(hcell i).2]
      have hnear : |m i-z i|≤(|l|+|1-l|+1)*δ :=
        productSliceMixedCorner_close U u δ a b l hδ i
      have hsum := abs_sub (m i-z i) (m i-δ*(f u i:ℝ))
      rw [show m i-z i-(m i-δ*(f u i:ℝ))=δ*((f u i:ℝ)-(π u i:ℝ)) by
        dsimp [z,productSliceCorner,π]; ring,abs_mul,abs_of_pos hδ] at hsum
      exact (le_of_mul_le_mul_left (by linarith : δ*|(f u i:ℝ)-(π u i:ℝ)|≤δ*(|l|+|1-l|+2)) hδ).trans (Nat.le_ceil _)
  change (T.image f).card≤(2*H+1)^(d-1)*A.card
  rw [he]
  calc
    _ ≤ ∑ z∈A,(F z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z∈A,(2*H+1)^(d-1) := Finset.sum_le_sum hF
    _ = _ := by simp [Nat.mul_comm]

end RenGraphNetTube
end
end Falconer
