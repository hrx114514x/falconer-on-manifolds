import Falconer.RenGraphProductHit
import Falconer.RenGraphSharpPairPacking
import Falconer.RenBSGDiscretized

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}
namespace RenGraphNetTube

/-- Actual affine projection of the true graph slope/intercept at
the given longitudinal level, with canonical chart slot deleted. -/
def productSliceValue (U : RenGraphNetTube d) (δ a : ℝ) (t : RenGraphNetTube d) : Fin d→ℝ :=
  fun i=>if i=U.chart then 0 else t.sl δ i*a+t.it δ i

def productSliceAddr (U : RenGraphNetTube d) (δ a : ℝ) (t : RenGraphNetTube d) : Fin d→ℤ :=
  renBSGAddr δ (U.productSliceValue δ a t)

/-- Every tube family meeting a fixed actual product point has a
uniformly bounded number of occupied transverse affine images at
the exact longitudinal level. -/
theorem product_slice_image_point
    (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (U : RenGraphNetTube d) (o : Fin d→ℝ) (y : ℤ) (z : Fin d→ℤ) (hz : z U.chart=0)
    (T : Finset (RenGraphNetTube d))
    (hT : ∀ t∈T,t.chart=U.chart ∧ t.hit δ (C*δ)
      (gridPoint (U.productOrigin o) δ (U.productPoint y z))) :
    (T.image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card≤(2*⌈C+1⌉₊+1)^(d-1) := by
  let a := o U.chart+δ*(y:ℝ)
  let A := T.image (U.productSliceAddr δ a)
  change A.card≤_
  apply index_box_card_fixed_chart U.chart A z ⌈C+1⌉₊
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    simp [productSliceAddr,productSliceValue,renBSGAddr,hz]
  · intro w hw i
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    by_cases hi : i=U.chart
    · subst i
      simp [productSliceAddr,productSliceValue,renBSGAddr,hz]
    · let p := gridPoint (U.productOrigin o) δ (U.productPoint y z)
      let f := U.productSliceValue δ a t
      let w := U.productSliceAddr δ a t
      have hp : p t.chart=a := by simp [p,a,(hT t ht).1,gridPoint,productPoint,productOrigin]
      have hpi : p i=δ*(z i:ℝ) := by simp [p,gridPoint,productPoint,productOrigin,hi]
      have hf : f i=t.sl δ i*a+t.it δ i := by simp [f,productSliceValue,hi]
      have hhit := (hT t ht).2 i
      change |p i-(t.sl δ i*p t.chart+t.it δ i)|≤C*δ at hhit
      rw [hp,hpi,←hf] at hhit
      have hcell : f∈renBSGCell δ w := (renBSGAddr_cell hδ f w).mp rfl
      have hround : |δ*(w i:ℝ)-f i|≤δ := by
        rw [abs_le]
        constructor <;> nlinarith [(hcell i).1,(hcell i).2]
      have hsum := abs_sub (δ*(w i:ℝ)-f i) (δ*(z i:ℝ)-f i)
      rw [show δ*(w i:ℝ)-f i-(δ*(z i:ℝ)-f i)=δ*((w i:ℝ)-(z i:ℝ)) by ring,
        abs_mul,abs_of_pos hδ] at hsum
      have hh : δ*|(w i:ℝ)-(z i:ℝ)|≤δ*(C+1) := by linarith
      exact (le_of_mul_le_mul_left hh hδ).trans (Nat.le_ceil _)

/-- Union of actual tubes through a longitudinal product slice has
affine-image cardinal at most a fixed times its original point count. -/
theorem product_slice_image
    (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (U : RenGraphNetTube d) (o : Fin d→ℝ) (y : ℤ) (X : Finset (Fin d→ℤ))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d))
    (hX : ∀ z∈X,z U.chart=0)
    (hF : ∀ z∈X,∀ t∈F (U.productPoint y z),
      t.chart=U.chart ∧t.hit δ (C*δ) (gridPoint (U.productOrigin o) δ (U.productPoint y z))) :
    ((X.biUnion fun z=>F (U.productPoint y z)).image
      (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card≤(2*⌈C+1⌉₊+1)^(d-1)*X.card := by
  let a := o U.chart+δ*(y:ℝ)
  let π := U.productSliceAddr δ a
  let G := fun z=>F (U.productPoint y z)
  have he : (X.biUnion G).image π=X.biUnion (fun z=>(G z).image π) := by
    ext w
    simp only [Finset.mem_image,Finset.mem_biUnion]
    aesop
  change ((X.biUnion G).image π).card≤_
  rw [he]
  calc
    _ ≤ ∑ z∈X,((G z).image π).card := Finset.card_biUnion_le
    _ ≤ ∑ _z∈X,(2*⌈C+1⌉₊+1)^(d-1) := Finset.sum_le_sum fun z hz=>
      product_slice_image_point δ C hδ hC U o y z (hX z hz) (G z) (hF z hz)
    _ = _ := by simp [Nat.mul_comm]

end RenGraphNetTube
end
end Falconer
