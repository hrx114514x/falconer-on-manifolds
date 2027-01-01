import Falconer.RenGraphProductSliceImage
import Falconer.RenActualBushPhysical

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}
namespace RenGraphNetTube

/-- At exact longitudinal mesh level y, choose the actual half-open
transverse cell of each original affine graph tube. -/
def sliceGridPoint (U : RenGraphNetTube d) (δ : ℝ) (o : Fin d→ℝ)
    (y : ℤ) (t : RenGraphNetTube d) : Fin d→ℤ :=
  U.productPoint y (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)) t)

theorem sliceGridPoint_hit (U t : RenGraphNetTube d) (hchart : t.chart=U.chart)
    (δ : ℝ) (hδ : 0<δ) (o : Fin d→ℝ) (y : ℤ) :
    t.hit δ δ (gridPoint (U.productOrigin o) δ (U.sliceGridPoint δ o y t)) := by
  let a := o U.chart+δ*(y:ℝ)
  let z := U.productSliceAddr δ a t
  let x := gridPoint (U.productOrigin o) δ (U.sliceGridPoint δ o y t)
  have hxchart : x t.chart=a := by simp [x,hchart,a,sliceGridPoint,productPoint,productOrigin,gridPoint]
  intro i
  by_cases hi : i=U.chart
  · subst i
    rw [←hchart]
    simp [sl,it,hδ.le]
  · have hxi : x i=δ*(z i:ℝ) := by simp [x,z,a,sliceGridPoint,productPoint,productOrigin,gridPoint,hi]
    have hz : U.productSliceValue δ a t∈renBSGCell δ z :=
      (renBSGAddr_cell hδ _ _).mp rfl
    have hv : U.productSliceValue δ a t i=t.sl δ i*a+t.it δ i := by simp [productSliceValue,hi]
    change |x i-(t.sl δ i*x t.chart+t.it δ i)|≤δ
    rw [hxi,hxchart,←hv,abs_le]
    constructor <;> nlinarith [(hz i).1,(hz i).2]

/-- The actual chosen point has bounded physical coordinates whenever
the original slopes, intercepts and scalar mesh levels are bounded. -/
theorem sliceGridPoint_coord_bound (U t : RenGraphNetTube d) (hchart : t.chart=U.chart)
    (δ : ℝ) (hδ : 0<δ) (o : Fin d→ℝ) (y : ℤ)
    (By Bt : ℝ) (hBy : 0≤By) (hBt : 0≤Bt)
    (hy : |o U.chart+δ*(y:ℝ)|≤By)
    (hs : ∀ i,|t.sl δ i|≤1) (ht : ∀ i,|t.it δ i|≤Bt) :
    ∀ i,|gridPoint (U.productOrigin o) δ (U.sliceGridPoint δ o y t) i|≤By+Bt+δ := by
  let p := U.sliceGridPoint δ o y t
  let x := gridPoint (U.productOrigin o) δ p
  have hx : x t.chart=o U.chart+δ*(y:ℝ) := by simp [x,p,hchart,sliceGridPoint,productPoint,productOrigin,gridPoint]
  intro i
  have hh := sliceGridPoint_hit U t hchart δ hδ o y i
  change |x i-(t.sl δ i*x t.chart+t.it δ i)|≤δ at hh
  have h1 := abs_add_le (x i-(t.sl δ i*x t.chart+t.it δ i)) (t.sl δ i*x t.chart+t.it δ i)
  rw [sub_add_cancel] at h1
  have h2 := abs_add_le (t.sl δ i*x t.chart) (t.it δ i)
  rw [abs_mul,hx] at h2
  have h3 := mul_le_mul (hs i) hy (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  rw [hx] at h1 hh
  change |x i|≤By+Bt+δ
  linarith [ht i]

/-- The exact finite graph incidence corresponding to affine slice
bounds on a scalar mesh. Every original tube has one distinct
occupied grid point per scalar level; all point counts are from
the actual original affine images at those levels. -/
theorem sliceGrid_graph
    (U : RenGraphNetTube d) (δ : ℝ) (hδ : 0<δ) (o : Fin d→ℝ)
    (Y : Finset ℤ) (S : Finset (RenGraphNetTube d)) (hY : Y.Nonempty) (hS : S.Nonempty)
    (hchart : ∀ t∈S,t.chart=U.chart)
    (L By Bt : ℝ) (hBy : 0≤By) (hBt : 0≤Bt)
    (hy : ∀ y∈Y,|o U.chart+δ*(y:ℝ)|≤By)
    (hs : ∀ t∈S,∀ i,|t.sl δ i|≤1) (ht : ∀ t∈S,∀ i,|t.it δ i|≤Bt)
    (himg : ∀ y∈Y,((S.image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card:ℝ)≤L) :
    ∃ P : Finset (Fin d→ℤ),∃ G : Finset ((Fin d→ℤ)×RenGraphNetTube d),
      P.Nonempty ∧ (P.card:ℝ)≤Y.card*L ∧
      (∀ p∈P,∀ i,|gridPoint (U.productOrigin o) δ p i|≤By+Bt+δ) ∧
      (∀ p∈P,∀ t∈S,(p,t)∈G → t.hit δ δ (gridPoint (U.productOrigin o) δ p)) ∧
      (∀ t∈S,(tubeAssigned P G t).card=Y.card) := by
  let p := U.sliceGridPoint δ o
  let P := Y.biUnion fun y=>S.image (p y)
  let G := (Y.product S).image fun z=>(p z.1 z.2,z.2)
  have hP : P.Nonempty := by
    obtain ⟨y,hy⟩ := hY
    obtain ⟨t,ht⟩ := hS
    exact ⟨p y t,Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image_of_mem _ ht⟩⟩
  have hPc : (P.card:ℝ)≤Y.card*L := by
    calc
      _ ≤ (∑ y∈Y,((S.image (p y)).card:ℝ)) := by exact_mod_cast Finset.card_biUnion_le (s:=Y) (t:=fun y=>S.image (p y))
      _ ≤ ∑ _y∈Y,L := Finset.sum_le_sum fun y hy=>by
        let π := U.productSliceAddr δ (o U.chart+δ*(y:ℝ))
        have he : S.image (p y)=(S.image π).image (U.productPoint y) := by
          rw [Finset.image_image]
          rfl
        rw [he]
        exact (by exact_mod_cast Finset.card_image_le : (((S.image π).image (U.productPoint y)).card:ℝ)≤(S.image π).card).trans (himg y hy)
      _ = _ := by simp
  refine ⟨P,G,hP,hPc,?_,?_,?_⟩
  · intro w hw i
    obtain ⟨y,hy₀,hwu⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨t,ht₀,rfl⟩ := Finset.mem_image.mp hwu
    exact sliceGridPoint_coord_bound U t (hchart t ht₀) δ hδ o y By Bt hBy hBt (hy y hy₀) (hs t ht₀) (ht t ht₀) i
  · intro w hw t ht₀ hG
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hG
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    change p v.1 v.2=w at hfst
    change v.2=t at hsnd
    rw [←hfst,hsnd]
    exact sliceGridPoint_hit U t (hchart t ht₀) δ hδ o v.1
  · intro t ht₀
    have he : tubeAssigned P G t=Y.image (fun y=>p y t) := by
      ext w
      simp only [tubeAssigned,Finset.mem_filter,Finset.mem_image,G]
      constructor
      · rintro ⟨hw,v,hv,he⟩
        obtain ⟨hvY,hvS⟩ := Finset.mem_product.mp hv
        have hfst := congrArg Prod.fst he
        have hsnd := congrArg Prod.snd he
        change p v.1 v.2=w at hfst
        change v.2=t at hsnd
        exact ⟨v.1,hvY,by simpa [hsnd] using hfst⟩
      · rintro ⟨y,hy₀,rfl⟩
        exact ⟨Finset.mem_biUnion.mpr ⟨y,hy₀,Finset.mem_image_of_mem _ ht₀⟩,⟨y,t⟩,Finset.mem_product.mpr ⟨hy₀,ht₀⟩,rfl⟩
    rw [he,Finset.card_image_of_injective]
    intro y z he
    have h := congrFun he U.chart
    simpa [p,sliceGridPoint,productPoint] using h

end RenGraphNetTube
end
end Falconer
