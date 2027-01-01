import Falconer.RenGraphProductHit
import Falconer.RenGraphSharpPairPacking
import Falconer.RenLocalParentIncidenceRefine

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}
namespace RenGraphNetTube

/-- A true vertical rounded graph tube meets only a fixed number
of transverse mesh cells in any single longitudinal grid slice. -/
theorem product_slice_occupancy (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (U t : RenGraphNetTube d) (hchart : t.chart=U.chart)
    (o : Fin d→ℝ) (y : ℤ) (X : Finset (Fin d→ℤ))
    (hX : ∀ z∈X,z U.chart=0)
    (hhit : ∀ z∈X,t.hit δ (C*δ) (gridPoint (U.productOrigin o) δ (U.productPoint y z))) :
    X.card≤(2*⌈2*C⌉₊+1)^(d-1) := by
  by_cases h : X.Nonempty
  · obtain ⟨p,hp⟩ := h
    apply index_box_card_fixed_chart U.chart X p ⌈2*C⌉₊
    · intro z hz
      exact (hX z hz).trans (hX p hp).symm
    · intro z hz i
      by_cases hi : i=U.chart
      · subst i
        simp [hX z hz,hX p hp]
      · let x := gridPoint (U.productOrigin o) δ (U.productPoint y z)
        let w := gridPoint (U.productOrigin o) δ (U.productPoint y p)
        have he : x t.chart=w t.chart := by simp [x,w,hchart,gridPoint,productPoint]
        have h1 := hhit z hz i
        have h2 := hhit p hp i
        change |x i-(t.sl δ i*x t.chart+t.it δ i)|≤C*δ at h1
        change |w i-(t.sl δ i*w t.chart+t.it δ i)|≤C*δ at h2
        rw [he] at h1
        have hh := abs_sub (x i-(t.sl δ i*w t.chart+t.it δ i)) (w i-(t.sl δ i*w t.chart+t.it δ i))
        rw [show x i-(t.sl δ i*w t.chart+t.it δ i)-(w i-(t.sl δ i*w t.chart+t.it δ i))=x i-w i by ring] at hh
        have he' : x i-w i=δ*((z i:ℝ)-(p i:ℝ)) := by simp [x,w,gridPoint,productOrigin,productPoint,hi]; ring
        rw [he',abs_mul,abs_of_pos hδ] at hh
        have hbound : δ*|(z i:ℝ)-(p i:ℝ)|≤δ*(2*C) := by linarith
        exact (le_of_mul_le_mul_left hbound hδ).trans (Nat.le_ceil _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact Nat.zero_le _

/-- Actual slice tube-family cardinal lower from original incidence
degrees at product points and the fixed vertical occupancy bound. -/
theorem product_slice_tube_count (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (U : RenGraphNetTube d) (o : Fin d→ℝ) (y : ℤ) (X : Finset (Fin d→ℤ))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hX : ∀ z∈X,z U.chart=0)
    (hF : ∀ z∈X, (F (U.productPoint y z)).card=D ∧∀ t∈F (U.productPoint y z),
      t.chart=U.chart ∧t.hit δ (C*δ) (gridPoint (U.productOrigin o) δ (U.productPoint y z))) :
    let T := X.biUnion fun z=>F (U.productPoint y z)
    D*X.card≤(2*⌈2*C⌉₊+1)^(d-1)*T.card := by
  dsimp only
  let G := fun z=>F (U.productPoint y z)
  let T := X.biUnion G
  let E := renParentEdges X T G
  have hG (z : Fin d→ℤ) (hz : z∈X) : G z⊆T := fun t ht=>Finset.mem_biUnion.mpr ⟨z,hz,ht⟩
  have hE : E.card=D*X.card := by
    rw [renParentEdges_card X T G hG]
    calc
      _ = ∑ _z∈X,D := Finset.sum_congr rfl (fun z hz=>(hF z hz).1)
      _ = _ := by simp [Nat.mul_comm]
  let π := fun e : (Fin d→ℤ)×RenGraphNetTube d=>e.2
  have hIm : E.image π⊆T := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  have hFib (t : RenGraphNetTube d) (ht : t∈E.image π) :
      (renParentFibre E π t).card≤(2*⌈2*C⌉₊+1)^(d-1) := by
    let A := X.filter fun z=>t∈G z
    have he : renParentFibre E π t=A.image (fun z=>(z,t)) := by
      ext e
      simp only [renParentFibre,E,renParentEdges,π,A,Finset.mem_filter,Finset.mem_product,Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨heX,heT⟩,heF⟩,rfl⟩
        exact ⟨e.1,⟨heX,heF⟩,Prod.eta e⟩
      · rintro ⟨z,⟨hzX,hzF⟩,rfl⟩
        exact ⟨⟨⟨hzX,hG z hzX hzF⟩,hzF⟩,rfl⟩
    have hchart : t.chart=U.chart := by
      obtain ⟨e,he,ht'⟩ := Finset.mem_image.mp ht
      have hp := Finset.mem_filter.mp he
      have hz := (Finset.mem_product.mp hp.1).1
      change e.2=t at ht'
      rw [←ht']
      exact ((hF e.1 hz).2 e.2 hp.2).1
    rw [he,Finset.card_image_of_injective _ (fun z w h=>congrArg Prod.fst h)]
    exact product_slice_occupancy δ C hδ hC U t hchart o y A
      (fun z hz=>hX z (Finset.mem_filter.mp hz).1)
      (fun z hz=>(hF z (Finset.mem_filter.mp hz).1).2 t (Finset.mem_filter.mp hz).2 |>.2)
  rw [←hE,Finset.card_eq_sum_card_image π E]
  calc
    _ ≤ ∑ _t∈E.image π,(2*⌈2*C⌉₊+1)^(d-1) := Finset.sum_le_sum hFib
    _ = (2*⌈2*C⌉₊+1)^(d-1)*(E.image π).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hIm)

end RenGraphNetTube
end
end Falconer
