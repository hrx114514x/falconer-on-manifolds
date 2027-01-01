import Falconer.RenGraphRefineScaleTag
import Falconer.RenActualBushPlateBridge

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}
namespace RenGraphNetTube

/-- The exact scaled graph incidence keeps original point addresses
and an injective image of tube labels. Assigned point cardinalities
of each original tube are unchanged. -/
theorem refineScaleTag_graph
    (D : ℕ) (hD : 0<D) (δ C B : ℝ) (hδ : 0<δ) (hB : 0≤B)
    (hScale : (d:ℝ)*B≤D)
    (P : Finset (Fin d→ℤ)) (S : Finset (RenGraphNetTube d))
    (G : Finset ((Fin d→ℤ)×RenGraphNetTube d)) (o : Fin d→ℝ)
    (hBound : ∀ p∈P,∀ i,|gridPoint o δ p i|≤B)
    (hCanon : ∀ t∈S,t.canonical) (hSlope : ∀ t∈S,∀ i,|t.sl δ i|≤2)
    (hHit : ∀ p∈P,∀ t∈S,(p,t)∈G→t.hit δ (C*δ) (gridPoint o δ p)) :
    let S' := S.image (refineScaleTag D)
    let G' := G.image (fun z=>(z.1,z.2.refineScaleTag D))
    let o' := fun i=>o i/(D:ℝ)
    S'.card=S.card ∧
    (∀ p∈P,‖renBushPhysicalCenter (renBushStdFrame d) o' (δ/D) p‖≤1) ∧
    (∀ t∈S',t.canonical) ∧ (∀ t∈S',∀ i,|t.sl (δ/D) i|≤2) ∧
    (∀ p∈P,∀ t∈S',(p,t)∈G'→t.hit (δ/D) (C*(δ/D)) (gridPoint o' (δ/D) p)) ∧
    (∀ t:RenGraphNetTube d,tubeAssigned P G' (t.refineScaleTag D)=tubeAssigned P G t) := by
  dsimp only
  let f := refineScaleTag (d:=d) D
  let S' := S.image f
  let G' := G.image (fun z=>(z.1,f z.2))
  let o' := fun i=>o i/(D:ℝ)
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hf : Function.Injective f := refineScaleTag_injective D hD
  have hC (p : Fin d→ℤ) (t : RenGraphNetTube d) : (p,f t)∈G' ↔ (p,t)∈G := by
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      have hz₁ := congrArg Prod.fst he
      have hz₂ := hf (congrArg Prod.snd he)
      change z.1=p at hz₁
      change z.2=t at hz₂
      simpa [←hz₁,←hz₂] using hz
    · intro h
      exact Finset.mem_image.mpr ⟨(p,t),h,rfl⟩
  refine ⟨Finset.card_image_of_injective _ hf,?_,?_,?_,?_,?_⟩
  · intro p hp
    have hcoord (i : Fin d) : |gridPoint o' (δ/D) p i|≤B/D := by
      rw [refineScale_gridPoint D hD]
      change |(D:ℝ)⁻¹*gridPoint o δ p i|≤B/D
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hD'.le)]
      exact (mul_le_mul_of_nonneg_left (hBound p hp i) (inv_nonneg.mpr hD'.le)).trans_eq (by ring)
    have hn := renGraphLift_coord_bound (renBushStdFrame d) (gridPoint o' (δ/D) p) (by positivity : 0≤B/(D:ℝ)) hcoord
    exact hn.trans (by rw [←mul_div_assoc]; exact (div_le_one hD').mpr hScale)
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact refineScaleTag_canonical D u (hCanon u hu)
  · intro t ht i
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    rw [refineScaleTag_sl D hD]
    exact hSlope u hu i
  · intro p hp t ht hG
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact refineScaleTag_hit D hD δ C o p u (hHit p hp u hu ((hC p u).mp hG))
  · intro t
    ext p
    simp only [tubeAssigned,Finset.mem_filter]
    exact and_congr_right fun _=>hC p t

theorem refineScale_dyadic_resolution (N J : ℕ) :
    renDepthRadius N/(2:ℕ)^J=renDepthRadius (N+J) := by
  unfold renDepthRadius
  rw [pow_add,div_eq_mul_inv]
  norm_num
  rw [one_div,inv_pow]

end RenGraphNetTube
end
end Falconer
