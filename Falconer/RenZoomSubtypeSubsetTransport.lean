import Mathlib

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Exact injection of original labels into their occupied-coordinate
zoom image subtype. This keeps good-projection subsetting tied to
the original rich fine point witnesses. -/
theorem ren_zoom_subtype_subset_transport
    (P S : Finset X) (hS : S⊆P) (f : X→Y) (hf : Function.Injective f) :
    let Z := P.image f
    ∃ R : Finset ↥Z, R.card=S.card ∧
      (∀ z∈R,∃ p∈S,f p=(z:Y)) ∧
      (∀ R'⊆R,∃ S'⊆S,S'.card=R'.card ∧
        ∀ (H : Y→Prop) [DecidablePred H],
          (S'.filter fun p=>H (f p)).card=(R'.filter fun z : ↥Z=>H (z:Y)).card) := by
  dsimp only
  let Z := P.image f
  let R := (Finset.univ : Finset ↥Z).filter (fun z : ↥Z=>(z:Y)∈S.image f)
  let g : ↥S→↥Z := fun p=>⟨f (p:X),Finset.mem_image_of_mem _ (hS p.property)⟩
  have hg : Function.Injective g := by
    intro p q he
    exact Subtype.ext (hf (congrArg Subtype.val he))
  have hR : R=S.attach.map ⟨g,hg⟩ := by
    ext z
    simp only [R,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_map]
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨⟨p,hp⟩,Finset.mem_attach _ _,Subtype.ext he⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨p,p.property,congrArg Subtype.val he⟩
  have hcard : R.card=S.card := by rw [hR,Finset.card_map,Finset.card_attach]
  refine ⟨R,hcard,?_,?_⟩
  · intro z hz
    exact Finset.mem_image.mp (Finset.mem_filter.mp hz).2
  · intro R' hR'
    let S' := S.filter fun p=>∃ z∈R',(z:Y)=f p
    let g' : ↥S'→↥Z := fun p=>g ⟨p, (Finset.mem_filter.mp p.property).1⟩
    have hg' : Function.Injective g' := by
      intro p q he
      exact Subtype.ext (hf (congrArg Subtype.val he))
    have he : R'=S'.attach.map ⟨g',hg'⟩ := by
      ext z
      simp only [Finset.mem_map]
      constructor
      · intro hz
        obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hR' hz)).2
        have hp' : p∈S' := Finset.mem_filter.mpr ⟨hp,z,hz,ep.symm⟩
        exact ⟨⟨p,hp'⟩,Finset.mem_attach _ _,Subtype.ext ep⟩
      · rintro ⟨p,hp,he'⟩
        obtain ⟨z',hz',hz'e⟩ := (Finset.mem_filter.mp p.property).2
        have he'' : z'=z := Subtype.ext (hz'e.trans (congrArg Subtype.val he'))
        rwa [←he'']
    refine ⟨S',Finset.filter_subset _ _,by rw [he,Finset.card_map,Finset.card_attach],?_⟩
    intro H instH
    rw [he,Finset.filter_map,Finset.card_map]
    change (S'.filter fun p=>H (f p)).card=(S'.attach.filter (fun p : ↥S'=>H (f p))).card
    rw [Finset.filter_attach (fun p : X=>H (f p)) S',Finset.card_map,Finset.card_attach]

end
end Falconer
