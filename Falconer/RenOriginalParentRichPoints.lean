import Falconer.RenLocalParentIncidenceRefine

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq U]

/-- The true original parent fiber edge cardinal is precisely the
sum of original per-point parent degrees. -/
theorem renParentFibre_edges_card
    (P : Finset X) (T : Finset Y) (F : X→Finset Y)
    (π : Y→U) (u : U) (hF : ∀ p∈P,F p⊆T) :
    (renParentFibre (renParentEdges P T F) (fun z=>π z.2) u).card=
      ∑ p∈P,((F p).filter fun t=>π t=u).card := by
  let G := fun p=>(F p).filter fun t=>π t=u
  have he : renParentFibre (renParentEdges P T F) (fun z=>π z.2) u=
      renParentEdges P T G := by
    ext z
    simp only [renParentFibre,renParentEdges,G,Finset.mem_filter]
    tauto
  rw [he]
  exact renParentEdges_card P T G (fun p hp=>(Finset.filter_subset _ _).trans (hF p hp))

/-- Given original average degree at least l and per-point degree at
most L, a fixed fraction of original labels has degree at least l/2.
No replacement by unrelated edges or points. -/
theorem ren_original_degree_rich_subset
    (P : Finset X) (G : X→Finset Y) (l L : ℝ) (hl : 0<l) (hL : 0<L)
    (havg : l*P.card≤∑ p∈P,((G p).card:ℝ))
    (hmax : ∀ p∈P,((G p).card:ℝ)≤L) :
    ∃ P' : Finset X,P'⊆P ∧ l*P.card≤2*L*P'.card ∧
      ∀ p∈P',l/2≤((G p).card:ℝ) := by
  let P' := P.filter fun p=>l/2≤((G p).card:ℝ)
  let B := P.filter fun p=>¬l/2≤((G p).card:ℝ)
  have hsum : ∑ p∈P,((G p).card:ℝ)≤L*P'.card+(l/2)*P.card := by
    calc
      _ = (∑ p∈P',((G p).card:ℝ))+(∑ p∈B,((G p).card:ℝ)) := by
        symm
        exact Finset.sum_filter_add_sum_filter_not P (fun p=>l/2≤((G p).card:ℝ)) _
      _ ≤ (∑ _p∈P',L)+(∑ _p∈B,l/2) := add_le_add
        (Finset.sum_le_sum fun p hp=>hmax p (Finset.mem_filter.mp hp).1)
        (Finset.sum_le_sum fun p hp=>lt_of_not_ge (Finset.mem_filter.mp hp).2 |>.le)
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        rw [mul_comm (P'.card:ℝ) L,mul_comm (B.card:ℝ)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le P _) (by positivity)) _
  refine ⟨P',Finset.filter_subset _ _,?_,fun p hp=>(Finset.mem_filter.mp hp).2⟩
  linarith [havg.trans hsum]

/-- Apply the actual original edge mass lower and actual original
pointwise upper to select the rich fine points in each chosen coarse
tube. The fraction is explicit in the original mass charge. -/
theorem ren_original_parent_rich_points
    (P : Finset X) (T : Finset Y) (F : X→Finset Y)
    (π : Y→U) (u : U) (hF : ∀ p∈P,F p⊆T)
    (D Dc H L : ℝ) (hD : 0<D) (hDc : 0<Dc) (hH : 0<H) (hL : 0<L)
    (hmass : D*P.card≤H*Dc*(renParentFibre (renParentEdges P T F) (fun z=>π z.2) u).card)
    (hupper : ∀ p∈P,(((F p).filter fun t=>π t=u).card:ℝ)≤L) :
    ∃ P' : Finset X,P'⊆P ∧ D*P.card≤2*H*Dc*L*P'.card ∧
      ∀ p∈P',D/(2*H*Dc)≤(((F p).filter fun t=>π t=u).card:ℝ) := by
  let G := fun p=>(F p).filter fun t=>π t=u
  let l := D/(H*Dc)
  have hl : 0<l := by dsimp [l]; positivity
  rw [renParentFibre_edges_card P T F π u hF,Nat.cast_sum] at hmass
  have havg : l*P.card≤∑ p∈P,((G p).card:ℝ) := by
    dsimp [l]
    rw [show D/(H*Dc)*(P.card:ℝ)=D*P.card/(H*Dc) by ring]
    exact (div_le_iff₀ (by positivity : 0<H*Dc)).mpr (hmass.trans_eq (by ring))
  obtain ⟨P',hsub,hsize,hdegree⟩ := ren_original_degree_rich_subset P G l L hl hL havg hupper
  refine ⟨P',hsub,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hsize (show 0≤H*Dc by positivity)
    dsimp only [l] at hh
    rw [show H*Dc*(D/(H*Dc)*(P.card:ℝ))=D*P.card by field_simp] at hh
    exact hh.trans_eq (by ring)
  · intro p hp
    exact (show D/(2*H*Dc)=l/2 by dsimp [l]; ring).le.trans (hdegree p hp)

end
end Falconer
