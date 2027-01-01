import Falconer.RenEndpointCornersTransfer
import Falconer.RenSliceFiniteProductOverlap

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped Pointwise
variable {d : ℕ} {ι : Type*} [DecidableEq ι]

/-- Actual finite Claim 2: common original occupied endpoint-cell
reference selected by finite overlap, and the verified geometric
Ruzsa transfer gives a uniform small mixed sumset at all retained
original scalar labels. No abstract overlap premise is left. -/
theorem renEndpoint_uniform_mixed_from_BSG
    (δ : ℝ) (hδ : 0<δ) (I : Finset ι) (hI : I.Nonempty)
    (P Q : Finset (Fin d→ℤ)) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (F G : ι→Finset (Fin d→ℤ)) (l : ι→ℝ)
    (ρ L U V : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (hL : 0<L) (hU : 0≤U) (hV : 0≤V)
    (hF : ∀ i∈I,F i⊆P) (hG : ∀ i∈I,G i⊆Q)
    (hDensity : ∀ i∈I,ρ*(P.card:ℝ)*Q.card≤(F i).card*(G i).card)
    (H : ℕ)
    (hl : ∀ i∈I,l i≠0 ∧ |(l i)⁻¹|≤H ∧ (1-l i)/l i≠0 ∧
      |(1-l i)/l i|≤H ∧ |((1-l i)/l i)⁻¹|≤H)
    (hAnchorX : (3:ℝ)^d*L≤(ρ^2/2)*(P.card:ℝ))
    (hAnchorY : (3:ℝ)^d*renSliceDilationCost d H*L≤(ρ^2/2)*(Q.card:ℝ))
    (hUcost : renSliceDilationCost d H*V*((d:ℝ)+1)^d≤U)
    (hRaw : ∀ i∈I,((((F i).product (G i)).image (fun p=>renBSGAddr δ
      (fun j=>l i*(δ*(p.1 j:ℝ))+(1-l i)*(δ*(p.2 j:ℝ))))).card:ℝ)≤V) :
    ∃ i₀∈I,∃ I'⊆I,i₀∈I' ∧ (ρ^2/2)*(I.card:ℝ)≤I'.card ∧
      ∀ i∈I',(renBSGBallNum δ (renEndpointCorners δ (F i₀)+((1-l i)/l i) • renEndpointCorners δ (G i₀)):ℝ)≤
        renSliceRuzsaCost d^8*renSliceDilationCost d H^3*renSliceDilationCost d 0^4*U^9/L^8 := by
  obtain ⟨i₀,hi₀,I',hI',hi₀',hI'card,hOverlap⟩ :=
    renOverlap_indexed_product_selected I P Q hI hP hQ F G ρ hρ hρ1 hF hG hDensity
  let X := fun i=>renEndpointCorners δ (F i)
  let Y := fun i=>renEndpointCorners δ (G i)
  let a := fun i=>(1-l i)/l i
  let D := renSliceDilationCost d H
  have hD : 1≤D := by unfold D renSliceDilationCost; exact_mod_cast (by positivity :
    0<(2*(H+1)+7)^d*(d+1)^d)
  have hD0 : 0≤D := by linarith
  have h3 : 0<(3:ℝ)^d := by positivity
  have h3D : 0<(3:ℝ)^d*D := by positivity
  have hAnchorY' : (3:ℝ)^d*L≤(ρ^2/2)*(Q.card:ℝ) := by
    exact (by nlinarith [mul_le_mul_of_nonneg_right hD (show 0≤(3:ℝ)^d*L by positivity)] :
      (3:ℝ)^d*L≤(3:ℝ)^d*D*L).trans hAnchorY
  have hlow (A : Finset (Fin d→ℤ)) (hA : (3:ℝ)^d*L≤A.card) : L≤renBSGBallNum δ (renEndpointCorners δ A) := by
    have hc : (A.card:ℝ)≤(renBSGBallNum δ (renEndpointCorners δ A):ℝ)*(3:ℝ)^d := by
      exact_mod_cast (renEndpointCorners_compare δ hδ A).2
    apply (mul_le_mul_left h3).mp
    simpa [mul_comm] using hA.trans hc
  have hXlow (i : ι) (hi : i∈I') : L≤renBSGBallNum δ (X i) := hlow (F i)
    (hAnchorX.trans ((hOverlap i hi).1.trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)))
  have hYlow (i : ι) (hi : i∈I') : L≤renBSGBallNum δ (a i • Y i) := by
    have hiI := hI' hi
    have hh := renEndpointCorners_scaled_lower δ (a i) hδ (hl i hiI).2.2.1 H (hl i hiI).2.2.2.2 (G i)
    apply (mul_le_mul_left h3D).mp
    exact (hAnchorY.trans ((hOverlap i hi).2.trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right))).trans hh
  have hMixed (i : ι) (hi : i∈I) : (renBSGBallNum δ (X i+a i • Y i):ℝ)≤U := by
    have h := renEndpointCorners_ratio_sum_upper δ (l i) hδ (hl i hi).1 H (hl i hi).2.1 (F i) (G i)
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRaw i hi) hD0) (by positivity)).trans hUcost)
  refine ⟨i₀,hi₀,I',hI',hi₀',hI'card,?_⟩
  intro i hi
  let Zx := renEndpointCorners δ (F i₀∩F i)
  let Zy := renEndpointCorners δ (G i₀∩G i)
  have hZx : L≤renBSGBallNum δ Zx := hlow _ (hAnchorX.trans (hOverlap i hi).1)
  have hZy : L≤renBSGBallNum δ Zy := hlow _ (hAnchorY'.trans (hOverlap i hi).2)
  exact renSlice_claim2 hδ hL hU H 0 (X i₀) (X i) (Y i₀) (Y i) Zx Zy
    (renEndpointCorners_bounded δ _) (renEndpointCorners_bounded δ _) (renEndpointCorners_bounded δ _) (renEndpointCorners_bounded δ _)
    (renEndpointCorners_near_zero δ Finset.inter_subset_left) (renEndpointCorners_near_zero δ Finset.inter_subset_right)
    (renEndpointCorners_near_zero δ Finset.inter_subset_left) (renEndpointCorners_near_zero δ Finset.inter_subset_right)
    (a i₀) (a i) (hl i₀ hi₀).2.2.1 (hl i (hI' hi)).2.2.1
    (hl i (hI' hi)).2.2.2.1 (hl i₀ hi₀).2.2.2.2 (hl i (hI' hi)).2.2.2.2
    (hXlow i₀ hi₀') (hXlow i hi) (hYlow i₀ hi₀') (hYlow i hi) hZx hZy (hMixed i₀ hi₀) (hMixed i (hI' hi))

end
end Falconer
