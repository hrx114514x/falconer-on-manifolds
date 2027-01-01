import Falconer.RenGraphProductHit
import Falconer.RenGraphAnisotropicZoom

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}

/-- Actual product geometry assembled from original special-parent
fine point witnesses. Each transverse occupied cell has its own
witness in the corresponding original rich cell; exact anisotropic
tube tags remain injective and all transformed hits are preserved. -/
theorem renGraph_product_actual_geometry
    (n : ℕ) (U : RenGraphNetTube d) (C : ℝ) (hC : 0≤C) (o : Fin d→ℝ)
    (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d)) (F : (Fin d→ℤ)→Finset (RenGraphNetTube d))
    (Y : Finset ℤ) (X : ℤ→Finset (Fin d→ℤ)) (Q : ℤ→Fin d→ℤ)
    (rep : ℤ→(Fin d→ℤ)→Fin d→ℤ) (L : ℝ) (hL : 0<L)
    (hY : ∀ y∈Y,Q y U.chart=y)
    (hX : ∀ y∈Y,∀ z∈X y,z U.chart=0)
    (hrep : ∀ y∈Y,∀ z∈X y,rep y z∈P ∧
      RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n) (rep y z)=Q y ∧
      (∀ i≠U.chart,|RenGraphNetTube.gridPoint 0 (renDepthRadius n) z i-
        U.anisotropicPoint (renDepthRadius n) (RenGraphNetTube.gridPoint o (renDepthRadius (2*n)) (rep y z)) i|≤renDepthRadius n) ∧
      L≤(((F (rep y z)).filter fun t=>t.coarseTag (renDepthRadius (2*n)) (renDepthRadius n)=U).card:ℝ))
    (hF : ∀ p∈P,F p⊆T ∧∀ t∈F p,t.hit (renDepthRadius (2*n)) (C*renDepthRadius (2*n))
      (RenGraphNetTube.gridPoint o (renDepthRadius (2*n)) p))
    (hcanon : ∀ t∈T,t.canonical) (hU : U.canonical) :
    let δ := renDepthRadius (2*n)
    let Δ := renDepthRadius n
    let T₀ := T.filter fun t=>t.coarseTag δ Δ=U
    let τ := RenGraphNetTube.anisotropicTag (2*n) n U
    let T' := T₀.image τ
    let Z := Y.biUnion fun y=>(X y).image (U.productPoint y)
    ∃ G : (Fin d→ℤ)→Finset (RenGraphNetTube d),
      T'.card=T₀.card ∧
      (∀ t∈T',t.canonical ∧∀ i,|t.sl Δ i|≤1) ∧
      (∀ p∈Z,G p⊆T' ∧ L≤((G p).card:ℝ) ∧
        ∀ t∈G p,t.hit Δ ((C+2)*Δ) (RenGraphNetTube.gridPoint (U.productOrigin o) Δ p)) ∧
      (∀ y∈Y,∀ z∈X y,L≤((G (U.productPoint y z)).card:ℝ)) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let T₀ := T.filter fun t=>t.coarseTag δ Δ=U
  let τ := RenGraphNetTube.anisotropicTag (2*n) n U
  let T' := T₀.image τ
  let Z := Y.biUnion fun y=>(X y).image (U.productPoint y)
  have hτ : Function.Injective τ := RenGraphNetTube.anisotropicTag_injective _ _ _
  have hcard : T'.card=T₀.card := Finset.card_image_of_injective _ hτ
  have ht' (t : RenGraphNetTube d) (ht : t∈T') : t.canonical ∧∀ i,|t.sl Δ i|≤1 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hvT,hvU⟩ := Finset.mem_filter.mp hv
    have hc : v.chart=U.chart := by simpa [RenGraphNetTube.coarseTag] using congrArg RenGraphNetTube.chart hvU
    refine ⟨RenGraphNetTube.anisotropicTag_canonical _ _ U v hU (hcanon v hvT) hc,?_⟩
    have hh := (RenGraphNetTube.anisotropicTag_parent_bounds (2*n) n (by omega) U v hvU).1
    rwa [show 2*n-n=n by omega] at hh
  have hex (p : Fin d→ℤ) : p∈Z →∃ y∈Y,∃ z∈X y,U.productPoint y z=p := by
    intro hp
    obtain ⟨y,hy,hz⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨z,hz',he⟩ := Finset.mem_image.mp hz
    exact ⟨y,hy,z,hz',he⟩
  have hloc (p : Fin d→ℤ) : ∃ Gp : Finset (RenGraphNetTube d),p∈Z →
      Gp⊆T' ∧ L≤((Gp.card:ℝ)) ∧∀ t∈Gp,t.hit Δ ((C+2)*Δ) (RenGraphNetTube.gridPoint (U.productOrigin o) Δ p) := by
    by_cases hp : p∈Z
    · obtain ⟨y,hy,z,hz,rfl⟩ := hex p hp
      let p₀ := rep y z
      let E₀ := (F p₀).filter fun t=>t.coarseTag δ Δ=U
      let Gp := E₀.image τ
      obtain ⟨hpP,hpQ,htrans,hdeg⟩ := hrep y hy z hz
      refine ⟨Gp,fun _=>⟨?_,?_,?_⟩⟩
      · intro t ht
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(hF p₀ hpP).1 (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩)
      · rw [Finset.card_image_of_injective _ hτ]
        exact hdeg
      · intro t ht
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
        have hh := RenGraphNetTube.productPoint_hit n U v (Finset.mem_filter.mp hv).2 C hC o (Q y) p₀ z hpQ
          ((hF p₀ hpP).2 v (Finset.mem_filter.mp hv).1) htrans
        rwa [hY y hy] at hh
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose G hG using hloc
  refine ⟨G,hcard,ht',fun p hp=>hG p hp,?_⟩
  intro y hy z hz
  exact (hG _ (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image_of_mem _ hz⟩)).2.1

end
end Falconer
