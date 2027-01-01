import Falconer.RenGraphAffineSliceGrid
import Falconer.RenExhaustionProjection
import Falconer.RenGraphSharpPairReal

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}

theorem renFinite_image_representatives {X Z : Type*} [DecidableEq X] [DecidableEq Z]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (S : Finset X) (π : X→Z) :
    ∃ V⊆S,Set.InjOn π V ∧ V.image π=S.image π ∧ V.card=(S.image π).card := by
  obtain ⟨V,hV,hc,hcover⟩ := (renProjectionImage_le_iff S π (S.image π).card).mp le_rfl
  have hIm : V.image π=S.image π := by
    apply Finset.Subset.antisymm (Finset.image_subset_image hV)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,he⟩ := hcover x hx
    exact Finset.mem_image.mpr ⟨y,hy,he.symm⟩
  have hcard : V.card=(S.image π).card :=
    le_antisymm hc (by rw [←hIm]; exact Finset.card_image_le)
  exact ⟨V,hV,Finset.card_image_iff.mp ((congrArg Finset.card hIm).trans hcard.symm),hIm,hcard⟩

namespace RenGraphNetTube

/-- Exact separated two-slice tag deduplication: selecting one original
tube for each pair of occupied affine endpoint cells loses only the
sharp inverse separation power d−1. -/
theorem product_two_slice_dedup
    (U : RenGraphNetTube d) (δ ℓ : ℝ) (hδ : 0<δ) (hℓ : 0<ℓ) (hℓ1 : ℓ≤1)
    (hsmall : 4*δ≤ℓ) (o : Fin d→ℝ) (y₁ y₂ : ℤ)
    (hsep : ℓ≤|o U.chart+δ*(y₁:ℝ)-(o U.chart+δ*(y₂:ℝ))|)
    (S : Finset (RenGraphNetTube d))
    (hS : ∀ t∈S,t.canonical ∧ t.chart=U.chart ∧∀ i,|t.sl δ i|≤1) :
    let π := fun t=>(U.productSliceAddr δ (o U.chart+δ*(y₁:ℝ)) t,U.productSliceAddr δ (o U.chart+δ*(y₂:ℝ)) t)
    ∃ V⊆S,Set.InjOn π V ∧
      (S.card:ℝ)≤(d:ℝ)*(35*7)^(d-1)*ℓ^(-((d-1:ℕ):ℝ))*V.card := by
  dsimp only
  let π := fun t=>(U.productSliceAddr δ (o U.chart+δ*(y₁:ℝ)) t,U.productSliceAddr δ (o U.chart+δ*(y₂:ℝ)) t)
  let K : ℝ := (d:ℝ)*(35*7)^(d-1)*ℓ^(-((d-1:ℕ):ℝ))
  have hFib (z : (Fin d→ℤ)×(Fin d→ℤ)) (hz : z∈S.image π) :
      ((S.filter fun t=>π t=z).card:ℝ)≤K := by
    let F := S.filter fun t=>π t=z
    let x₁ := gridPoint (U.productOrigin o) δ (U.productPoint y₁ z.1)
    let x₂ := gridPoint (U.productOrigin o) δ (U.productPoint y₂ z.2)
    have hfar : ℓ≤‖x₁-x₂‖ := hsep.trans (by
      have hh := norm_le_pi_norm (x₁-x₂) U.chart
      simpa [x₁,x₂,productOrigin,productPoint,gridPoint,Real.norm_eq_abs] using hh)
    have hS' (t : RenGraphNetTube d) (ht : t∈F) : t.canonical ∧t.chart=U.chart ∧∀ i,|t.sl δ i|≤1 :=
      hS t (Finset.mem_filter.mp ht).1
    have hh (t : RenGraphNetTube d) (ht : t∈F) :
        t.hit δ δ x₁ ∧ t.hit δ δ x₂ := by
      have he := (Finset.mem_filter.mp ht).2
      have h1 : U.productSliceAddr δ (o U.chart+δ*(y₁:ℝ)) t=z.1 := congrArg Prod.fst he
      have h2 : U.productSliceAddr δ (o U.chart+δ*(y₂:ℝ)) t=z.2 := congrArg Prod.snd he
      exact ⟨by
        simpa [sliceGridPoint,h1,x₁] using sliceGridPoint_hit U t (hS' t ht).2.1 δ hδ o y₁,
        by simpa [sliceGridPoint,h2,x₂] using sliceGridPoint_hit U t (hS' t ht).2.1 δ hδ o y₂⟩
    have h := hit_pair_card_sharp_real F (C:=1) hδ (by norm_num) hℓ hℓ1
      (by simpa using hsmall) hfar (fun t ht=>(hS' t ht).1)
      (fun t ht i=>((hS' t ht).2.2 i).trans (by norm_num))
      (fun t ht=>by simpa using (hh t ht).1) (fun t ht=>by simpa using (hh t ht).2)
    norm_num [F,K] at h ⊢
    exact h
  obtain ⟨V,hV,hInj,_,hVcard⟩ := renFinite_image_representatives S π
  refine ⟨V,hV,hInj,?_⟩
  change (S.card:ℝ)≤K*V.card
  calc
    _ = ∑ z∈S.image π,((S.filter fun t=>π t=z).card:ℝ) := by exact_mod_cast Finset.card_eq_sum_card_image π S
    _ ≤ ∑ _z∈S.image π,K := Finset.sum_le_sum hFib
    _ = _ := by simp [hVcard,mul_comm]

end RenGraphNetTube
end
end Falconer
