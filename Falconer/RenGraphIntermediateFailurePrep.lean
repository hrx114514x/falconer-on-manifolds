import Falconer.RenTwoSeparatedSlice
import Falconer.RenGraphTwoSliceDedup

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}

/-- All actual original graph data preceding Claim 1 of Ren 3.7:
two separated bad endpoints, one original injective endpoint-pair
family, and many original scalar labels avoiding both endpoint
neighbourhoods, each carrying a large bad tube subset. -/
theorem renGraph_intermediate_failure_prepare
    (U : RenGraphNetTube d) (δ sep α β : ℝ) (hδ : 0<δ)
    (hsep : 0<sep) (hsep1 : sep≤1) (hsmall : 4*δ≤sep)
    (hα : 0<α) (hβ : 0<β)
    (o : Fin d→ℝ) (Y : Finset ℤ) (T : Finset (RenGraphNetTube d)) (hY : Y.Nonempty) (hT : T.Nonempty)
    (hGeom : ∀ t∈T,t.canonical ∧ t.chart=U.chart ∧∀ i,|t.sl δ i|≤1)
    (L : ℕ)
    (hBall : ∀ c:ℝ,((Y.filter fun y:ℤ=>|o U.chart+δ*(y:ℝ)-c|≤sep).card:ℝ)≤(β/4)*Y.card)
    (hFail : ∀ F⊆T,F.Nonempty →
      β*(Y.card:ℝ)<((Y.filter fun y:ℤ=>y∈renProjectionBad F
        (fun (y:ℤ) t=>U.productSliceAddr δ (o U.chart+δ*(y:ℝ)) t) α L).card:ℝ)) :
    let a := fun y:ℤ=>o U.chart+δ*(y:ℝ)
    let π := fun y t=>U.productSliceAddr δ (a y) t
    let K := (d:ℝ)*(35*7)^(d-1)*sep^(-((d-1:ℕ):ℝ))
    ∃ y₁∈Y,∃ y₂∈Y,sep < |a y₂-a y₁| ∧
    ∃ S⊆T,α^2*(T.card:ℝ)≤K*S.card ∧ S.Nonempty ∧
      Set.InjOn (fun t=>(π y₁ t,π y₂ t)) S ∧
      (S.image (π y₁)).card≤L ∧ (S.image (π y₂)).card≤L ∧
      ∃ I⊆Y,(β/2)*(Y.card:ℝ)≤I.card ∧ I.Nonempty ∧
        (∀ y∈I,sep < |a y-a y₁| ∧ sep < |a y-a y₂|) ∧
        ∀ y∈I,∃ F⊆S,α*(S.card:ℝ)≤F.card ∧ (F.image (π y)).card≤L := by
  dsimp only
  let a := fun y:ℤ=>o U.chart+δ*(y:ℝ)
  let π := fun y t=>U.productSliceAddr δ (a y) t
  let K : ℝ := (d:ℝ)*(35*7)^(d-1)*sep^(-((d-1:ℕ):ℝ))
  have hY0 : 0<(Y.card:ℝ) := by exact_mod_cast hY.card_pos
  have hT0 : 0<(T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hBall' (c : ℝ) : ((Y.filter fun y=>|a y-c|≤sep).card:ℝ)≤β*Y.card :=
    (hBall c).trans (mul_le_mul_of_nonneg_right (by linarith) hY0.le)
  obtain ⟨y₁,hy₁,y₂,hy₂,hsep',V,hV,hVc,hV₁,hV₂⟩ :=
    renProjection_two_separated_bad_slices Y T hY hT a π α β sep hα hβ.le L hBall' hFail
  obtain ⟨S,hS,hInj,hSsize⟩ := RenGraphNetTube.product_two_slice_dedup U δ sep hδ hsep hsep1 hsmall o y₁ y₂
    (by rw [abs_sub_comm]; exact hsep'.le) V (fun t ht=>hGeom t (hV ht))
  have hSsub : S⊆T := hS.trans hV
  have hSc : α^2*(T.card:ℝ)≤K*S.card := hVc.trans hSsize
  have hSpos : 0<(S.card:ℝ) := by
    by_contra! hn
    have hzero : (S.card:ℝ)=0 := le_antisymm hn (Nat.cast_nonneg _)
    rw [hzero,mul_zero] at hSc
    exact (not_le_of_gt (mul_pos (sq_pos_of_pos hα) hT0)) hSc
  have hSn : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos)
  let Bad := Y.filter fun y=>y∈renProjectionBad S π α L
  let I := Bad.filter fun y=>sep < |a y-a y₁| ∧ sep < |a y-a y₂|
  let B₁ := Y.filter fun y=>|a y-a y₁|≤sep
  let B₂ := Y.filter fun y=>|a y-a y₂|≤sep
  have hBadsub : Bad⊆I∪B₁∪B₂ := by
    intro y hy
    have hyY := (Finset.mem_filter.mp hy).1
    by_cases h1 : sep < |a y-a y₁|
    · by_cases h2 : sep < |a y-a y₂|
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy,h1,h2⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyY,le_of_not_gt h2⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyY,le_of_not_gt h1⟩))))
  have hBd : (Bad.card:ℝ)≤I.card+B₁.card+B₂.card := by
    have h := (Finset.card_le_card hBadsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h
  have hIcard : (β/2)*(Y.card:ℝ)≤I.card := by
    have h := hFail S hSsub hSn
    have hB₁ : (B₁.card:ℝ)≤(β/4)*Y.card := hBall _
    have hB₂ : (B₂.card:ℝ)≤(β/4)*Y.card := hBall _
    linarith
  have hIn : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast (mul_pos (by positivity : 0<β/2) hY0).trans_le hIcard)
  refine ⟨y₁,hy₁,y₂,hy₂,hsep',S,hSsub,hSc,hSn,hInj,
    (Finset.card_le_card (Finset.image_subset_image hS)).trans hV₁,
    (Finset.card_le_card (Finset.image_subset_image hS)).trans hV₂,
    I,(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),hIcard,hIn,
    fun y hy=>(Finset.mem_filter.mp hy).2,?_⟩
  intro y hy
  exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hy).1)).2

end
end Falconer
