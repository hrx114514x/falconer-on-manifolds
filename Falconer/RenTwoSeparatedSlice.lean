import Falconer.RenExhaustionProjection

namespace Falconer
noncomputable section
open Classical Finset Set
variable {X Z : Type*} [DecidableEq X] [DecidableEq Z]
  [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]

/-- The actual first step of Ren Theorem 3.7: failure of intermediate
slicing gives two separated original scalar labels and a single large
original tube subset whose affine images at both labels are small.
All subsets are selected on the original finite labels. -/
theorem renProjection_two_separated_bad_slices
    (Y : Finset ℤ) (T : Finset X) (hY : Y.Nonempty) (hT : T.Nonempty)
    (a : ℤ→ℝ) (π : ℤ→X→Z) (α β sep : ℝ)
    (hα : 0<α) (hβ : 0≤β) (L : ℕ)
    (hBall : ∀ c:ℝ,((Y.filter fun y=>|a y-c|≤sep).card:ℝ)≤β*Y.card)
    (hFail : ∀ F⊆T,F.Nonempty →
      β*(Y.card:ℝ)<((Y.filter fun y=>y∈renProjectionBad F π α L).card:ℝ)) :
    ∃ y₁∈Y,∃ y₂∈Y,sep < |a y₂-a y₁| ∧
      ∃ V⊆T,α^2*(T.card:ℝ)≤V.card ∧
        (V.image (π y₁)).card≤L ∧ (V.image (π y₂)).card≤L := by
  let Bad := fun F=>Y.filter fun y=>y∈renProjectionBad F π α L
  have hBad (F : Finset X) (hF : F⊆T) (hFn : F.Nonempty) : (Bad F).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (show (0:ℝ)<(Bad F).card from (mul_nonneg hβ (Nat.cast_nonneg _)).trans_lt (hFail F hF hFn))
  obtain ⟨y₁,hy₁⟩ := hBad T Finset.Subset.rfl hT
  obtain ⟨hy₁Y,hy₁Bad⟩ := Finset.mem_filter.mp hy₁
  obtain ⟨V₁,hV₁,hV₁c,hV₁img⟩ := hy₁Bad
  have hV₁n : V₁.Nonempty := Finset.card_pos.mp (by exact_mod_cast
    (show (0:ℝ)<V₁.card from (mul_pos hα (by exact_mod_cast hT.card_pos)).trans_le hV₁c))
  have hSecond : ∃ y₂∈Bad V₁,sep < |a y₂-a y₁| := by
    by_contra! hn
    have hsub : Bad V₁⊆Y.filter (fun y=>|a y-a y₁|≤sep) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,hn y hy⟩
    have hle : ((Bad V₁).card:ℝ)≤(Y.filter fun y=>|a y-a y₁|≤sep).card := by exact_mod_cast Finset.card_le_card hsub
    exact (not_lt_of_ge (hle.trans (hBall _))) (hFail V₁ hV₁ hV₁n)
  obtain ⟨y₂,hy₂,hsep⟩ := hSecond
  obtain ⟨hy₂Y,hy₂Bad⟩ := Finset.mem_filter.mp hy₂
  obtain ⟨V₂,hV₂,hV₂c,hV₂img⟩ := hy₂Bad
  refine ⟨y₁,hy₁Y,y₂,hy₂Y,hsep,V₂,hV₂.trans hV₁,?_,?_,hV₂img⟩
  · exact ((show α^2*(T.card:ℝ)=α*(α*T.card) by ring).le.trans
      (mul_le_mul_of_nonneg_left hV₁c hα.le)).trans hV₂c
  · exact (Finset.card_le_card (Finset.image_subset_image hV₂)).trans hV₁img

end
end Falconer
