import Falconer.ActualFarAngularGraphFubini

open Set MeasureTheory Metric Filter
open scoped BigOperators ContDiff Interval
namespace Falconer
noncomputable section

/-- Reorder original four measures from left/right endpoint groups
to the two internal physical pairs, exactly measure preserving. -/
def farQuadSwap {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A×B)×(C×D) ≃ᵐ (A×C)×(B×D) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl A).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl D)).trans
          MeasurableEquiv.prodAssoc))).trans MeasurableEquiv.prodAssoc.symm)

theorem farQuadSwap_apply {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (p : (A×B)×(C×D)) :
    farQuadSwap p = ((p.1.1,p.2.1),(p.1.2,p.2.2)) := rfl

theorem farQuadSwap_measurePreserving
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving farQuadSwap ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h₁ := measurePreserving_prodAssoc α β (γ.prod δ)
  have h₂ := (measurePreserving_prodAssoc β γ δ).symm MeasurableEquiv.prodAssoc
  have h₃ : MeasurePreserving ((MeasurableEquiv.prodComm : B×C ≃ᵐ C×B).prodCongr
      (MeasurableEquiv.refl D)) ((β.prod γ).prod δ) ((γ.prod β).prod δ) :=
    (Measure.measurePreserving_swap (μ:=β) (ν:=γ)).prod (MeasurePreserving.id δ)
  have h₄ := measurePreserving_prodAssoc γ β δ
  have h₅ : MeasurePreserving ((MeasurableEquiv.refl A).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc)))
        (α.prod (β.prod (γ.prod δ))) (α.prod (γ.prod (β.prod δ))) :=
    (MeasurePreserving.id α).prod (h₂.trans (h₃.trans h₄))
  have h₆ := (measurePreserving_prodAssoc α γ (β.prod δ)).symm MeasurableEquiv.prodAssoc
  exact h₁.trans (h₅.trans h₆)

theorem farQuadSwap_integral
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] (f : (A×C)×(B×D) → ℂ) :
    (∫ p : (A×B)×(C×D), f ((p.1.1,p.2.1),(p.1.2,p.2.2)) ∂(α.prod β).prod (γ.prod δ)) =
      ∫ p, f p ∂(α.prod γ).prod (β.prod δ) := by
  exact (farQuadSwap_measurePreserving α β γ δ).integral_comp farQuadSwap.measurableEmbedding f

end
end Falconer
