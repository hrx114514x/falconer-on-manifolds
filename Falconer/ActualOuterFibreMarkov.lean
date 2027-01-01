import Falconer.ActualProjectionFibrePayment
import Falconer.ActualParallelThresholdPayment

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The original parallel and projection bad laws can be combined
without doubling the loss: every descriptor selects exactly one
of the two tests. This is the literal original F from the mixed
full-anchor construction, not a new family. -/
theorem original_mixed_mask_bad_mass {d : ℕ} (P T : FullAnchorTests (SuffixAnchorIndex d) E)
    (ν : Measure (DirectionSphere E)) (n : ℕ) (idx : SuffixAnchorIndex d) (η : ℝ≥0∞)
    (hP : idx.1.2.2=false→ν (P.good n idx)ᶜ≤η)
    (hT : idx.1.2.2=true→ν (T.good n idx)ᶜ≤η) :
    ν ((suffixMixedTests P T).good n idx)ᶜ≤η := by
  cases h : idx.1.2.2
  · simpa [suffixMixedTests,h] using hP h
  · simpa [suffixMixedTests,h] using hT h

/-- Actual outer bad-fibre mass is exactly the level-zero bad angular
mass of the original canonical pin anchor. This matches the original
two-sided cap prepared transfer without any missing disintegration. -/
theorem outerActualAnchor_bad_eq {d : ℕ} (N : ℕ)
    (ν : Measure E) (G : Set (E×E)) (hG : MeasurableSet G)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (i : ℕ) (desc : MaskDescriptor)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (x : E)
    (hgood : ∀ z,MeasurableSet (F.good i (desc,z))) :
    ν {y | (x,y)∈G ∧ (x,y)∉outerActualAnchorGood N b o C F i desc w}=
      originalSphereFibre ν G w x (F.good i (desc,(bCanonicalAmbientLeaf b o C N x).val.take desc.1))ᶜ := by
  simpa only [outerActualAnchorGood,mem_setOf_eq] using originalSphereFibre_bad_eq ν G hG w hw x
    (F.good i (desc,(bCanonicalAmbientLeaf b o C N x).val.take desc.1)) (hgood _)

theorem outerActualAnchor_reverse_bad_eq {d : ℕ} (N : ℕ)
    (μ : Measure E) (G : Set (E×E)) (hG : MeasurableSet G)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (i : ℕ) (desc : MaskDescriptor)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (y : E)
    (hgood : ∀ z,MeasurableSet (F.good i (desc,z))) :
    μ {x | (x,y)∈G ∧ (y,x)∉outerActualAnchorGood N b o C F i desc (fun p=>w p.swap)}=
      originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) y
        (F.good i (desc,(bCanonicalAmbientLeaf b o C N y).val.take desc.1))ᶜ := by
  simpa only [outerActualAnchorGood,mem_setOf_eq,mem_preimage,Prod.swap_prod_mk] using
    originalSphereFibre_bad_eq μ (Prod.swap ⁻¹' G) (measurable_swap hG)
      (fun p=>w p.swap) (hw.comp measurable_swap) y
      (F.good i (desc,(bCanonicalAmbientLeaf b o C N y).val.take desc.1)) (hgood _)

end
end Falconer
