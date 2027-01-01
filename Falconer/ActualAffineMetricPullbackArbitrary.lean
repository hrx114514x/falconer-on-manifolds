import Falconer.ActualAffineMetricNormalization
open Set
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
/-- For any chosen invertible normalizing coordinates, pullback smoothness,
positivity, and symmetry follow from the original metric. This is the
arbitrary-normalizer counterpart to the existence theorem. -/
theorem actualAffine_metric_pullback_arbitrary
    (G:E→E→L[ℝ] E) (U:Set E) (hU:IsOpen U) (o:E) (ho:o∈U)
    (hG:ContDiffOn ℝ ∞ G U)
    (hp:∀ u∈U,∀ v:E,v≠0→0<⟪G u v,v⟫_ℝ)
    (hS:∀ u∈U,∀ v w:E,⟪G u v,w⟫_ℝ=⟪G u w,v⟫_ℝ)
    (L:E≃L[ℝ] E) :
    let U' := (fun u:E=>o+L u) ⁻¹' U
    let G' := actualMetricAffinePullback G o L
    IsOpen U' ∧ (0:E)∈U' ∧ ContDiffOn ℝ ∞ G' U' ∧
      (∀ u∈U',∀ v:E,v≠0→0<⟪G' u v,v⟫_ℝ) ∧
      (∀ u∈U',∀ v w:E,⟪G' u v,w⟫_ℝ=⟪G' u w,v⟫_ℝ) := by
  let f := fun u:E=>o+L u
  let U' := f⁻¹' U
  let G' := actualMetricAffinePullback G o L
  have hf : ContDiff ℝ ∞ f := contDiff_const.add L.toContinuousLinearMap.contDiff
  refine ⟨hU.preimage hf.continuous,by simpa [U',f] using ho,?_,?_,?_⟩
  · unfold actualMetricAffinePullback
    exact contDiffOn_const.clm_comp ((hG.comp hf.contDiffOn (fun u hu=>hu)).clm_comp contDiffOn_const)
  · intro u hu v hv
    rw [actualMetricAffinePullback_inner]
    exact hp _ hu _ (fun hz=>hv (L.injective (by simpa using hz)))
  · intro u hu v w
    rw [actualMetricAffinePullback_inner,actualMetricAffinePullback_inner]
    exact hS _ hu _ _
end
end Falconer
