import Falconer.PlateExpActualDecomposition
import Falconer.SmoothPatchActualTangencyNull
open Set Metric MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace Falconer
noncomputable section
/-- Mixed original diffuse/charged case. Tangency to the charged
patch at its pin forces the diffuse input into the actual rank-k
exponential image. Borel true tangent membership is proved using the
compact chart inverse and extension of the true smooth Log. Fubini
then gives exact original product-nullity, not a new paired law. -/
theorem smoothPatch_diffuse_charged_tangent_null
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {k : ℕ} (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Exp Log : E×E→E) (S T : Set (E×E))
    (hT : IsOpen T) (hLog : ContinuousOn Log T)
    (hr : ∀ p∈T,(p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)
    (hDiffuse : ∀ y : E,∀ H : Submodule ℝ E,Module.finrank ℝ H=k →
      μ ((fun v=>Exp (y,v)) '' ({v | (y,v)∈S}∩H))=0)
    (φ : EuclideanSpace ℝ (Fin k)→E) (Q L : Set (EuclideanSpace ℝ (Fin k)))
    (hQ : IsOpen Q) (hφ : ContDiffOn ℝ 1 φ Q) (hL : IsCompact L) (hLQ : L⊆Q)
    (hiφ : InjOn φ L) (hI : ∀ u∈L,Function.Injective (fderiv ℝ φ u)) :
    (ν.prod μ) ((fun p : EuclideanSpace ℝ (Fin k)×E=>(φ p.1,p.2)) ''
      {p | p.1∈L ∧ (φ p.1,p.2)∈T ∧ Log (φ p.1,p.2)∈LinearMap.range (fderiv ℝ φ p.1).toLinearMap})=0 := by
  obtain ⟨ζ,hζ,hζL,hζInv⟩ := smoothPatch_compact_chart_measurable_inverse φ L hL
    (hφ.continuousOn.mono hLQ) hiφ
  obtain ⟨C,hC,hCeq⟩ := smoothPatch_measurable_extend_continuousOn Q hQ.measurableSet
    (fderiv ℝ φ) (hφ.continuousOn_fderiv_of_isOpen hQ (by norm_num))
  obtain ⟨L₀,hL₀,hL₀eq⟩ := smoothPatch_measurable_extend_continuousOn T hT.measurableSet Log hLog
  let J := T ∩ (Prod.fst ⁻¹' (φ '' L))
  have hJ : MeasurableSet J := hT.measurableSet.inter
    (measurable_fst (hL.image_of_continuousOn (hφ.continuousOn.mono hLQ)).measurableSet)
  let K := fun p : E×E => C (ζ p.1)
  let A := {p∈J | L₀ p∈LinearMap.range (K p).toLinearMap}
  have hA : MeasurableSet A := hJ.inter (smoothPatch_measurable_range_member K L₀
    (fun v=>((ContinuousLinearMap.apply ℝ E v).continuous.measurable.comp
      (hC.comp (hζ.comp measurable_fst)))) hL₀)
  have hn : (ν.prod μ) A=0 := by
    apply Measure.measure_prod_null_of_ae_null hA
    filter_upwards [] with y
    by_cases hy : y∈φ '' L
    · let H := LinearMap.range (fderiv ℝ φ (ζ y)).toLinearMap
      have hdim : Module.finrank ℝ H=k := by
        dsimp [H]
        rw [LinearMap.finrank_range_of_inj (hI _ (hζL hy))]
        simp
      refine measure_mono_null ?_ (hDiffuse y H hdim)
      intro x hx
      have hxt : (y,x)∈T := hx.1.1
      refine ⟨Log (y,x),⟨(hr _ hxt).1,?_⟩,(hr _ hxt).2⟩
      have hK := hx.2
      change L₀ (y,x)∈LinearMap.range (C (ζ y)).toLinearMap at hK
      rw [hL₀eq _ hxt,hCeq _ (hLQ (hζL hy))] at hK
      exact hK
    · apply measure_mono_null (t:=∅) _ (measure_empty)
      intro x hx
      exact False.elim (hy hx.1.2)
  refine measure_mono_null ?_ hn
  rintro _ ⟨p,⟨hpL,hpT,hTan⟩,rfl⟩
  have hy : φ p.1∈φ '' L := ⟨p.1,hpL,rfl⟩
  have he : ζ (φ p.1)=p.1 := hiφ (hζL hy) hpL (hζInv _ hy)
  refine ⟨⟨hpT,hy⟩,?_⟩
  change L₀ (φ p.1,p.2)∈LinearMap.range (C (ζ (φ p.1))).toLinearMap
  rw [hL₀eq _ hpT,he,hCeq _ (hLQ hpL)]
  exact hTan
end
end Falconer
