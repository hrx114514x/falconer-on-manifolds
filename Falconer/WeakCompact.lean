import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

open scoped CompactlySupported ENNReal
open Set Filter Topology TopologicalSpace MeasureTheory

/-! Weak compactness on a compact carrier, via scalar ultrafilter limits and
Riesz–Markov–Kakutani. The argument is specialized to probability measures;
compare Mathlib's later `MeasureTheory.Measure.Prokhorov` development. -/

namespace Falconer

theorem compactSpace_probabilityMeasure (E : Type*) [TopologicalSpace E] [CompactSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] :
    CompactSpace (ProbabilityMeasure E) := by
  classical
  refine ⟨isCompact_iff_ultrafilter_le_nhds'.2 (fun f _ ↦ ?_)⟩
  have L (g : C_c(E, ℝ)) :
      ∃ x ∈ Icc (-‖(ofCompactSupport g g.continuous g.hasCompactSupport)‖) ‖(ofCompactSupport g g.continuous g.hasCompactSupport)‖,
        Tendsto (fun μ : ProbabilityMeasure E ↦ ∫ x, g x ∂(μ : Measure E)) f (𝓝 x) := by
    simp only [Tendsto, ← Ultrafilter.coe_map]
    apply IsCompact.ultrafilter_le_nhds' isCompact_Icc
    simp only [Ultrafilter.mem_map]
    apply Filter.Eventually.of_forall
    intro μ
    have h : ‖∫ x, g x ∂(μ : Measure E)‖ ≤ ‖(ofCompactSupport g g.continuous g.hasCompactSupport)‖ := by
      calc
        _ ≤ ∫ x, ‖g x‖ ∂(μ : Measure E) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : E, ‖(ofCompactSupport g g.continuous g.hasCompactSupport)‖ ∂(μ : Measure E) :=
          integral_mono
            (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).norm
            (integrable_const _) (fun x ↦ (ofCompactSupport g g.continuous g.hasCompactSupport).norm_coe_le_norm x)
        _ = _ := by simp
    exact abs_le.mp h
  choose Λ hΛmem hΛ using L
  let Λ' : C_c(E, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λ
      map_add' g k := by
        apply tendsto_nhds_unique (hΛ (g + k))
        convert (hΛ g).add (hΛ k) using 1
        funext μ
        exact integral_add (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
          (k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport)
      map_smul' c g := by
        apply tendsto_nhds_unique (hΛ (c • g))
        convert (hΛ g).const_smul c using 1
        funext μ
        exact integral_smul c _ }
  have hpos : ∀ g, 0 ≤ g → 0 ≤ Λ' g := by
    intro g hg
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hΛ g)
      (fun μ ↦ integral_nonneg hg)
  let μ := RealRMK.rieszMeasure hpos
  let o : C_c(E, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have ho : Λ' o = 1 := tendsto_nhds_unique (hΛ o) (by simpa only [o, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.one_apply, integral_const, measure_univ, ENNReal.toReal_one, measureReal_def, one_smul] using
    (tendsto_const_nhds : Tendsto (fun _ : ProbabilityMeasure E ↦ (1 : ℝ)) f (𝓝 1)))
  have hle : μ univ ≤ 1 := by
    simpa [μ, ho] using RealRMK.rieszMeasure_le_of_eq_one hpos (f := o)
      (fun x ↦ by simp [o]) isCompact_univ (fun x ↦ by simp [o])
  have hreal : (μ univ).toReal = 1 := by
    simpa [o, μ, measureReal_def, ho] using RealRMK.integral_rieszMeasure hpos o
  let m : ProbabilityMeasure E := ⟨μ, ⟨by
    rw [← ENNReal.ofReal_toReal (hle.trans_lt ENNReal.one_lt_top).ne, hreal, ENNReal.ofReal_one]⟩⟩
  refine ⟨m, mem_univ _, ?_⟩
  change Tendsto id f (𝓝 m)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let g' : C_c(E, ℝ) := ⟨g.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
  convert hΛ g' using 1
  change 𝓝 (∫ x, g' x ∂μ) = 𝓝 (Λ' g')
  rw [RealRMK.integral_rieszMeasure hpos g']


/-- A compact-space limit satisfying all eventual open-set mass bounds at once.
In the Frostman application the open sets are balls, and the approximating
measures and their eventual bounds are obtained by the finite construction. -/
theorem exists_probabilityMeasure_for_eventual_open_bounds
    {E I J : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {l : Filter I} [NeBot l] (μs : I → ProbabilityMeasure E)
    (U : J → Set E) (c : J → ℝ≥0∞) (ho : ∀ j, IsOpen (U j))
    (hb : ∀ j, ∀ᶠ i in l, (μs i : Measure E) (U j) ≤ c j) :
    ∃ μ : ProbabilityMeasure E, ∀ j, (μ : Measure E) (U j) ≤ c j := by
  letI := compactSpace_probabilityMeasure E
  obtain ⟨u, hu⟩ := Filter.exists_ultrafilter_le (f := l)
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.ultrafilter_le_nhds' (Ultrafilter.map μs u) (Filter.univ_mem : univ ∈ (↑(Ultrafilter.map μs u) : Filter (ProbabilityMeasure E)))
  have hweak : Tendsto μs (u : Filter I) (𝓝 μ) := by
    simpa only [Ultrafilter.coe_map] using hμ
  refine ⟨μ, fun j => (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak (ho j)).trans ?_⟩
  exact liminf_le_of_frequently_le' ((hb j).filter_mono hu).frequently

end Falconer
