import Falconer.SmoothPatchTransverseFractionalMaskAC
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Explicit prepared masked-shell input. K_N is the full-test subset
of the supplied cap-retained G_N. All mass loss is on the actual
weighted rectangle, and the shell uses its fractional masks. -/
def SmoothPatchPreparedMaskShell {E : Type*} [MeasurableSpace E]
    (m : Measure (E×E)) (D : E×E→ℝ) (G : ℕ→Set (E×E)) : Prop :=
  ∃ K : ℕ→Set (E×E), (∀ N,MeasurableSet (K N) ∧ K N⊆G N) ∧
  ∃ mask : ℕ→E×E→ℝ≥0∞, (∀ N,Measurable (mask N)) ∧ (∀ N p,mask N p≤1) ∧
    (∀ N p,p∈K N→mask N p=1) ∧
  ∃ C e H γ : ℝ,0≤C ∧ 0<e ∧ 0≤H ∧ 0<γ ∧
    (∀ N,m (K N)ᶜ≤ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) ∧
    (∀ n : ℕ,let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R),
        ENNReal.ofReal (‖spatialMeasureFourier ((m.withDensity (mask (n+1))).map D) r‖^2))≤
        ENNReal.ofReal (H*R^(-γ)))

theorem smoothPatch_prepared_mask_original_AC
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hμ : μ Aᶜ=0) (hν : ν Bᶜ=0)
    (D : E×E→ℝ) (hD : Measurable D) (hDpos : ∀ p∈A×ˢB,0<D p)
    (nθ : ℝ) (G : ℕ→Set (E×E))
    (α : Measure ℝ) [IsFiniteMeasure α]
    (hα : α=(((μ.prod ν).restrict (A×ˢB)).withDensity
      (fun p=>ENNReal.ofReal ((D p)^(-nθ/2)))).map D)
    (a b : ℝ) (hSupport : ∀ᵐ y ∂α,y∈Icc a b)
    (hShell : SmoothPatchPreparedMaskShell
      (((μ.prod ν).restrict (A×ˢB)).withDensity (fun p=>ENNReal.ofReal ((D p)^(-nθ/2)))) D G) :
    (μ.prod ν).map D≪volume := by
  let w := fun p : E×E => ENNReal.ofReal ((D p)^(-nθ/2))
  let m := ((μ.prod ν).restrict (A×ˢB)).withDensity w
  have hEq : α=m.map D := hα
  letI : IsFiniteMeasure m := ⟨by
    have hh := measure_lt_top α univ
    rw [hEq,Measure.map_apply hD MeasurableSet.univ,preimage_univ] at hh
    exact hh⟩
  obtain ⟨K,hK,mask,hmask,hmask1,hplateau,C,e,H,γ,hC,he,hH,hγ,hRate,hS⟩ := hShell
  refine smoothPatch_transverse_fractional_mask_AC μ ν A B hA hB hμ hν D hD w
    (ENNReal.continuous_ofReal.measurable.comp (hD.pow_const _))
    (fun p hp=>ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hDpos p hp) _)))
    m rfl (by rw [←hEq]; exact hSupport) K (fun N=>(hK N).1) mask hmask hmask1 hplateau hC he hRate ⟨H,γ,hH,hγ,hS⟩
end
end Falconer
