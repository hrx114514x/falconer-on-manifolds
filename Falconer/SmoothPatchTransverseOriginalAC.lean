import Falconer.SmoothPatchActualBesov
import Falconer.SmoothPatchTwoDirectionSpectralData
import Falconer.MeasureEndpoint
import Falconer.SmoothPatchCountableCover
import Falconer.Frostman
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
/-- The charged transverse spectral input is an estimate on the actual
retained weighted approximants, not an AC assumption. The exact TV
error yields AC of the original entire rectangle, removing its
positive physical distance weight. -/
theorem smoothPatch_transverse_original_AC_of_shell
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hμ : μ Aᶜ=0) (hν : ν Bᶜ=0)
    (D : E×E→ℝ) (hD : Measurable D)
    (w : E×E→ℝ≥0∞) (hw : Measurable w) (hwpos : ∀ p∈A×ˢB,w p≠0)
    (α : Measure ℝ) [IsFiniteMeasure α] (β : ℕ→Measure ℝ) [∀ n,IsFiniteMeasure (β n)]
    (hα : α=(((μ.prod ν).restrict (A×ˢB)).withDensity w).map D)
    {a b C e : ℝ} (hC : 0≤C) (he : 0<e) (hSupport : ∀ᵐ y ∂α,y∈Icc a b)
    (hTV : ∀ N, (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ≤
      ENNReal.ofReal (C*((2:ℝ)^N)^(-e)))
    (hShell : ∃ K γ : ℝ,0≤K ∧ 0<γ ∧ ∀ n : ℕ,let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier (β (n+1)) r‖^2))≤
        ENNReal.ofReal (K*R^(-γ))) :
    (μ.prod ν).map D≪volume := by
  obtain ⟨K,γ,hK,hγ,hS⟩ := hShell
  obtain ⟨θ,hθ,hθ1,f,hfm,hfi,hfn,hαf,_⟩ :=
    patchBand_fixed_law_besov α β a b C K e γ hC hK he hγ hSupport (fun n=>hTV (n+1)) hS
  have hac : α≪volume := by rw [hαf]; exact withDensity_absolutelyContinuous _ _
  have hprod : (μ.prod ν) (A×ˢB)ᶜ=0 := Measure.measure_prod_compl_eq_zero hμ hν
  have heq : (μ.prod ν).restrict (A×ˢB)=μ.prod ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hprod)
  rw [hα,heq] at hac
  exact map_absolutelyContinuous_of_positive_weight hD hw.aemeasurable
    ((ae_iff.mpr hprod).mono (fun p hp=>hwpos p hp)) hac

/-- Local restrictions and renormalization keep the literal original
Frostman law; no chart-dependent auxiliary Frostman measure is selected. -/
theorem smoothPatch_normalized_restrict_frostman
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (A : Set E) (hA : MeasurableSet A)
    (hpos : 0<μ A) {s : ℝ} (hF : FrostmanBound μ s) :
    let μ' := (μ A)⁻¹ • μ.restrict A
    IsProbabilityMeasure μ' ∧ μ' Aᶜ=0 ∧ FrostmanBound μ' s := by
  let μ' := (μ A)⁻¹ • μ.restrict A
  have hfin : μ A≠⊤ := measure_ne_top _ _
  have hinv : (μ A)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hpos.ne'
  refine ⟨⟨?_⟩,?_,?_⟩
  · dsimp [μ']
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ENNReal.inv_mul_cancel hpos.ne' hfin]
  · dsimp [μ']
    rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty,mul_zero]
  · obtain ⟨K,hK,hFK⟩ := hF.restrict A
    refine ⟨((μ A)⁻¹).toReal*K,by positivity,?_⟩
    intro x r hr
    dsimp [μ']
    refine (mul_le_mul_left' (hFK x r hr) _).trans_eq ?_
    rw [←ENNReal.ofReal_toReal hinv,←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
end
end Falconer
