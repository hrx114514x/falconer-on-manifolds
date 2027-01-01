import Falconer.LowCutoffMajorant
import Falconer.CompactSchwartzAmplitude
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set MeasureTheory Metric
open scoped ENNReal SchwartzMap ContDiff
namespace Falconer

/-- The previously supplied fixed nonnegative real radial cutoff exists:
take the actual smooth bump of the real line, with inner radius one. -/
theorem exists_lowFixedCutoff :
    ∃ χ : 𝓢(ℝ, ℂ), (∀ r, (χ r).im = 0) ∧
      (∀ r, 0 ≤ (χ r).re) ∧ (∀ r ∈ Icc (0:ℝ) 1, 1 ≤ (χ r).re) := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f : ℝ → ℂ := fun r => (β r : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hs : Function.support f = Function.support (⇑β) := by
    ext r
    simp [f,Function.mem_support]
  have hc : HasCompactSupport f := by
    unfold HasCompactSupport tsupport
    rw [hs]
    exact β.hasCompactSupport
  refine ⟨compactSchwartzAmplitude f hf hc, ?_, ?_, ?_⟩
  · intro r
    simp [f]
  · intro r
    simpa [f] using β.nonneg' r
  · intro r hr
    have hb : r ∈ closedBall (0:ℝ) β.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2
    simp [f, β.one_of_mem_closedBall hb]

/-- The low band kernel theorem with no cutoff hypothesis. -/
theorem lowDistanceEnergy_actual_low_band_kernel :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type*} [MeasurableSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
      (B : ℝ), 0 < B →
      (∫ r in (0:ℝ)..B, lowDistanceEnergy μ (fun x => 2*Real.pi*u x) r) ≤
      ∫ p : X × X, B*C*(1+B*|u p.1-u p.2|)^(-2:ℝ) ∂μ.prod μ := by
  obtain ⟨χ,hi,h₀,h₁⟩ := exists_lowFixedCutoff
  exact lowDistanceEnergy_low_band_kernel χ hi h₀ h₁

end Falconer
