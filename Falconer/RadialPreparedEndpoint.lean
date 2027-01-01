import Falconer.RadialLogBorel
import Falconer.RadialActualOneScaleTwoSided

/-! End-to-end closing of the radial exponent from actual prepared
one-scale data for a smooth inverse collar. The deep Ren incidence and
the actual construction of every prepared class are still explicit in
the one-scale data premise; the outer endpoint is not assumed. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

theorem radialLog_prepared_endpoint
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E × E → E) (Γ O O' : Set (E × E))
    (hΓ : MeasurableSet Γ) (hmass : 0 < (μ.prod ν) Γ)
    (hΓO : Γ ⊆ O) (hΓO' : ∀ p ∈ Γ, (p.2,p.1) ∈ O')
    (hO : IsOpen O) (hO' : IsOpen O')
    (hL : ContDiffOn ℝ ∞ Log O) (hL' : ContDiffOn ℝ ∞ Log O')
    (hn : ∀ p ∈ O, Log p ≠ 0) (hn' : ∀ p ∈ O', Log p ≠ 0)
    {s₀ τ C : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hinit : ∀ p r, 0 < r → r ≤ 1 →
      radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) Γ p r ≤
        ENNReal.ofReal (C*r^s₀))
    (I J I' J' : Type*)
    (hdata : ∀ q, s₀ ≤ q → q < τ → ∃ c h ε : ℝ, 0 < c ∧ 0 < h ∧ 0 < ε ∧
      ∃ N₀ : ℕ, ∃ L : ℝ≥0∞, L < ⊤ ∧
        ∀ N ≥ N₀, ∀ A ⊆ Γ, MeasurableSet A →
          radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log)
            (radialLogDirection Log)) A q ε N →
          Nonempty (RadialActualOneScalePrepared μ ν A (radialLogBorel Log O')
            ((2:ℝ)^N) q c h (radialDepthRadius N) L I J) ∧
          Nonempty (RadialActualOneScalePrepared ν μ (Prod.swap ⁻¹' A) (radialLogBorel Log O)
            ((2:ℝ)^N) q c h (radialDepthRadius N) L I' J')) :
    ∃ H : Set (E × E), MeasurableSet H ∧ H ⊆ Γ ∧ 0 < (μ.prod ν) H ∧
      ∀ ε > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ p r, 0 < r → r ≤ 1 →
        radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) H p r ≤
          ENNReal.ofReal (c*r^(τ-ε)) := by
  let π : E → E → E := fun x y => radialLogBorel Log O (x,y)
  let π' : E → E → E := fun x y => radialLogBorel Log O' (x,y)
  let F := radialOriginalPinTest μ ν π π'
  have heq : ∀ A ⊆ Γ, ∀ p r, F A p r =
      radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) A p r :=
    fun A hA => radialLogBorel_pinTest_eq μ ν Log O O' A (hA.trans hΓO) (fun p hp => hΓO' p (hA hp))
  have hstart := radialOriginalPinTest_start μ ν π π' Γ hΓ
    (s:=s₀) (C:=C) (fun p r hr hr1 => by change F Γ p r ≤ _; rw [heq Γ Subset.rfl p r]; exact hinit p r hr hr1)
  have hg : ∀ q, s₀ ≤ q → q < τ → ∃ b > 0, ∃ ε > 0,
      radialOneScaleGain (μ.prod ν) F Γ q b ε := by
    intro q hq hqτ
    obtain ⟨c,h,ε,hc,hh,hε,N₀,L,hLfin,hprep⟩ := hdata q hq hqτ
    refine ⟨2*c*h/5,by positivity,ε,hε,?_⟩
    apply radialActualOneScale_of_prepared μ ν Γ π π'
      (radialLogBorel_measurable Log O hO hL hn)
      (radialLogBorel_measurable Log O' hO' hL' hn')
      q ε c h hc hh N₀ L hLfin (I:=I) (J:=J) (I':=I') (J':=J')
    intro N hN A hA hAm hcap
    apply hprep N hN A hA hAm
    exact (radialLogBorel_capEstimate_eq μ ν Log O O' Γ A hΓO hΓO' hA q ε N).mp hcap
  have hf := radialAvailable_endpoint (μ.prod ν) F Γ
    (radialOriginalPinTest_relation_mono μ ν π π')
    (radialOriginalPinTest_mass_le_one μ ν π π')
    (radialOriginalPinTest_radius_mono μ ν π π') hs₀ hsτ hstart hg
  let η := ((μ.prod ν) Γ / 2) / 2
  have hη : 0 < η := ENNReal.div_pos ((ENNReal.div_pos hmass.ne' (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).ne') (by norm_num)
  have hηmass : η+η < (μ.prod ν) Γ := by
    rw [show η+η = ((μ.prod ν) Γ)/2 from ENNReal.add_halves _]
    exact ENNReal.half_lt_self hmass.ne' (measure_ne_top _ _)
  obtain ⟨H,hHm,hHs,hHp,hcap⟩ := radialAvailable_fixed_all_exponents (μ.prod ν) F Γ hΓ
    (radialOriginalPinTest_relation_mono μ ν π π') hf hη hηmass
  refine ⟨H,hHm,hHs,hHp,?_⟩
  intro ε hε
  obtain ⟨c,hc,h⟩ := hcap ε hε
  exact ⟨c,hc,fun p r hr hr1 => by simpa [← heq H hHs p r] using h p r hr hr1⟩

end
end Falconer
