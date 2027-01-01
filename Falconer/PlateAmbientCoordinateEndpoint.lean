import Falconer.PlateAmbientActual
import Falconer.RadialLogBoxPinTests

/-! The actual ambient near-full plate family is exactly the antitone
finite-rectangle family required by the radial/analytic preparation.
The measurable direction extension changes no retained fibre mass.
The independent-loss one-scale data yield the prescribed cap bound on
actual subrelations of the finite family, preserving its rectangle and
limit approximation estimates (not replacing it by the limit). -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem PlateAmbientFamily.radial_coordinate_independent
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E × E → E) (R : Set (E × E)) (k : ℕ) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R k omegaVal b)
    (O O' : Set (E × E)) (hO : IsOpen O) (hO' : IsOpen O')
    (hL : ContDiffOn ℝ ∞ Log O) (hL' : ContDiffOn ℝ ∞ Log O')
    (hn : ∀ p ∈ O, Log p ≠ 0) (hn' : ∀ p ∈ O', Log p ≠ 0)
    (hΓO : ∀ N, P.ΓN N ⊆ O) (hΓO' : ∀ N p, p ∈ P.ΓN N → (p.2,p.1) ∈ O')
    (P₁ P₂ : Set E) (hP₁ : MeasurableSet P₁) (hP₂ : MeasurableSet P₂)
    (hC : ∀ x ∈ C.carrier, coord.symm x ∈ P₁)
    (hD : ∀ y ∈ D.carrier, coord.symm y ∈ P₂)
    {s₀ τ C₀ : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hinit : ∀ N : ℕ, ∀ p r, radialDepthRadius N ≤ r → r ≤ 1 →
      radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)
        (P.ΓN N) p r ≤ ENNReal.ofReal (C₀*r^s₀))
    (I J I' J' : Type*)
    (hdata : ∀ q, s₀ ≤ q → q < τ → ∃ c h ε β : ℝ, 0 < c ∧ 0 < h ∧ 0 < ε ∧ 0 < β ∧
      ∃ N₀ : ℕ, ∃ L : ℝ≥0∞, L < ⊤ ∧
        ∀ N ≥ N₀, ∀ G ⊆ P.ΓN N, MeasurableSet G →
          radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log)
            (radialLogDirection Log)) G q ε N →
          Nonempty (RadialActualIndependentPrepared (μ.map coord) ν ((Prod.map coord.symm id) ⁻¹' G)
            (fun p => radialLogBoxBorel Log O' P₂ (p.1,coord.symm p.2))
            ((2:ℝ)^N) q c h (radialDepthRadius N) β L I J) ∧
          Nonempty (RadialActualIndependentPrepared (ν.map coord) μ ((Prod.map coord.symm id) ⁻¹' (Prod.swap ⁻¹' G))
            (fun p => radialLogBoxBorel Log O P₁ (p.1,coord.symm p.2))
            ((2:ℝ)^N) q c h (radialDepthRadius N) β L I' J')) :
    radialAvailableFamily (μ.prod ν)
      (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log))
      P.ΓN τ := by
  let π := fun x y => radialLogBoxBorel Log O P₁ (x,y)
  let π' := fun x y => radialLogBoxBorel Log O' P₂ (x,y)
  have hbox := P.subset_box C D coord μ ν Log R k omegaVal b P₁ P₂ hC hD
  have hf : radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν π π') P.ΓN τ := by
    apply radialCoordinateIndependentFamily_endpoint μ ν coord.toHomeomorph.toMeasurableEquiv
      coord.toHomeomorph.toMeasurableEquiv P.ΓN P.measurable_N P.antitone_N π π'
      (radialLogBoxBorel_measurable Log O P₁ hO hL hn hP₁)
      (radialLogBoxBorel_measurable Log O' P₂ hO' hL' hn' hP₂) hs₀ hsτ (C:=C₀)
    · intro N p r hr hr1
      change radialOriginalPinTest μ ν π π' (P.ΓN N) p r ≤ _
      rw [show radialOriginalPinTest μ ν π π' (P.ΓN N) p r =
        radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) (P.ΓN N) p r
          from radialLogBoxBorel_pinTest_eq μ ν Log O O' (P.ΓN N) P₁ P₂ (hbox N) (hΓO N) (hΓO' N) p r]
      exact hinit N p r hr hr1
    · intro q hq hqτ
      obtain ⟨c,h,ε,β,hc,hh,hε,hβ,N₀,L,hLf,hprep⟩ := hdata q hq hqτ
      refine ⟨c,h,ε,β,hc,hh,hε,hβ,N₀,L,hLf,?_⟩
      intro N hN G hG hGm hcap
      exact hprep N hN G hG hGm
        ((radialLogBoxBorel_capEstimate_eq μ ν Log O O' (P.ΓN N) G P₁ P₂ (hbox N) (hΓO N) (hΓO' N) hG q ε N).mp hcap)
  intro e he
  obtain ⟨A,ρ,N₀,hA,hρ,hf⟩ := hf e he
  refine ⟨A,ρ,N₀,hA,hρ,?_⟩
  intro N hN
  obtain ⟨G,hGm,hGs,hGl,hGc⟩ := hf N hN
  exact ⟨G,hGm,hGs,hGl,
    (radialLogBoxBorel_capEstimate_eq μ ν Log O O' (P.ΓN N) G P₁ P₂ (hbox N) (hΓO N) (hΓO' N) hGs τ e N).mp hGc⟩

end
end FrostmanCube
end Falconer
