import Falconer.PlateAmbientOneSidedDual
import Falconer.PlateAmbientSwap

/-! The two coordinate-source preparations on the same original
coarse ambient family and its exact swap yield the original
two-sided cap gain. The Borel box extensions change no cap test. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialOriginalPinTest_swap_same
    (μ ν : Measure E) (π : E→E→E) (G : Set (E×E)) (q ε : ℝ) (N : ℕ) :
    radialCapEstimate (radialOriginalPinTest μ ν π π) G q ε N →
    radialCapEstimate (radialOriginalPinTest ν μ π π) (Prod.swap ⁻¹' G) q ε N := by
  intro h p r hr hr1
  cases p with
  | inl p => exact h (Sum.inr p) r hr hr1
  | inr p => exact h (Sum.inl p) r hr hr1

namespace FrostmanCube
variable {d : ℕ}

theorem PlateAmbientFamily.coordinate_gain_of_sided
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E→E) (rel : Set (E×E)) (m : ℕ) (omegaVal band : ℝ)
    (Fam : PlateAmbientFamily C D coord μ ν Log rel m omegaVal band)
    (homegaVal : 0≤omegaVal) (homegaVal1 : omegaVal≤1)
    (O O' : Set (E×E)) (P Z : Set E)
    (hO : IsOpen O) (hO' : IsOpen O')
    (hLog : ContDiffOn ℝ ∞ Log O) (hLog' : ContDiffOn ℝ ∞ Log O')
    (hn : ∀ p∈O, Log p≠0) (hn' : ∀ p∈O', Log p≠0)
    (hP : MeasurableSet P) (hZ : MeasurableSet Z)
    (hPZ : P ×ˢ Z ⊆ O) (hZP : Z ×ˢ P ⊆ O')
    (hC : ∀ z∈C.carrier, coord.symm z∈Z) (hD : ∀ p∈D.carrier, coord.symm p∈P)
    {q ε c h β : ℝ} (hc : 0<c) (hh : 0<h) (hβ : 0<β)
    (N₁ N₂ : ℕ)
    (h₁ : ∀ N≥N₁, ∀ G ⊆ Fam.ΓN N, MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log)
        (radialLogDirection Log)) G q ε N →
      Nonempty (RadialActualIndependentPrepared (μ.map coord) ν
        ((Prod.map coord.symm id) ⁻¹' G)
        (fun p => radialLogBoxBorel Log O P (p.1,coord.symm p.2))
        ((2:ℝ)^N) q c h (radialDepthRadius N) β 2 (List ℕ) (RadialGridNode d)))
    (h₂ : ∀ N≥N₂, ∀ G ⊆ (Fam.swap C D coord μ ν Log rel m omegaVal band homegaVal homegaVal1).ΓN N,
      MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest ν μ (radialLogDirection Log)
        (radialLogDirection Log)) G q ε N →
      Nonempty (RadialActualIndependentPrepared (ν.map coord) μ
        ((Prod.map coord.symm id) ⁻¹' G)
        (fun p => radialLogBoxBorel Log O' Z (p.1,coord.symm p.2))
        ((2:ℝ)^N) q c h (radialDepthRadius N) β 2 (List ℕ) (RadialGridNode d))) :
    radialOneScaleFamilyGain (μ.prod ν) (radialOriginalPinTest μ ν
      (radialLogDirection Log) (radialLogDirection Log)) Fam.ΓN q (2*c*h/5) ε := by
  let π := fun x y => radialLogBoxBorel Log O' Z (x,y)
  let π' := fun y x => radialLogBoxBorel Log O P (y,x)
  have hπ := radialLogBoxBorel_measurable Log O' Z hO' hLog' hn' hZ
  have hπ' := radialLogBoxBorel_measurable Log O P hO hLog hn hP
  have hbox := Fam.subset_box C D coord μ ν Log rel m omegaVal band Z P hC hD
  have hbox' (N : ℕ) : Fam.ΓN N ⊆ O' := (hbox N).trans hZP
  have hbox'' (N : ℕ) (p : E×E) (hp : p∈Fam.ΓN N) : (p.2,p.1)∈O :=
    hPZ ⟨(hbox N hp).2,(hbox N hp).1⟩
  have hgain : radialOneScaleFamilyGain (μ.prod ν) (radialOriginalPinTest μ ν π π')
      Fam.ΓN q (2*c*h/5) ε := by
    apply radialCoordinateIndependentFamily_gain μ ν coord.toHomeomorph.toMeasurableEquiv
      coord.toHomeomorph.toMeasurableEquiv Fam.ΓN π π' hπ hπ'
      q ε c h β hc hh hβ (max N₁ N₂) 2 (by norm_num)
    intro N hN G hG hGm hcap
    have hraw := (radialLogBoxBorel_capEstimate_eq μ ν Log O' O (Fam.ΓN N) G Z P
      (hbox N) (hbox' N) (hbox'' N) hG q ε N).mp hcap
    have hswap : Prod.swap ⁻¹' G ⊆ (Fam.swap C D coord μ ν Log rel m omegaVal band homegaVal homegaVal1).ΓN N :=
      preimage_mono hG
    exact ⟨h₁ N ((le_max_left _ _).trans hN) G hG hGm hraw,
      h₂ N ((le_max_right _ _).trans hN) (Prod.swap ⁻¹' G) hswap (hGm.preimage measurable_swap)
        (radialOriginalPinTest_swap_same μ ν (radialLogDirection Log) G q ε N hraw)⟩
  obtain ⟨A,ρ,N₀,hA,hρ,hgain⟩ := hgain
  refine ⟨A,ρ,N₀,hA,hρ,?_⟩
  intro N hN G hG hGm hcap
  obtain ⟨B,hBm,hBmass,hBcap⟩ := hgain N hN G hG hGm
    ((radialLogBoxBorel_capEstimate_eq μ ν Log O' O (Fam.ΓN N) G Z P
      (hbox N) (hbox' N) (hbox'' N) hG q ε N).mpr hcap)
  refine ⟨B,hBm,hBmass,?_⟩
  intro p
  rw [← radialLogBoxBorel_pinTest_eq μ ν Log O' O (G\B) Z P
    (diff_subset.trans (hG.trans (hbox N))) (diff_subset.trans (hG.trans (hbox' N)))
    (fun p hp => hbox'' N p (hG hp.1))]
  exact hBcap p

end FrostmanCube
end
end Falconer
