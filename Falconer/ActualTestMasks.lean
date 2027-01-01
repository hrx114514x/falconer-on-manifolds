import Falconer.ActualDirectionBuffer
import Falconer.ActualDirectionMaskJets

/-! The actual parallel and projection test masks. Both retain their
fixed original spatial family and measure and the same test threshold. -/
open Set Metric MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E]

theorem actualParallelMask_jet_test
    {L : Type*} (s : Finset L) (B : DirectionSphere V → L → E) (a : L)
    {R σ J c K i : ℝ} (hR : 0 < R) (hc : 0 < c) (hJ : 0 < J) (hK : 0 ≤ K)
    (hsmall : 4*c*K*R^(50*σ) ≤ R^(500*σ)/J)
    (g l : ℕ) (T : ℝ≥0∞)
    (hdrift : ∀ u v : DirectionSphere V, ∀ x ∈ s,
      ‖(B u x-B u a)-(B v x-B v a)‖ ≤ K*(2:ℝ)^(-(g:ℝ))*dist v u)
    (x₀ x : DirectionSphere V) (j : ℕ)
    (hnz : iteratedFDeriv ℝ j (fixedVolumeDirectionMask
      {u | parallelTestCount s (fun k => {w | ‖B w k-B w a‖ ≤
        directionTestWidth R σ J i (g+l)}) u ≤ T}
      (div_pos hc (directionTestScale_pos R σ l)) x₀) (x:V) ≠ 0) :
    parallelTestCount s (fun k => {w | ‖B w k-B w a‖ ≤
      directionTestWidth R σ J (i+1) (g+l)}) x ≤ T := by
  let G := {u | parallelTestCount s (fun k => {w | ‖B w k-B w a‖ ≤
      directionTestWidth R σ J i (g+l)}) u ≤ T}
  let H := {u | parallelTestCount s (fun k => {w | ‖B w k-B w a‖ ≤
      directionTestWidth R σ J (i+1) (g+l)}) u ≤ T}
  apply fixedVolumeDirectionMask_jet_support_good G H
    (div_pos hc (directionTestScale_pos R σ l)) _ x₀ x j hnz
  intro v u hu huv
  change parallelTestCount s _ v ≤ T
  apply le_trans _ hu
  apply directionTest_parallelCount_le s (F := fun w k => B w k-B w a)
    (ε := K*(2:ℝ)^(-(g:ℝ))*(4*c/directionTestScale R σ l))
    (directionTest_drift_margin hR hc.le hK hJ hsmall g l i)
  intro k hk
  apply (hdrift u v k hk).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert huv.le using 1 <;> ring

theorem actualProjectionMask_jet_test
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X)
    (F : DirectionSphere V → X → E)
    {R σ J c K i : ℝ} (hR : 0 < R) (hc : 0 < c) (hJ : 0 < J) (hK : 0 ≤ K)
    (hsmall : 4*c*K*R^(50*σ) ≤ R^(500*σ)/J)
    (p l : ℕ) (T : ℝ≥0∞)
    (hdrift : ∀ u v : DirectionSphere V, ∀ z ∈ A,
      ‖F u z-F v z‖ ≤ K*(2:ℝ)^(-(p:ℝ))*dist v u)
    (x₀ x : DirectionSphere V) (j : ℕ)
    (hnz : iteratedFDeriv ℝ j (fixedVolumeDirectionMask
      {u | μ {z ∈ A | ‖F u z‖ ≤ directionTestWidth R σ J i (p+l)} ≤ T}
      (div_pos hc (directionTestScale_pos R σ l)) x₀) (x:V) ≠ 0) :
    μ {z ∈ A | ‖F x z‖ ≤ directionTestWidth R σ J (i+1) (p+l)} ≤ T := by
  let G := {u | μ {z ∈ A | ‖F u z‖ ≤ directionTestWidth R σ J i (p+l)} ≤ T}
  let H := {u | μ {z ∈ A | ‖F u z‖ ≤ directionTestWidth R σ J (i+1) (p+l)} ≤ T}
  apply fixedVolumeDirectionMask_jet_support_good G H
    (div_pos hc (directionTestScale_pos R σ l)) _ x₀ x j hnz
  intro v u hu huv
  change μ {z ∈ A | ‖F v z‖ ≤ directionTestWidth R σ J (i+1) (p+l)} ≤ T
  apply le_trans _ hu
  apply directionTest_pairMass_le μ F A
    (ε := K*(2:ℝ)^(-(p:ℝ))*(4*c/directionTestScale R σ l))
    (directionTest_drift_margin hR hc.le hK hJ hsmall p l i)
  intro k hk
  apply (hdrift u v k hk).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert huv.le using 1 <;> ring

end
end Falconer
