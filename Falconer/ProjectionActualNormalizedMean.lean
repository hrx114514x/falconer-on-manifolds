import Mathlib.Data.Real.Pi.Bounds
import Falconer.ProjectionActualFourierMean
import Falconer.SchwartzMeasureSmoothing
import Falconer.FixedSpatialSmoothingCutoff

/-! The actual finite-scale projection test: the two spatial Fourier
hypotheses are discharged by the actual Gaussian identity and the
fixed Schwartz cutoff. Only finite-scale spatial Frostman and
prepared-direction cap control remain. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace BigOperators FourierTransform
namespace Falconer
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω]

/-- A uniform smoothing constant for every finite spatial measure
supported almost everywhere in one fixed normalized ball. -/
theorem projectionCarrier_fixed_ball_smoothing (R : ℝ) (hR : 0 < R) (m : ℕ) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (μ : Measure V) [IsFiniteMeasure μ],
      (∀ᵐ z ∂μ, ‖z‖ ≤ R) → ∀ v,
      projectionCarrier μ v ≤ A * ∫⁻ u, projectionSmoothingKernel m v u * projectionCarrier μ u := by
  obtain ⟨χ,hχ⟩ := exists_fixedSpatialSmoothingCutoff_radius (V:=V) R hR
  obtain ⟨C,hC,hdecay⟩ := fixedSpatialSmoothingCutoff_decay χ m
  obtain ⟨A,hA,h⟩ := spatialMeasureFourier_radian_smoothing_majorant χ m hC hdecay
  refine ⟨ENNReal.ofReal A,ENNReal.ofReal_lt_top,fun μ _ hs v => ?_⟩
  have hone : ∀ᵐ z ∂μ, χ z = 1 := hs.mono (fun z hz => hχ z hz)
  have h' := h μ hone v
  simp_rw [spatialMeasureFourier_normsq_real μ] at h'
  simpa [projectionCarrier,projectionRealEnergy,projectionSmoothingKernel,dist_eq_norm] using h'

/-- Uniform Markov payment for the actual covector projection, with a
fixed bounded support radius, finite-scale Frostman measure and
prepared angular law. Neither a spatial density nor an additional
Fourier energy/smoothing hypothesis occurs. The same original spatial
conditional probability is used in every event. -/
theorem projection_actual_normalized_Markov
    (R : ℝ) (hR : 0 < R) {S : ℝ} (hS : 0 ≤ S) (hd : (Module.finrank ℝ V:ℝ) ≤ 2*S) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (ν : Measure Ω) [IsFiniteMeasure ν]
      (μ : Measure V) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
      (v : Ω → V) (hv : Measurable v) (hu : ∀ ω, ‖v ω‖ = 1)
      (c : Ω → ℝ) (hc : Measurable c) {a w h H K L rmin : ℝ}
      (ha : 0 < a) (hcn : ∀ ω, a ≤ |c ω|)
      (hh : 0 < h) (hw : h*(w/a) ≤ Real.pi/2) (hH : 2*h ≤ H)
      (hK : 1 ≤ K) (hL : 1 ≤ L) (hν : ν univ ≤ 1) (hmin : rmin*(2*h) ≤ 4)
      (hsp : ∀ x : V, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^S))
      (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
        ν (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (L*r^S))
      (N : ℕ) (hN : 2*h ≤ (2:ℝ)^N) (T : ℝ≥0∞),
      ENNReal.ofReal ((2/Real.pi)^2) * T *
        ν {ω | T < (μ.prod μ) {p : V × V | |c ω*(⟪v ω,p.1⟫_ℝ-⟪v ω,p.2⟫_ℝ)| ≤ w}} ≤
      ENNReal.ofReal h⁻¹ * (ν univ + N*(C*ENNReal.ofReal (K*L))) := by
  obtain ⟨A,hA,hsm⟩ := projectionCarrier_fixed_ball_smoothing (V:=V) R hR (Module.finrank ℝ V+2)
  obtain ⟨C,hC,h⟩ := projectionCarrier_actual_Markov (V:=V) (Ω:=Ω) hS hd
  refine ⟨A*C,ENNReal.mul_lt_top hA hC,?_⟩
  intro ν _ μ _ hsupp v hv hu c hc a w h₀ H K L rmin ha hcn hh hw hH hK hL hν hmin hsp hcap N hN T
  exact h ν μ v hv hu c hc ha hcn hh hw hH hK hL hν hmin hsp hcap A (hsm μ hsupp) N hN T


/-- Choose a single positive bandwidth below the finite spatial
resolution and compatible with the projection tolerance, including
the exactly zero tolerance. No small-scale or varying direction law
is introduced. -/
theorem projection_choose_bandwidth {H a w : ℝ} (hH : 0 < H)
    (ha : 0 < a) (hw : 0 ≤ w) :
    let h := H/(2*(1+H*w/a))
    0 < h ∧ 2*h ≤ H ∧ h*(w/a) ≤ Real.pi/2 ∧
      h⁻¹ = 2/H + 2*w/a := by
  dsimp only
  let q := H*w/a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hd : 0 < 2*(1+q) := by positivity
  have h : 0 < H/(2*(1+q)) := div_pos hH hd
  change 0 < H/(2*(1+q)) ∧ 2*(H/(2*(1+q))) ≤ H ∧
    H/(2*(1+q))*(w/a) ≤ Real.pi/2 ∧ (H/(2*(1+q)))⁻¹ = 2/H + 2*w/a
  refine ⟨h,?_,?_,?_⟩
  · calc
      2*(H/(2*(1+q))) = (2*H)/(2*(1+q)) := by ring
      _ ≤ H := (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg hH.le hq])
  · have hp : H/(2*(1+q))*(w/a) ≤ 1/2 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).mpr
      have he : H*(w/a) = q := by dsimp [q]; ring
      rw [he]
      linarith
    exact hp.trans (show (1:ℝ)/2 ≤ Real.pi/2 from by linarith [Real.pi_gt_three])
  · dsimp [q]
    field_simp
    <;> ring

/-- Ready-to-use finite-resolution projection bad-direction estimate.
In the critical half-dimensional case the frequency sum has only the
number of dyadic levels as a loss; the tolerance penalty is precisely
the sum of inverse spatial resolution and the broadened tolerance. -/
theorem projection_actual_normalized_Markov_bandwidth
    (R : ℝ) (hR : 0 < R) {S : ℝ} (hS : 0 ≤ S) (hd : (Module.finrank ℝ V:ℝ) ≤ 2*S) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (ν : Measure Ω) [IsFiniteMeasure ν]
      (μ : Measure V) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
      (v : Ω → V) (hv : Measurable v) (hu : ∀ ω, ‖v ω‖ = 1)
      (c : Ω → ℝ) (hc : Measurable c) {a w H K L rmin : ℝ}
      (ha : 0 < a) (hcn : ∀ ω, a ≤ |c ω|)
      (hw : 0 ≤ w) (hH : 0 < H) (hrmin : 0 ≤ rmin)
      (hK : 1 ≤ K) (hL : 1 ≤ L) (hν : ν univ ≤ 1) (hmin : rmin*H ≤ 4)
      (hsp : ∀ x : V, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^S))
      (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
        ν (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (L*r^S))
      (N : ℕ) (hN : H ≤ (2:ℝ)^N) (T : ℝ≥0∞),
      ENNReal.ofReal ((2/Real.pi)^2) * T *
        ν {ω | T < (μ.prod μ) {p : V × V | |c ω*(⟪v ω,p.1⟫_ℝ-⟪v ω,p.2⟫_ℝ)| ≤ w}} ≤
      ENNReal.ofReal (2/H+2*w/a) * (ν univ + N*(C*ENNReal.ofReal (K*L))) := by
  obtain ⟨C,hC,h⟩ := projection_actual_normalized_Markov (V:=V) (Ω:=Ω) R hR hS hd
  refine ⟨C,hC,?_⟩
  intro ν _ μ _ hsupp v hv hu c hc a w H K L rmin ha hcn hw hH hrmin hK hL hν hmin hsp hcap N hN T
  obtain ⟨hh,hhH,hhw,hhInv⟩ := projection_choose_bandwidth hH ha hw
  have hmin' := (mul_le_mul_of_nonneg_left hhH hrmin).trans hmin
  have h' := h ν μ hsupp v hv hu c hc ha hcn hh hhw hhH hK hL hν hmin' hsp hcap N (hhH.trans hN) T
  rwa [hhInv] at h'


end
end Falconer
