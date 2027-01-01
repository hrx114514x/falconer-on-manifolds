import Falconer.ActualFarRemainder
import Falconer.ActualFarPolynomialKernel
import Falconer.ActualIntrinsicFarShellPolynomial

open Set MeasureTheory Metric Filter
open scoped BigOperators ContDiff Interval
namespace Falconer
noncomputable section

/-- A genuine angular integral with fixed measurable mask and phase
is continuous in the real physical frequency and bounded by the
original angular mass. -/
theorem far_angular_integral_continuous
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (phase : X → ℝ) (hp : Measurable phase) (a : X → ℂ) (ha : Measurable a)
    (A : ℝ) (hA : ∀ x, ‖a x‖≤A) :
    Continuous (fun r : ℝ => ∫ w, realPhaseExp r (phase w)*a w ∂μ) ∧
      ∀ r, ‖∫ w, realPhaseExp r (phase w)*a w ∂μ‖≤A*(μ univ).toReal := by
  constructor
  · apply continuous_of_dominated (bound := fun _ : X => A)
    · intro r
      apply Measurable.aestronglyMeasurable
      unfold realPhaseExp
      fun_prop
    · intro r
      filter_upwards [] with w
      rw [norm_mul,norm_realPhaseExp,one_mul]
      exact hA w
    · exact integrable_const _
    · filter_upwards [] with w
      unfold realPhaseExp
      fun_prop
  · intro r
    have H := norm_integral_le_of_norm_le_const (μ := μ) (C := A)
      (f := fun w => realPhaseExp r (phase w)*a w) (Filter.Eventually.of_forall fun w => by
        rw [norm_mul,norm_realPhaseExp,one_mul]; exact hA w)
    simpa [Measure.real,mul_comm] using H

/-- Both actual angular integrals replaced by their genuine finite
stationary sums on the whole radial shell. The bound is the original
distance collision term plus the controlled absolute remainder,
including that remainder before any nested support tests. -/
theorem far_comparable_radial_original_angular
    {I₁ I₂ X Y : Type*} [Fintype I₁] [Fintype I₂] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p₁ : X → ℝ) (p₂ : Y → ℝ) (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (b₁ : X → ℂ) (b₂ : Y → ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (n : ℕ) (k : I₁ → ℕ) (l : I₂ → ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {V P c D₁ D₂ S B₁ B₂ A₁ A₂ E₁ E₂ : ℝ}
      (sign₁ : I₁ → ℝ) (sign₂ : I₂ → ℝ) (a₁ : I₁ → ℂ) (a₂ : I₂ → ℂ),
      0 < V → 0 < P → 0 < c → c/P ≤ D₁ → c/P ≤ D₂ →
      1 ≤ S → S^2 ≤ V*D₁ → S^2 ≤ V*D₂ → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ i, ‖a₁ i‖≤B₁*S^(k i+k i)) → (∀ i, ‖a₂ i‖≤B₂*S^(l i+l i)) →
      (∀ i, sign₁ i=1 ∨ sign₁ i= -1) → (∀ i, sign₂ i=1 ∨ sign₂ i= -1) →
      0≤A₁ → 0≤A₂ → 0≤E₁ → 0≤E₂ →
      (∀ w, ‖b₁ w‖≤A₁) → (∀ w, ‖b₂ w‖≤A₂) →
      let F₁ := fun t : ℝ => ∫ w, realPhaseExp (V*t) (p₁ w)*b₁ w ∂μ
      let F₂ := fun t : ℝ => ∫ w, realPhaseExp (V*t) (p₂ w)*b₂ w ∂ν
      let P₁ := fun t : ℝ => ∑ i, farStationaryTerm n (k i) V D₁ (sign₁ i) t (a₁ i)
      let P₂ := fun t : ℝ => ∑ i, farStationaryTerm n (l i) V D₂ (sign₂ i) t (a₂ i)
      (∀ t∈Icc (1/4:ℝ) 4, ‖F₁ t-P₁ t‖≤E₁) →
      (∀ t∈Icc (1/4:ℝ) 4, ‖F₂ t-P₂ t‖≤E₂) →
      ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ)*F₁ t*F₂ t‖ ≤
      C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ))) * TranslatedBinCollision.collisionKernel V⁻¹ (D₁,D₂) +
        (15/4)*(E₁*(A₂*(ν univ).toReal)+(A₁*(μ univ).toReal+E₁)*E₂) := by
  obtain ⟨C,hC,HC⟩ := far_stationary_polynomial_pair n k l
  refine ⟨C,hC,?_⟩
  intro V P c D₁ D₂ S B₁ B₂ A₁ A₂ E₁ E₂ s₁ s₂ a₁ a₂ hV hP hc hD₁ hD₂
    hS hfreq₁ hfreq₂ hB₁ hB₂ ha₁ ha₂ hs₁ hs₂ hA₁ hA₂ hE₁ hE₂ hmask₁ hmask₂
  dsimp only
  intro hErr₁ hErr₂
  let F₁ := fun t : ℝ => ∫ w, realPhaseExp (V*t) (p₁ w)*b₁ w ∂μ
  let F₂ := fun t : ℝ => ∫ w, realPhaseExp (V*t) (p₂ w)*b₂ w ∂ν
  let P₁ := fun t : ℝ => ∑ i, farStationaryTerm n (k i) V D₁ (s₁ i) t (a₁ i)
  let P₂ := fun t : ℝ => ∑ i, farStationaryTerm n (l i) V D₂ (s₂ i) t (a₂ i)
  let M₁ := A₁*(μ univ).toReal
  let M₂ := A₂*(ν univ).toReal
  have hM₁ : 0≤M₁ := by dsimp [M₁]; positivity
  have hf₁ := far_angular_integral_continuous μ p₁ hp₁ b₁ hb₁ A₁ hmask₁
  have hf₂ := far_angular_integral_continuous ν p₂ hp₂ b₂ hb₂ A₂ hmask₂
  have hcont₁ : Continuous F₁ := hf₁.1.comp (continuous_const.mul continuous_id)
  have hcont₂ : Continuous F₂ := hf₂.1.comp (continuous_const.mul continuous_id)
  have hcontP₁ : ContinuousOn P₁ (Icc (1/4:ℝ) 4) :=
    continuousOn_finset_sum Finset.univ fun i _ => farStationaryTerm_continuousOn n (k i) V D₁ (s₁ i) (a₁ i) hV ((div_pos hc hP).trans_le hD₁)
  have hcontP₂ : ContinuousOn P₂ (Icc (1/4:ℝ) 4) :=
    continuousOn_finset_sum Finset.univ fun i _ => farStationaryTerm_continuousOn n (l i) V D₂ (s₂ i) (a₂ i) hV ((div_pos hc hP).trans_le hD₂)
  let f := fun t => (graphShellBump t:ℂ)*F₁ t*F₂ t
  let g := fun t => (graphShellBump t:ℂ)*P₁ t*P₂ t
  have hfc : ContinuousOn f (Icc (1/4:ℝ) 4) :=
    ((Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul hcont₁.continuousOn).mul hcont₂.continuousOn
  have hgc : ContinuousOn g (Icc (1/4:ℝ) 4) :=
    ((Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul hcontP₁).mul hcontP₂
  rw [← uIcc_of_le (by norm_num : (1/4:ℝ)≤4)] at hfc hgc
  have H := far_radial_pair_remainder F₁ F₂ P₁ P₂ hM₁ hE₁
    (fun t _ => hf₁.2 (V*t)) (fun t _ => hf₂.2 (V*t)) hErr₁ hErr₂
  have hfg : (∫ t in (1/4:ℝ)..4, f t) - (∫ t in (1/4:ℝ)..4, g t) =
      ∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ)*(F₁ t*F₂ t-P₁ t*P₂ t) := by
    rw [← intervalIntegral.integral_sub hfc.intervalIntegrable hgc.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [f,g]
    ring
  have hg := HC s₁ s₂ a₁ a₂ hV hP hc hD₁ hD₂ hS hfreq₁ hfreq₂ hB₁ hB₂ ha₁ ha₂ hs₁ hs₂
  change ‖∫ t in (1/4:ℝ)..4, f t‖≤_
  have he : (∫ t in (1/4:ℝ)..4, f t) =
      (∫ t in (1/4:ℝ)..4, g t) + ((∫ t in (1/4:ℝ)..4, f t)-(∫ t in (1/4:ℝ)..4, g t)) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hg (by rw [hfg]; exact H))

end
end Falconer
