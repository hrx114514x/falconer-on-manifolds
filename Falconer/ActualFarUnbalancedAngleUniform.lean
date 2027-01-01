import Falconer.ActualFarUnbalancedCoefficient
import Falconer.ActualFarPolynomialKernel

open Set MeasureTheory Metric
open scoped BigOperators Interval
namespace Falconer
noncomputable section

/-- Actual unexpanded smaller angular law: Fubini first places its
true phase and mask in the held variable. The signed larger stationary
term then pays arbitrary radial decay, without differentiating the
smaller angular mask. -/
theorem far_stationary_unbalanced_angle_uniform
    (n k J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (phase : X → ℝ) (hphase : Measurable phase) (mask : X → ℂ) (hmask : Measurable mask)
      {V D d S B A sign : ℝ} {a : ℂ},
      0 < V → 0 < D → 2*d ≤ D → (∀ w, |phase w|≤d) →
      1 ≤ S → S^2 ≤ V*D → 0 ≤ B → ‖a‖ ≤ B*S^(k+k) →
      0 ≤ A → (∀ w, ‖mask w‖≤A) → (sign=1 ∨ sign = -1) →
      ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ)*farStationaryTerm n k V D sign t a *
        (∫ w, mask w * Complex.exp ((((V*phase w:ℝ):ℂ)*Complex.I)*(t:ℂ)) ∂μ)‖ ≤
        C*B*(V*D)^(-(n:ℝ)/2)*(1+V*D/2)^(-(J:ℤ))*A*(μ univ).toReal := by
  obtain ⟨C,hC,HC⟩ := far_stationary_unbalanced_coefficient n k J
  refine ⟨C,hC,?_⟩
  intro X _ μ _ phase hphase mask hmask V D d S B A sign a hV hD hd hp hS hf hB ha hA hm hs
  let ρ := (volume : Measure ℝ).restrict (Ioc (1/4:ℝ) 4)
  let f := fun t : ℝ => (graphShellBump t:ℂ)*farStationaryTerm n k V D sign t a
  let g := fun w : X => fun t : ℝ => Complex.exp ((((V*phase w:ℝ):ℂ)*Complex.I)*(t:ℂ))
  let F := fun w : X => fun t : ℝ => f t * (mask w*g w t)
  haveI : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  have hfn : ContinuousOn f (Icc (1/4:ℝ) 4) :=
    (Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul
      (farStationaryTerm_continuousOn n k V D sign a hV hD)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (1/4:ℝ)) (b := 4)).exists_bound_of_continuousOn hfn
  have hM0 : 0≤M := (norm_nonneg _).trans (hM (1:ℝ) (by constructor <;> norm_num))
  have hgNorm (w : X) (t : ℝ) : ‖g w t‖=1 := by
    dsimp [g]
    rw [mul_right_comm ((V*phase w:ℝ):ℂ) Complex.I (t:ℂ),← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have hmb : Measurable (fun p : X×ℝ => (graphShellBump p.2 : ℝ)) :=
    graphShellBump.continuous.measurable.comp measurable_snd
  have hFm : Measurable (fun p : X×ℝ => F p.1 p.2) := by
    dsimp [F,f,g,farStationaryTerm]
    fun_prop
  have hAE : ∀ᵐ p ∂μ.prod ρ, p.2∈Icc (1/4:ℝ) 4 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
    exact Filter.Eventually.of_forall fun _ =>
      (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun _ ht => ⟨ht.1.le,ht.2⟩
  have hIntegrable : Integrable (fun p : X×ℝ => F p.1 p.2) (μ.prod ρ) := by
    have hb : ∀ᵐ p ∂(μ.prod ρ).restrict univ, ‖F p.1 p.2‖≤M*A := by
      rw [Measure.restrict_univ]
      filter_upwards [hAE] with p hp'
      change ‖f p.2 * (mask p.1 * g p.1 p.2)‖≤_
      have hi : ‖mask p.1 * g p.1 p.2‖=‖mask p.1‖ := by
        rw [norm_mul,hgNorm,mul_one]
      rw [norm_mul,hi]
      exact mul_le_mul (hM p.2 hp') (hm p.1) (norm_nonneg _) hM0
    have H : IntegrableOn (fun p : X×ℝ => F p.1 p.2) univ (μ.prod ρ) :=
      Measure.integrableOn_of_bounded (measure_ne_top _ _) hFm.aestronglyMeasurable hb
    exact integrableOn_univ.mp H
  have he : (∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ)*farStationaryTerm n k V D sign t a *
        (∫ w, mask w * Complex.exp ((((V*phase w:ℝ):ℂ)*Complex.I)*(t:ℂ)) ∂μ)) =
      ∫ w, mask w * (∫ t in (1/4:ℝ)..4, f t*g w t) ∂μ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    change (∫ t, f t * (∫ w, mask w*g w t ∂μ) ∂ρ) = _
    simp_rw [← integral_const_mul]
    have heq : (∫ t, ∫ w, F w t ∂μ ∂ρ) = ∫ w, ∫ t, F w t ∂ρ ∂μ :=
      (integral_integral_swap (f:=F) hIntegrable).symm
    change _ = _
    rw [show (fun t => ∫ w, f t * (mask w*g w t) ∂μ) =
        (fun t => ∫ w, F w t ∂μ) by rfl, heq]
    apply integral_congr_ae
    filter_upwards [] with w
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [F]
    ring
  rw [he]
  let M₀ := C*B*(V*D)^(-(n:ℝ)/2)*(1+V*D/2)^(-(J:ℤ))
  have hM₀ : 0≤M₀ := by dsimp [M₀]; positivity
  calc
    _ ≤ ∫ w, ‖mask w * (∫ t in (1/4:ℝ)..4, f t*g w t)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _w, M₀*A ∂μ := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with w; positivity
      · exact integrable_const _
      · filter_upwards [] with w
        rw [norm_mul]
        have H := HC (p:=phase w) hV hD hd (hp w) hS hf hB ha hs
        change ‖∫ t in (1/4:ℝ)..4, f t*g w t‖≤M₀ at H
        calc
          _ ≤ A*M₀ := mul_le_mul (hm w) H (norm_nonneg _) hA
          _ = _ := by ring
    _ = _ := by rw [integral_const,smul_eq_mul]; dsimp [M₀,Measure.real]; ring
end
end Falconer
