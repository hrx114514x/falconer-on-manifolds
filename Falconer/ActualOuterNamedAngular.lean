import Falconer.ActualNamedShellGraphParameter
import Falconer.ActualOuterProfileGain
import Falconer.ActualNamedTerminal
import Falconer.ActualChargedClassFourier

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- One endpoint energy, evaluated on the actual same phase and
original cell, with its own independent angular variable. -/
def shellNamedEndpointEnergy (μ : Measure E) (X : Set E) (M : ℝ)
    (Φ : E×E→ℝ) (b : E×E→ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ w : sphere (0:E) 1, ‖nearShellTransform μ X M
    (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ (z.1.2,z.2))
    (fun z : (ℝ×sphere (0:E) 1)×E => b (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume : Measure E).toSphere

theorem shellNamedEndpointEnergy_measurable
    (μ : Measure E) [IsFiniteMeasure μ] (X : Set E) (M : ℝ)
    (Φ : E×E→ℝ) (hΦ : Measurable Φ) (b : E×E→ℂ) (hb : Measurable b) :
    Measurable (shellNamedEndpointEnergy μ X M Φ b) := by
  let U : (ℝ×sphere (0:E) 1)×E→ℝ := fun z=>z.1.1*Φ (z.1.2,z.2)
  let v : (ℝ×sphere (0:E) 1)×E→ℂ := fun z=>b (z.2,z.1.2)
  have hU : Measurable U := (measurable_fst.comp measurable_fst).mul
    (hΦ.comp ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have hv : Measurable v := hb.comp (measurable_snd.prodMk
    (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
  exact ((nearShellTransform_measurable μ X M U v hU hv).enorm.pow_const _).lintegral_prod_right

theorem shellNamedH_eq_endpoint_product (μ ν : Measure E) (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (d : ℕ) (P R : ℝ) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      ENNReal.ofReal ((R/P)^d/R)*
      ∫⁻ r, shellNamedEndpointEnergy μ X M₁ Φ₁ b₁ r*
        shellNamedEndpointEnergy ν Y M₂ Φ₂ b₂ r
        ∂(volume.withDensity (fun r=>ENNReal.ofReal (graphShellBump (r/R)))) := rfl

/-- Exact CS in physical radial frequency: the duplicated endpoint
states preserve the same original class, model mass, phase and mask. -/
theorem shellNamedH_mixed_sq_le
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (d : ℕ) (P R : ℝ) :
    (shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R)^2≤
      shellNamedH μ μ X X M₁ M₁ Φ₁ Φ₁ b₁ b₁ d P R*
      shellNamedH ν ν Y Y M₂ M₂ Φ₂ Φ₂ b₂ b₂ d P R := by
  simp only [shellNamedH_eq_endpoint_product]
  let m := volume.withDensity (fun r:ℝ=>ENNReal.ofReal (graphShellBump (r/R)))
  let f := shellNamedEndpointEnergy μ X M₁ Φ₁ b₁
  let g := shellNamedEndpointEnergy ν Y M₂ Φ₂ b₂
  let C := ENNReal.ofReal ((R/P)^d/R)
  have hf := shellNamedEndpointEnergy_measurable μ X M₁ Φ₁ hΦ₁ b₁ hb₁
  have hg := shellNamedEndpointEnergy_measurable ν Y M₂ Φ₂ hΦ₂ b₂ hb₂
  have ht := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
    (f:=f) (g:=g) hf.aemeasurable hg.aemeasurable
  have hs := ENNReal.rpow_le_rpow ht (by norm_num : 0≤(2:ℝ))
  simp only [Pi.mul_apply] at hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul,←ENNReal.rpow_mul] at hs
  have hhalf : (1/(2:ℝ))*2=1 := by norm_num
  simp only [hhalf,ENNReal.rpow_one] at hs
  have hp (x:ℝ≥0∞) : x^(2:ℝ)=x^(2:ℕ) := by
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast x 2
  simp only [hp] at hs
  change (C*(∫⁻ r,f r*g r ∂m))^2≤
    C*(∫⁻ r,f r*f r ∂m)*(C*(∫⁻ r,g r*g r ∂m))
  simp only [←pow_two]
  rw [mul_pow]
  exact (mul_le_mul_left' hs (C^2)).trans_eq (by rw [pow_two]; ac_rfl)

theorem shellNamedH_mixed_pow_bound
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (d : ℕ) (P R : ℝ) {Q u v : ℝ} (hQ : 1≤Q)
    (h₁ : shellNamedH μ μ X X M₁ M₁ Φ₁ Φ₁ b₁ b₁ d P R≤ENNReal.ofReal (Q^u))
    (h₂ : shellNamedH ν ν Y Y M₂ M₂ Φ₂ Φ₂ b₂ b₂ d P R≤ENNReal.ofReal (Q^v)) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R≤ENNReal.ofReal (Q^((u+v)/2)) := by
  have H := (shellNamedH_mixed_sq_le μ ν X Y M₁ M₂ Φ₁ Φ₂ hΦ₁ hΦ₂ b₁ b₂ hb₁ hb₂ d P R).trans
    (mul_le_mul' h₁ h₂)
  have hp : 0<Q := by linarith
  rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add hp] at H
  have hs := ENNReal.rpow_le_rpow H (by norm_num : 0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hs
  norm_num at hs
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : 0≤(1/2:ℝ)),
    ←Real.rpow_mul hp.le] at hs
  simpa only [div_eq_mul_inv,one_div,one_mul] using hs

/-- Actual outer two-class angular gain: once the literal duplicated
endpoint states have been paid by the descent and the original
A/B shell factor supplied, the mixed H is eliminated by Cauchy-Schwarz.
This is the per-class Fourier shell estimate, not the remaining
geometric proof of the A/B inputs or preparation. -/
theorem actual_outer_named_angular_gain
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (d : ℕ) (P R : ℝ)
    (A₁ A₂ : ℕ→ℝ) (l β e : ℝ) (h : ℕ) {c N : ℕ} (hcN : c≤N) (hl : 0≤l)
    (hpost : ∀ j,c≤j→j≤N→β-e≤A₁ j ∧ β-e≤A₂ j)
    (hcost : min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)≤β+e)
    {Q l₀ l₁ l₂ : ℝ} (hQ : 1≤Q)
    (h₁ : shellNamedH μ μ X X M₁ M₁ Φ₁ Φ₁ b₁ b₁ d P R≤
      ENNReal.ofReal (Q^(2*A₁ c-intervalPotential A₁ l h c N+l₁)))
    (h₂ : shellNamedH ν ν Y Y M₂ M₂ Φ₂ Φ₂ b₂ b₂ d P R≤
      ENNReal.ofReal (Q^(2*A₂ c-intervalPotential A₂ l h c N+l₂)))
    (T : ℝ≥0∞) (hT : T≤
      ENNReal.ofReal (Q^(-A₁ c-A₂ c+min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)+l₀))*
      shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R) :
    T≤ENNReal.ofReal (Q^(-β+3*e+l₀+(l₁+l₂)/2)) := by
  obtain ⟨hV₁,hV₂⟩ := actual_outer_profile_potentials A₁ A₂ l β e h hcN hl hpost
  have H := shellNamedH_mixed_pow_bound μ ν X Y M₁ M₂ Φ₁ Φ₂ hΦ₁ hΦ₂ b₁ b₂ hb₁ hb₂ d P R hQ h₁ h₂
  refine hT.trans ((mul_le_mul_left' H _).trans ?_)
  rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add (by linarith : 0<Q)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))

/-- Physical shell uniform gain, including all outer loss terms.
The rectangle count is not charged here: it is paid later in
the original charged class transfer, exactly once. -/
theorem actual_outer_named_shell_decay
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (d : ℕ) (P R : ℝ)
    (A₁ A₂ : ℕ→ℝ) (l β e : ℝ) (h : ℕ) {c N : ℕ} (hcN : c≤N) (hl : 0≤l)
    (hpost : ∀ j,c≤j→j≤N→β-e≤A₁ j ∧ β-e≤A₂ j)
    (hcost : min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)≤β+e)
    {Q l₀ l₁ l₂ : ℝ} (hQ : 1≤Q)
    (h₁ : shellNamedH μ μ X X M₁ M₁ Φ₁ Φ₁ b₁ b₁ d P R≤
      ENNReal.ofReal (Q^(2*A₁ c-intervalPotential A₁ l h c N+l₁)))
    (h₂ : shellNamedH ν ν Y Y M₂ M₂ Φ₂ Φ₂ b₂ b₂ d P R≤
      ENNReal.ofReal (Q^(2*A₂ c-intervalPotential A₂ l h c N+l₂)))
    (law : Measure ℝ) (hT :
      (∫⁻ r in Icc (Q/2) (2*Q), ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
      ENNReal.ofReal (Q^(-A₁ c-A₂ c+min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)+l₀))*
      shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R)
    (hβ : 0<β) (hsmall : 3*e+l₀+(l₁+l₂)/2≤β/2) :
    (∫⁻ r in Icc (Q/2) (2*Q), ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
      ENNReal.ofReal (Q^(-β/2)) := by
  have H := actual_outer_named_angular_gain μ ν X Y M₁ M₂ Φ₁ Φ₂ hΦ₁ hΦ₂ b₁ b₂ hb₁ hb₂ d P R
    A₁ A₂ l β e h hcN hl hpost hcost hQ h₁ h₂ _ hT
  exact H.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)))

end
end Falconer
