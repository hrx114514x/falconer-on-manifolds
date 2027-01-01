import Falconer.ShellScales
import Mathlib

/-! Exact physical normalization and shell integration of a uniformly
contracting inverse error. The endpoint measure is the genuine finite product;
no derivative or smoothness of the endpoint mask is used here. -/

open MeasureTheory Set
namespace Falconer
noncomputable section

theorem physical_distance_prefactor {P r D : ℝ} (hP : 0 < P) (hr : 0 < r)
    (hD : 0 < D) (n : ℕ) :
    (P*D)^(-(n:ℝ)/2) * (r*D)^((n:ℝ)/2) =
      (r/P)^((n:ℝ)/2) := by
  have hPD : 0 < P*D := mul_pos hP hD
  rw [show -(n:ℝ)/2 = -((n:ℝ)/2) by ring, Real.rpow_neg hPD.le,
    Real.mul_rpow hP.le hD.le, Real.mul_rpow hr.le hD.le, Real.div_rpow hr.le hP.le]
  field_simp [(Real.rpow_pos_of_pos hP _).ne', (Real.rpow_pos_of_pos hD _).ne']
  <;> ring

theorem physical_inverse_frequency_split {P r D : ℝ}
    (hP : 0 < P) (hr : 0 < r) (hD : 0 < D) (j : ℕ) :
    ((r*D)⁻¹)^j = ((r/P)⁻¹)^j * ((P*D)⁻¹)^j := by
  rw [← mul_pow]
  congr 1
  field_simp [hP.ne',hr.ne',hD.ne']
  <;> ring

theorem physical_radial_weight_identity {P V : ℝ} (hP : 0 < P) (hV : 0 < V)
    (r : ℝ) (n : ℕ) :
    P⁻¹ * (r/P)^n = (V/P)^(n+1) / V * (r/V)^n := by
  rw [pow_succ, div_pow, div_pow, div_pow]
  field_simp [hP.ne',hV.ne']
  <;> ring

/-- With P = 2^a, V = 2^v, this is the precise factor
2^(d(v-a)) / 2^v, with d = n+1. No approximation occurs before
the factor (r/V)^n is bounded by 2^n. -/
theorem physical_radial_weight_shell_le {P V r Ψ : ℝ}
    (hP : 0 < P) (hV : 0 < V) (hr0 : 0 ≤ r) (hr : r ≤ 2*V)
    (hΨ : 1 ≤ Ψ) (n : ℕ) :
    P⁻¹ * (r/P)^n ≤ 2^n * ((V/P)^(n+1) / V) * Ψ := by
  rw [physical_radial_weight_identity hP hV]
  have hrr : r/V ≤ 2 := (div_le_iff₀ hV).mpr hr
  have hh : (r/V)^n ≤ (2:ℝ)^n := pow_le_pow_left₀ (div_nonneg hr0 hV.le) hrr n
  calc
    _ ≤ (V/P)^(n+1) / V * 2^n := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 2^n * ((V/P)^(n+1) / V) := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hΨ

theorem physical_dyadic_radial_weight (a v n : ℕ) (r : ℝ) :
    ((2:ℝ)^a)⁻¹ * (r/2^a)^n =
      (2:ℝ)^(((n+1:ℕ):ℝ)*((v:ℝ)-(a:ℝ))) / 2^v * (r/2^v)^n := by
  rw [physical_radial_weight_identity (P := (2:ℝ)^a) (V := (2:ℝ)^v)
    (by positivity) (by positivity)]
  have he : ((2:ℝ)^v / 2^a)^(n+1) =
      (2:ℝ)^(((n+1:ℕ):ℝ)*((v:ℝ)-(a:ℝ))) := by
    rw [← Real.rpow_natCast (2:ℝ) v, ← Real.rpow_natCast (2:ℝ) a,
      ← Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  rw [he]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem shellEndpoint_product_mass (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] :
    (μ.prod ν).real univ = μ.real univ * ν.real univ := by
  rw [Measure.real, ← univ_prod_univ, Measure.prod_prod]
  simp only [Measure.real, ENNReal.toReal_mul]

theorem shellEndpoint_inverse_error_le (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : X × Y → ℂ)
    {C ε M₁ M₂ : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hE : ∀ᵐ z ∂μ.prod ν, ‖E z‖ ≤ C*ε) :
    ‖(∫ z, E z ∂μ.prod ν) / ((M₁*M₂:ℝ):ℂ)‖ ≤
      C*ε*(μ.real univ/M₁)*(ν.real univ/M₂) := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hM₁ hM₂)]
  calc
    _ ≤ (C*ε*(μ.prod ν).real univ)/(M₁*M₂) :=
      div_le_div_of_nonneg_right (norm_integral_le_of_norm_le_const hE) (by positivity)
    _ = _ := by rw [shellEndpoint_product_mass]; ring

/-- Integrating the squared uniform error over a finite radial measure,
including any measured shell cutoff, costs its mass exactly once. -/
theorem shellRadial_integrated_error (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : ℝ → X × Y → ℂ) {C ε M₁ M₂ : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hE : ∀ᵐ r ∂ρ, ∀ᵐ z ∂μ.prod ν, ‖E r z‖ ≤ C*ε) :
    (∫ r, ‖(∫ z, E r z ∂μ.prod ν) / ((M₁*M₂:ℝ):ℂ)‖^2 ∂ρ) ≤
      ρ.real univ * (C*ε*(μ.real univ/M₁)*(ν.real univ/M₂))^2 := by
  let B := C*ε*(μ.real univ/M₁)*(ν.real univ/M₂)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hh : (∫ r, ‖(∫ z, E r z ∂μ.prod ν) / ((M₁*M₂:ℝ):ℂ)‖^2 ∂ρ) ≤
      ∫ _ : ℝ, B^2 ∂ρ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (integrable_const _)
    filter_upwards [hE] with r hr
    exact pow_le_pow_left₀ (norm_nonneg _) (shellEndpoint_inverse_error_le μ ν _ hC hε hM₁ hM₂ hr) _
  rw [integral_const] at hh
  simpa [B,smul_eq_mul] using hh

/-- All polynomial losses (model normalized endpoint masses, shell length
and 2^-a scaling) are absorbed after squaring the pointwise inverse error.
The parameter K bounds the jet loss and P bounds the combined squared
mass and radial loss. J can be increased after prescribing T. -/
theorem shellRadial_inverse_power_gain {R q δ K P T A C W M₁ M₂ scale : ℝ}
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : ℝ → X × Y → ℂ) (J n : ℕ)
    (hR : 1 ≤ R) (hq : 0 ≤ q) (hcontract : q ≤ R^(-δ))
    (hbudget : K+(P+T)/2 ≤ δ*(J:ℝ))
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hW : W^(n+2) ≤ R^K) (hscale : 0 ≤ scale)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hLoss : scale*ρ.real univ*((μ.real univ/M₁)*(ν.real univ/M₂))^2 ≤ R^P)
    (hE : ∀ᵐ r ∂ρ, ∀ᵐ z ∂μ.prod ν, ‖E r z‖ ≤ C*A*q^J*W^(n+2)) :
    scale * (∫ r, ‖(∫ z, E r z ∂μ.prod ν) / ((M₁*M₂:ℝ):ℂ)‖^2 ∂ρ) ≤
      (C*A)^2 * R^(-T) := by
  have hdecay : C*A*q^J*W^(n+2) ≤ C*A*R^(-(P+T)/2) := by
    calc
      _ ≤ C*A*q^J*R^K := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = C*A*(q^J*R^K) := by ring
      _ ≤ C*A*R^(-((P+T)/2)) := mul_le_mul_of_nonneg_left
        (shell_remainder_absorbs_polynomial hR hq hcontract J hbudget) (by positivity)
      _ = _ := by congr 1; ring
  have hh : ∀ᵐ r ∂ρ, ∀ᵐ z ∂μ.prod ν, ‖E r z‖ ≤ (C*A)*R^(-(P+T)/2) :=
    hE.mono (fun _ hr => hr.mono (fun _ hz => hz.trans hdecay))
  have hI := shellRadial_integrated_error ρ μ ν E (mul_nonneg hC hA)
    (Real.rpow_nonneg (by linarith) _) hM₁ hM₂ hh
  refine (mul_le_mul_of_nonneg_left hI hscale).trans ?_
  calc
    _ = (C*A)^2 * (R^(-(P+T)/2))^2 *
      (scale*ρ.real univ*((μ.real univ/M₁)*(ν.real univ/M₂))^2) := by ring
    _ ≤ (C*A)^2 * (R^(-(P+T)/2))^2 * R^P :=
      mul_le_mul_of_nonneg_left hLoss (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ R)]
      rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < R)]
      congr 2
      push_cast
      ring

/-- The exact radial length of the physical dyadic shell. -/
theorem physical_shell_volume {V : ℝ} (hV : 0 < V) :
    (volume.restrict (Icc (V/2) (2*V))).real univ = (3/2:ℝ)*V := by
  rw [measureReal_restrict_apply_univ,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring

/-- A model mass bound and the explicit physical shell length give a
squared-loss estimate. The scale 2^-a is at most one, and 2^v ≤ R. -/
theorem physical_shell_mass_loss {R V P m₁ m₂ scale : ℝ}
    (hR : 1 ≤ R) (hV : 0 < V) (hVR : V ≤ R)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hscale : 0 ≤ scale) (hs : scale ≤ 1)
    (hm : (m₁*m₂)^2 ≤ R^P) :
    scale * (volume.restrict (Icc (V/2) (2*V))).real univ * (m₁*m₂)^2 ≤
      (3/2:ℝ)*R^(P+1) := by
  rw [physical_shell_volume hV]
  calc
    _ ≤ 1 * ((3/2:ℝ)*R) * R^P := by gcongr
    _ = _ := by rw [Real.rpow_add (by linarith : 0 < R), Real.rpow_one]; ring

/-- The shell-length and mass estimate can spend one additional positive
power of R to absorb the numerical constant when R≥2. This is the
hypothesis needed by the arbitrary remainder-gain theorem. -/
theorem physical_shell_mass_loss_power {R V P m₁ m₂ scale : ℝ}
    (hR : 2 ≤ R) (hV : 0 < V) (hVR : V ≤ R)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hscale : 0 ≤ scale) (hs : scale ≤ 1)
    (hm : (m₁*m₂)^2 ≤ R^P) :
    scale * (volume.restrict (Icc (V/2) (2*V))).real univ * (m₁*m₂)^2 ≤ R^(P+2) := by
  refine (physical_shell_mass_loss (by linarith) hV hVR hm₁ hm₂ hscale hs hm).trans ?_
  calc
    _ ≤ R * R^(P+1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = R^(P+1)*R^(1:ℝ) := by rw [Real.rpow_one]; ring
    _ = R^((P+1)+1) := (Real.rpow_add (by linarith : 0 < R) _ _).symm
    _ = _ := by congr 1; ring

/-- Actual dyadic shell remainder after normalized product endpoint
integration and radial L². Only the polynomial growth of the normalized
cell masses and shell scales is required, not an assumed L² estimate. -/
theorem physical_dyadic_inverse_error_gain {R q δ K P T A C W M₁ M₂ : ℝ}
    (a v : ℕ) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : ℝ → X × Y → ℂ) (J n : ℕ)
    (hR : 2 ≤ R) (hvR : (2:ℝ)^v ≤ R)
    (hq : 0 ≤ q) (hcontract : q ≤ R^(-δ))
    (hbudget : K+(P+2+T)/2 ≤ δ*(J:ℝ))
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hW : W^(n+2) ≤ R^K)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hLoss : ((μ.real univ/M₁)*(ν.real univ/M₂))^2 ≤ R^P)
    (hE : ∀ᵐ r ∂volume.restrict (Icc ((2:ℝ)^v/2) (2*2^v)),
      ∀ᵐ z ∂μ.prod ν, ‖E r z‖ ≤ C*A*q^J*W^(n+2)) :
    ((2:ℝ)^a)⁻¹ *
      (∫ r in Icc ((2:ℝ)^v/2) (2*2^v),
        ‖(∫ z, E r z ∂μ.prod ν) / ((M₁*M₂:ℝ):ℂ)‖^2) ≤
      (C*A)^2 * R^(-T) := by
  have hs : ((2:ℝ)^a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hL := physical_shell_mass_loss_power hR (by positivity : 0 < (2:ℝ)^v)
    hvR (by positivity : 0 ≤ μ.real univ/M₁) (by positivity : 0 ≤ ν.real univ/M₂)
    (by positivity : 0 ≤ ((2:ℝ)^a)⁻¹) hs hLoss
  exact shellRadial_inverse_power_gain
    (volume.restrict (Icc ((2:ℝ)^v/2) (2*2^v))) μ ν E J n
    (by linarith) hq hcontract hbudget hA hC hW (by positivity) hM₁ hM₂ hL hE

/-- Restore the actual normalized-distance factor on the residual after
extracting the positive stationary phase. A fixed lower bound on the
separated ratio controls its cost, regardless of the complex mask
or the phase (provided their modulus bounds hold). -/
theorem physical_inverse_residual_bound {P D c ε : ℝ}
    (hc : 0 < c) (hD : c ≤ P*D) (n : ℕ) (phas mask E : ℂ)
    (hphas : ‖phas‖ = 1) (hmask : ‖mask‖ ≤ 1) (hE : ‖E‖ ≤ ε) :
    ‖(((P*D)^(-(n:ℝ)/2):ℝ):ℂ) * phas * mask * E‖ ≤
      c^(-(n:ℝ)/2)*ε := by
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _),hphas,mul_one]
  have hd := Real.rpow_le_rpow_of_nonpos hc hD (show -(n:ℝ)/2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr : 0 ≤ (P*D)^(-(n:ℝ)/2) := Real.rpow_nonneg (by linarith) _
  calc
    _ ≤ ((P*D)^(-(n:ℝ)/2)*1)*ε :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmask hr) hE (norm_nonneg _) (mul_nonneg hr zero_le_one)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hd ((norm_nonneg _).trans hE)

/-- Pass the physical radial shell weight to the manuscript's independent
angle energy on the full radial line. The smooth nonnegative shell cutoff
is required to majorize one on the physical shell. -/
theorem physical_shell_energy_weight {P V : ℝ} (hP : 0 < P) (hV : 0 < V)
    (n : ℕ) (Ψ f : ℝ → ℝ)
    (hΨ : ∀ r, 0 ≤ Ψ r) (hf : ∀ r, 0 ≤ f r)
    (hΨone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    (hi : Integrable (fun r => Ψ (r/V)*f r) volume) :
    (∫ r in Icc (V/2) (2*V), (P⁻¹*(r/P)^n)*f r) ≤
      2^n * ((V/P)^(n+1)/V) * ∫ r : ℝ, Ψ (r/V)*f r := by
  let c := 2^n * ((V/P)^(n+1)/V)
  let ρ := volume.restrict (Icc (V/2) (2*V))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF : Integrable (fun r => c*(Ψ (r/V)*f r)) volume := hi.const_mul c
  have hshell : (∫ r : ℝ, (P⁻¹*(r/P)^n)*f r ∂ρ) ≤
      ∫ r : ℝ, c*(Ψ (r/V)*f r) ∂ρ := by
    refine integral_mono_of_nonneg (f := fun r : ℝ => (P⁻¹*(r/P)^n)*f r)
      (g := fun r : ℝ => c*(Ψ (r/V)*f r)) ?_ hF.integrableOn ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      change 0 ≤ (P⁻¹*(r/P)^n)*f r
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hP.le)
        (pow_nonneg (div_nonneg hr0 hP.le) _)) (hf r)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
      change (P⁻¹*(r/P)^n)*f r ≤ c*(Ψ (r/V)*f r)
      have hrΨ : r/V ∈ Icc (1/2:ℝ) 2 :=
        ⟨(le_div_iff₀ hV).mpr (by linarith [hr.1]),(div_le_iff₀ hV).mpr hr.2⟩
      calc
        _ ≤ (c*Ψ (r/V))*f r := mul_le_mul_of_nonneg_right
          (physical_radial_weight_shell_le hP hV (by linarith [hr.1]) hr.2 (hΨone _ hrΨ) n) (hf r)
        _ = _ := by ring
  refine hshell.trans ?_
  have hm := integral_mono_measure (Measure.restrict_le_self (s := Icc (V/2) (2*V)) (μ := volume))
    (Filter.Eventually.of_forall (fun r => mul_nonneg hc (mul_nonneg (hΨ _) (hf _)))) hF
  exact hm.trans_eq (integral_const_mul c (fun r : ℝ => Ψ (r/V)*f r))

end
end Falconer
