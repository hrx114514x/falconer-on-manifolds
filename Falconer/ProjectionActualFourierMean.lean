import Falconer.ProjectionSmoothingAssembly
import Falconer.GaussianSpatialEnergy
import Falconer.AnnularFourierTail

/-! Actual Fourier annular assembly at dimension at least half the
ambient dimension. Gaussian energy and unit-ball growth supply
the previously separate spatial energy and radial convolution inputs. -/
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace BigOperators
namespace Falconer
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω]

theorem projectionCarrier_actual_local_energy {S : ℝ} (hS : 0 ≤ S) :
    ∃ C ≥ (1:ℝ), ∀ (μ : Measure V) [IsProbabilityMeasure μ] {H B K : ℝ},
      1 ≤ B → B ≤ H → 1 ≤ K →
      (∀ x : V, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^S)) →
      (∫⁻ x in {x : V | ‖x‖ ≤ 4*B}, projectionCarrier μ x) ≤
        ENNReal.ofReal (C*K*B^((Module.finrank ℝ V:ℝ)-S)) := by
  obtain ⟨C,hC,h⟩ := spatialProjectionEnergy_frostman_ball (V:=V) hS
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro μ _ H B K hB hBH hK hF
  have h' := h μ hB hBH hK (by simp : μ univ ≤ 1) hF
  have he : {x : V | ‖x‖ ≤ 4*B} = closedBall (0:V) (4*B) := by
    ext x; simp [mem_closedBall,dist_zero_right]
  rw [he]
  exact h'.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith : 0 ≤ K)) (by positivity)))

theorem projectionCarrier_actual_annular_bound
    {S : ℝ} (hS : 0 ≤ S) (hd : (Module.finrank ℝ V:ℝ) ≤ 2*S) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (ν : Measure Ω) [IsFiniteMeasure ν]
      (μ : Measure V) [IsProbabilityMeasure μ] (v : Ω → V) (hv : Measurable v)
      (hu : ∀ ω, ‖v ω‖ = 1)
      {b B H K L rmin : ℝ} (hb : 1 ≤ b) (hBH : b ≤ H) (hB : B ≤ 2*b)
      (hK : 1 ≤ K) (hL : 1 ≤ L) (hν : ν univ ≤ 1) (hmin : rmin ≤ 4/b)
      (hsp : ∀ x : V, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^S))
      (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
        ν (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (L*r^S))
      (A : ℝ≥0∞)
      (hsm : ∀ z, projectionCarrier μ z ≤ A * ∫⁻ u,
        projectionSmoothingKernel (Module.finrank ℝ V+2) z u * projectionCarrier μ u),
      ∫⁻ x, projectionCarrier μ x ∂actualRadialShellLaw ν v b B ≤
        A*C*ENNReal.ofReal (K*L) := by
  obtain ⟨P,hP,henergy⟩ := projectionCarrier_actual_local_energy (V:=V) hS
  obtain ⟨Q,hQ,hconv⟩ := annular_actual_convolution_budget (volume : Measure V)
  let D : ℝ := 4*4^S
  have hD : 1 ≤ D := by
    have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4) hS
    dsimp [D]; linarith
  refine ⟨Q*ENNReal.ofReal (P*D),ENNReal.mul_lt_top hQ ENNReal.ofReal_lt_top,?_⟩
  intro ν _ μ _ v hv hu b B H K L rmin hb hBH hB hK hL hν hmin hsp hcap A hsm
  let ρ := actualRadialShellLaw ν v b B
  haveI : IsFiniteMeasure (volume.restrict (Ioc b B)) := ⟨by simp⟩
  haveI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hLK : 1 ≤ D*L := one_le_mul_of_one_le_of_one_le hD hL
  have hPK : 1 ≤ P*K := one_le_mul_of_one_le_of_one_le hP hK
  have hm := actualRadialShellLaw_mass_le ν v hv hν (by linarith : 0 ≤ b) hB
  have hs := actualRadialShellLaw_ae_support ν v hv hu (by linarith : 0 ≤ b) hB
  have hunit (y : V) : ρ (closedBall y 1) ≤ ENNReal.ofReal ((D*L)*b^(-S)) := by
    have h := actualRadialShellLaw_unit_ball ν v hv hu (B := B)
      (by linarith : 0 < b) hL hS hmin hν hcap y
    convert h using 2 <;> dsimp [D] <;> ring
  have he := henergy μ hb hBH hK hsp
  have h := hconv ρ (projectionCarrier μ) b (P*K) (D*L) S
    (projectionCarrier_measurable μ) (projectionCarrier_le_one μ)
    hb hPK hLK hd hm hs hunit he
  have hF := projectionSmoothing_tonelli ρ (projectionCarrier μ)
    (projectionCarrier_measurable μ) (Module.finrank ℝ V+2) A hsm
  apply hF.trans
  apply (mul_le_mul_left' h A).trans_eq
  rw [show P*K*(D*L) = (P*D)*(K*L) by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ P*D)]
  ac_rfl


/-- The complete truncated radial Fourier budget uses the actual
annulus at every depth and pays zero for an empty final interval. -/
theorem projectionCarrier_actual_truncated_bound
    {S : ℝ} (hS : 0 ≤ S) (hd : (Module.finrank ℝ V:ℝ) ≤ 2*S) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (ν : Measure Ω) [IsFiniteMeasure ν]
      (μ : Measure V) [IsProbabilityMeasure μ] (v : Ω → V) (hv : Measurable v)
      (hu : ∀ ω, ‖v ω‖ = 1)
      {H K L rmin J : ℝ} (hJ : 0 ≤ J) (hJH : J ≤ H)
      (hK : 1 ≤ K) (hL : 1 ≤ L) (hν : ν univ ≤ 1) (hmin : rmin*J ≤ 4)
      (hsp : ∀ x : V, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^S))
      (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
        ν (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (L*r^S))
      (A : ℝ≥0∞)
      (hsm : ∀ z, projectionCarrier μ z ≤ A * ∫⁻ u,
        projectionSmoothingKernel (Module.finrank ℝ V+2) z u * projectionCarrier μ u)
      (N : ℕ) (hN : J ≤ (2:ℝ)^N),
      ∫⁻ x, projectionCarrier μ x ∂actualRadialShellLaw ν v 0 J ≤
        ν univ + N*(A*C*ENNReal.ofReal (K*L)) := by
  obtain ⟨C,hC,hann⟩ := projectionCarrier_actual_annular_bound (V:=V) (Ω:=Ω) hS hd
  refine ⟨C,hC,?_⟩
  intro ν _ μ _ v hv hu H K L rmin J hJ hJH hK hL hν hmin hsp hcap A hsm N hN
  let g := fun p : Ω × ℝ => p.2 • v p.1
  have hg := actualRadialShellLaw_measurable_map v hv
  apply projection_truncated_energy_budget ν g hg (projectionCarrier μ)
    (projectionCarrier_le_one μ) N hJ hN _
  intro j hj
  change ∫⁻ x, projectionCarrier μ x ∂actualRadialShellLaw ν v
    (min ((2:ℝ)^j) J) (min (2^(j+1)) J) ≤ _
  rw [actualRadialShellLaw_truncated]
  by_cases hj' : (2:ℝ)^j ≤ J
  · rw [if_pos hj']
    have hb : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hm : rmin ≤ 4/(2:ℝ)^j := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^j)).mpr
      by_cases hr : 0 ≤ rmin
      · exact (mul_le_mul_of_nonneg_left hj' hr).trans hmin
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (by positivity : 0 ≤ (2:ℝ)^j)]
    apply hann ν μ v hv hu hb (hj'.trans hJH) _ hK hL hν hm hsp hcap A hsm
    exact (min_le_left _ _).trans_eq (by rw [pow_succ]; ring)
  · rw [if_neg hj', lintegral_zero_measure]
    exact zero_le _



/-- Actual directional Markov payment with both Fourier inputs reduced
to the single fixed-cutoff pointwise smoothing inequality. The finite
spatial Frostman scale is H and the chosen sinc bandwidth is h; we
require 2h ≤ H so no frequency shell uses a smaller spatial radius. -/
theorem projectionCarrier_actual_Markov
    {S : ℝ} (hS : 0 ≤ S) (hd : (Module.finrank ℝ V:ℝ) ≤ 2*S) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (ν : Measure Ω) [IsFiniteMeasure ν]
      (μ : Measure V) [IsProbabilityMeasure μ] (v : Ω → V) (hv : Measurable v)
      (hu : ∀ ω, ‖v ω‖ = 1)
      (c : Ω → ℝ) (hc : Measurable c) {a w h H K L rmin : ℝ}
      (ha : 0 < a) (hcn : ∀ ω, a ≤ |c ω|)
      (hh : 0 < h) (hw : h*(w/a) ≤ Real.pi/2) (hH : 2*h ≤ H)
      (hK : 1 ≤ K) (hL : 1 ≤ L) (hν : ν univ ≤ 1) (hmin : rmin*(2*h) ≤ 4)
      (hsp : ∀ x : V, ∀ r : ℝ, H⁻¹ ≤ r → r ≤ 1 →
        μ (closedBall x r) ≤ ENNReal.ofReal (K*r^S))
      (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
        ν (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (L*r^S))
      (A : ℝ≥0∞)
      (hsm : ∀ z, projectionCarrier μ z ≤ A * ∫⁻ u,
        projectionSmoothingKernel (Module.finrank ℝ V+2) z u * projectionCarrier μ u)
      (N : ℕ) (hN : 2*h ≤ (2:ℝ)^N) (T : ℝ≥0∞),
      ENNReal.ofReal ((2/Real.pi)^2) * T *
        ν {ω | T < (μ.prod μ) {p : V × V | |c ω*(⟪v ω,p.1⟫_ℝ-⟪v ω,p.2⟫_ℝ)| ≤ w}} ≤
      ENNReal.ofReal h⁻¹ * (ν univ + N*(A*C*ENNReal.ofReal (K*L))) := by
  obtain ⟨C,hC,hbudget⟩ := projectionCarrier_actual_truncated_bound (V:=V) (Ω:=Ω) hS hd
  refine ⟨C,hC,?_⟩
  intro ν _ μ _ v hv hu c hc a w h H K L rmin ha hcn hh hw hH hK hL hν hmin hsp hcap A hsm N hN T
  let u := fun p : Ω × V => ⟪v p.1,p.2⟫_ℝ
  let g := fun p : Ω × ℝ => p.2 • v p.1
  have hu' : Measurable u := projectionCarrier_direction_measurable v hv
  have hg : Measurable g := projectionCarrier_scaled_direction_measurable v hv
  have hi ω := projectionRealEnergy_intervalIntegrable μ (fun z => u (ω,z))
    (hu'.comp (measurable_const.prodMk measurable_id)) 0 (2*h)
  have hmean := projection_direction_mean_normalized ν μ u hu' c ha hcn hh hw hi
  have he : ∀ p, projectionCarrier μ (g p) =
      ENNReal.ofReal (projectionRealEnergy μ (fun z => u (p.1,z)) p.2) :=
    fun p => projectionCarrier_radial μ _ _
  simp_rw [← he] at hmean
  rw [← lintegral_map (projectionCarrier_measurable μ) hg] at hmean
  have hb := hbudget ν μ v hv hu (by positivity : 0 ≤ 2*h) hH hK hL hν hmin hsp hcap A hsm N hN
  have hpay := projection_bad_direction_payment ν μ u hu' c hc w T
  calc
    _ = ENNReal.ofReal ((2/Real.pi)^2) *
      (T * ν {ω | T < (μ.prod μ) {p : V × V | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w}}) :=
      by rw [mul_assoc]
    _ ≤ _ := (mul_le_mul_left' hpay _).trans (hmean.trans (mul_le_mul_left' hb _))


end
end Falconer
