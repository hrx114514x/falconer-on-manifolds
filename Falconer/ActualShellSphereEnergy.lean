import Falconer.GnomonicMeasure
import Falconer.ActualShellGlobalPhysical

open Set MeasureTheory Metric Filter
open scoped ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def shellGnomonicEnergyCost (d : ℕ) (M : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (1+M^2))^d)

/-- Fixed chart radius pays one fixed Jacobian cost against the full
sphere energy. The sphere measure is the genuine ambient angular
measure, not an auxiliary chart-dependent measure. -/
theorem shell_gnomonic_lintegral_le_sphere
    (e : E) (T : V→ₗᵢ[ℝ] E) (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    {M : ℝ} (hM : 0≤M)
    (f : sphere (0:E) 1→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in closedBall (0:V) M, f (gnomonicSphereChart e T he ho z)) ≤
      shellGnomonicEnergyCost (Module.finrank ℝ E) M *
      ∫⁻ w, f w ∂(volume : Measure E).toSphere := by
  let γ := gnomonicSphereChart e T he ho
  let c := shellGnomonicEnergyCost (Module.finrank ℝ E) M
  let w (z : V) := ENNReal.ofReal ((Real.sqrt (1+‖z‖^2))⁻¹^Module.finrank ℝ E)
  let σ := (volume : Measure V).restrict (closedBall 0 M)
  have hm : Measurable w := ENNReal.measurable_ofReal.comp
    (((measurable_const.add (continuous_norm.measurable.pow_const _)).sqrt).inv.pow_const _)
  have hc : c≠⊤ := ENNReal.ofReal_ne_top
  have hγ := measurableEmbedding_gnomonicSphereChart e T he ho
  obtain ⟨L,hL⟩ := exists_axialCoordinates e T he ho hd
  have hcomap : (volume : Measure E).toSphere.comap γ = volume.withDensity w :=
    comap_toSphere_gnomonicSphereChart e T he ho L hL
  have hpoint : ∀ᵐ z ∂σ, f (γ z)≤c*(w z*f (γ z)) := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure V)) (s:=closedBall (0:V) M) measurableSet_closedBall] with z hz
    have hnorm : ‖z‖≤M := by simpa [mem_closedBall,dist_zero_right] using hz
    have hsq : ‖z‖^2≤M^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    have hroot : Real.sqrt (1+‖z‖^2)≤Real.sqrt (1+M^2) := Real.sqrt_le_sqrt (by linarith)
    have hp : 0<Real.sqrt (1+‖z‖^2) := Real.sqrt_pos.2 (by positivity)
    have hcp : 1≤((Real.sqrt (1+M^2))^Module.finrank ℝ E)*((Real.sqrt (1+‖z‖^2))⁻¹^Module.finrank ℝ E) := by
      rw [← mul_pow]
      exact one_le_pow₀ ((le_div_iff₀ hp).mpr (by simpa only [one_mul] using hroot))
    have hcw : 1≤c*w z := by
      unfold c w shellGnomonicEnergyCost
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact_mod_cast ENNReal.ofReal_le_ofReal hcp
    simpa only [one_mul,mul_assoc] using mul_le_mul_right' hcw (f (γ z))
  change (∫⁻ z, f (γ z) ∂σ)≤_
  calc
    _ ≤ ∫⁻ z, c*(w z*f (γ z)) ∂σ := lintegral_mono_ae hpoint
    _ ≤ ∫⁻ z : V, c*(w z*f (γ z)) := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    _ = c*(∫⁻ z, f (γ z) ∂(volume.withDensity w)) := by
      rw [lintegral_const_mul' _ _ hc]
      congr 1
      exact (lintegral_withDensity_eq_lintegral_mul (volume : Measure V) hm (hf.comp hγ.measurable)).symm
    _ = c*(∫⁻ a, f a ∂((volume : Measure E).toSphere.restrict (range γ))) := by
      rw [← hcomap,← hγ.lintegral_map f,hγ.map_comap]
    _ ≤ _ := mul_le_mul_left' (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)) _

theorem shell_gnomonic_independent_energy_le_sphere
    (e : E) (T : V→ₗᵢ[ℝ] E) (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    {M : ℝ} (hM : 0≤M)
    (ρ : Measure ℝ) [SFinite ρ]
    (f g : ℝ→sphere (0:E) 1→ℝ≥0∞)
    (hf : ∀ r, Measurable (f r)) (hg : ∀ r, Measurable (g r)) :
    let γ := gnomonicSphereChart e T he ho
    let σ := (volume : Measure V).restrict (closedBall 0 M)
    let τ := (volume : Measure E).toSphere
    (∫⁻ r, ∫⁻ z : V×V, f r (γ z.1)*g r (γ z.2) ∂σ.prod σ ∂ρ) ≤
      (shellGnomonicEnergyCost (Module.finrank ℝ E) M)^2*
        ∫⁻ r, (∫⁻ w, f r w ∂τ)*(∫⁻ w, g r w ∂τ) ∂ρ := by
  dsimp only
  let γ := gnomonicSphereChart e T he ho
  let σ := (volume : Measure V).restrict (closedBall 0 M)
  let τ := (volume : Measure E).toSphere
  let c := shellGnomonicEnergyCost (Module.finrank ℝ E) M
  haveI : IsFiniteMeasure σ := ⟨by simp [σ,(isCompact_closedBall (0:V) M).measure_lt_top]⟩
  have hγ := (measurableEmbedding_gnomonicSphereChart e T he ho).measurable
  have hc : c^2≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro r
  change (∫⁻ z : V×V, (f r ∘ γ) z.1*(g r ∘ γ) z.2 ∂σ.prod σ) ≤ c^2*((∫⁻ w, f r w ∂τ)*(∫⁻ w,g r w ∂τ))
  rw [lintegral_prod_mul (hf r |>.comp hγ).aemeasurable (hg r |>.comp hγ).aemeasurable]
  have h₁ := shell_gnomonic_lintegral_le_sphere e T he ho hd hM (f r) (hf r)
  have h₂ := shell_gnomonic_lintegral_le_sphere e T he ho hd hM (g r) (hg r)
  exact (mul_le_mul' h₁ h₂).trans_eq (by change (c*_)*(c*_) = c^2*(_*_); ring)

end
end Falconer
