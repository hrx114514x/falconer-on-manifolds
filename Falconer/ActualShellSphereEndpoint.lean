import Falconer.ActualShellSphereEnergy
import Falconer.ActualWeightedFourierEnergy
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

set_option maxHeartbeats 1000000 in
/-- The exact chart endpoint transforms agree with their lifted
full-sphere transforms on the closed angular test. Their independent
two-angle energy is bounded by the full-sphere energy of the same
endpoint profiles, with only the squared fixed Jacobian cost. -/
theorem shell_actual_endpoint_energy_le_sphere
    (e : E) (T : V→ₗᵢ[ℝ] E) (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hd : Module.finrank ℝ E=Module.finrank ℝ V+1) {M : ℝ} (hM : 0≤M)
    (ρ : Measure ℝ) [SFinite ρ] (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν]
    (ex : X→H) (ey : Y→H) (hex : Measurable ex) (hey : Measurable ey)
    (A : (ℝ×V)×X→ℂ) (B : (ℝ×V)×Y→ℂ)
    (As : (ℝ×sphere (0:E) 1)×X→ℂ) (Bs : (ℝ×sphere (0:E) 1)×Y→ℂ)
    (ha : Measurable A) (hb : Measurable B) (has : Measurable As) (hbs : Measurable Bs)
    (hA : ∀ r θ x, θ∈closedBall (0:V) M → A ((r,θ),x)=As ((r,gnomonicSphereChart e T he ho θ),x))
    (hB : ∀ r θ y, θ∈closedBall (0:V) M → B ((r,θ),y)=Bs ((r,gnomonicSphereChart e T he ho θ),y))
    (ξ : H) :
    let σ := (volume : Measure V).restrict (closedBall 0 M)
    let τ := (volume : Measure E).toSphere
    (∫⁻ r, ∫⁻ θ : V×V,
      ‖modulatedEmbeddedEndpoint μ ex A r ξ θ.1‖ₑ^2*
      ‖modulatedEmbeddedEndpoint ν ey B r (-ξ) θ.2‖ₑ^2 ∂σ.prod σ ∂ρ) ≤
    (shellGnomonicEnergyCost (Module.finrank ℝ E) M)^2*
      ∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint μ ex As r ξ w‖ₑ^2 ∂τ)*
        (∫⁻ w, ‖modulatedEmbeddedEndpoint ν ey Bs r (-ξ) w‖ₑ^2 ∂τ) ∂ρ := by
  dsimp only
  let γ := gnomonicSphereChart e T he ho
  let σ := (volume : Measure V).restrict (closedBall 0 M)
  let τ := (volume : Measure E).toSphere
  let c := shellGnomonicEnergyCost (Module.finrank ℝ E) M
  haveI : IsFiniteMeasure σ := ⟨by simp [σ,(isCompact_closedBall (0:V) M).measure_lt_top]⟩
  let f (r : ℝ) (w : sphere (0:E) 1) := ‖modulatedEmbeddedEndpoint μ ex As r ξ w‖ₑ^2
  let g (r : ℝ) (w : sphere (0:E) 1) := ‖modulatedEmbeddedEndpoint ν ey Bs r (-ξ) w‖ₑ^2
  have hf (r : ℝ) : Measurable (f r) :=
    (((measurable_modulatedEmbeddedEndpoint μ ex hex As has).comp (show Measurable (fun w : sphere (0:E) 1 => ((r,ξ),w)) from measurable_const.prodMk measurable_id)).enorm.pow_const _)
  have hg (r : ℝ) : Measurable (g r) :=
    (((measurable_modulatedEmbeddedEndpoint ν ey hey Bs hbs).comp (show Measurable (fun w : sphere (0:E) 1 => ((r,-ξ),w)) from measurable_const.prodMk measurable_id)).enorm.pow_const _)
  have heqA (r : ℝ) (θ : V) (hθ : θ∈closedBall (0:V) M) :
      modulatedEmbeddedEndpoint μ ex A r ξ θ = modulatedEmbeddedEndpoint μ ex As r ξ (γ θ) := by
    unfold modulatedEmbeddedEndpoint
    apply integral_congr_ae
    filter_upwards with x
    rw [hA r θ x hθ]
  have heqB (r : ℝ) (θ : V) (hθ : θ∈closedBall (0:V) M) :
      modulatedEmbeddedEndpoint ν ey B r (-ξ) θ = modulatedEmbeddedEndpoint ν ey Bs r (-ξ) (γ θ) := by
    unfold modulatedEmbeddedEndpoint
    apply integral_congr_ae
    filter_upwards with y
    rw [hB r θ y hθ]
  have hμθ : ∀ᵐ θ ∂σ, θ∈closedBall (0:V) M := ae_restrict_mem measurableSet_closedBall
  have hmA (r : ℝ) : Measurable (fun θ : V => ‖modulatedEmbeddedEndpoint μ ex A r ξ θ‖ₑ^2) :=
    (((measurable_modulatedEmbeddedEndpoint μ ex hex A ha).comp (show Measurable (fun θ : V => ((r,ξ),θ)) from measurable_const.prodMk measurable_id)).enorm.pow_const _)
  have hmB (r : ℝ) : Measurable (fun θ : V => ‖modulatedEmbeddedEndpoint ν ey B r (-ξ) θ‖ₑ^2) :=
    (((measurable_modulatedEmbeddedEndpoint ν ey hey B hb).comp (show Measurable (fun θ : V => ((r,-ξ),θ)) from measurable_const.prodMk measurable_id)).enorm.pow_const _)
  have hA' (r : ℝ) : (∫⁻ θ, ‖modulatedEmbeddedEndpoint μ ex A r ξ θ‖ₑ^2 ∂σ) = ∫⁻ θ, f r (γ θ) ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [hμθ] with θ hθ
    rw [heqA r θ hθ]
  have hB' (r : ℝ) : (∫⁻ θ, ‖modulatedEmbeddedEndpoint ν ey B r (-ξ) θ‖ₑ^2 ∂σ) = ∫⁻ θ, g r (γ θ) ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [hμθ] with θ hθ
    rw [heqB r θ hθ]
  have hc : c^2≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro r
  change (∫⁻ θ : V×V,
      ‖modulatedEmbeddedEndpoint μ ex A r ξ θ.1‖ₑ^2*
      ‖modulatedEmbeddedEndpoint ν ey B r (-ξ) θ.2‖ₑ^2 ∂σ.prod σ) ≤ c^2*((∫⁻ w, f r w ∂τ)*(∫⁻ w, g r w ∂τ))
  rw [lintegral_prod_mul (hmA r).aemeasurable (hmB r).aemeasurable,hA' r,hB' r]
  have h₁ := shell_gnomonic_lintegral_le_sphere e T he ho hd hM (f r) (hf r)
  have h₂ := shell_gnomonic_lintegral_le_sphere e T he ho hd hM (g r) (hg r)
  exact (mul_le_mul' h₁ h₂).trans_eq (by change (c*_)*(c*_) = c^2*(_*_); ring)

end
end Falconer
