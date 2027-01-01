import Falconer.ActualShellSphereMask
import Falconer.ActualShellSphereEndpoint

open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

def shellCellSpherePhase₁ (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (z : (ℝ×sphere (0:E) 1)×E) : ℂ :=
  star (realPhaseExp z.1.1 (Φ (z.1.2,
    p.1 • (p.2.2.1+p.2.1 • z.2))))

def shellCellSpherePhase₂ (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (z : (ℝ×sphere (0:E) 1)×E) : ℂ :=
  star (realPhaseExp z.1.1 (Φ (z.1.2,
    p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2)))))

def shellCellSphereSignedMask (b : E×E→ℂ) (phase : (ℝ×sphere (0:E) 1)×E→ℂ)
    (z : (ℝ×sphere (0:E) 1)×E) : ℂ :=
  b (z.2,z.1.2)*phase z

theorem shellCellSpherePhase_measurable (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ) (hΦ : Measurable Φ) :
    Measurable (shellCellSpherePhase₁ p Φ) ∧ Measurable (shellCellSpherePhase₂ p Φ) := by
  have hcoe : Measurable (fun w : sphere (0:E) 1 => (w:E)) := measurable_subtype_coe
  constructor
  · unfold shellCellSpherePhase₁ realPhaseExp
    fun_prop
  · unfold shellCellSpherePhase₂ realPhaseExp
    fun_prop

theorem shellCellSphereSignedMask_measurable (b : E×E→ℂ)
    (phase : (ℝ×sphere (0:E) 1)×E→ℂ) (hb : Measurable b) (hp : Measurable phase) :
    Measurable (shellCellSphereSignedMask b phase) :=
  (hb.comp (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst.snd))).mul hp

/-- The actual chart derivative plus physical endpoint phase energy
is controlled by the exact lifted derivative mask and physical phase
on the full sphere. -/
theorem shellCell_sphere_tag_energy {N : ℕ}
    (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (he : ∀ i, ‖e i‖=1 ∧ ∀ z, ⟪e i,T i z⟫_ℝ=0)
    (hd : Module.finrank ℝ E=Module.finrank ℝ V+1) {M : ℝ} (hM : 0≤M)
    (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ) (hΦ : Measurable Φ)
    (i : Fin N) (wl wr : List (Fin (Module.finrank ℝ V)))
    (a₁ a₂ b₁ b₂ : E×E→ℂ)
    (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hs₁ : ∀ x, ContDiff ℝ ∞ (fun w => a₁ (x,w)))
    (hs₂ : ∀ x, ContDiff ℝ ∞ (fun w => a₂ (x,w)))
    (W : ℝ)
    (he₁ : ∀ x θ, θ∈closedBall (0:V) M →
      b₁ (x,gnomonicChart (e i) (T i) θ)=normalizedEndpointWord
        (fun k => stdOrthonormalBasis ℝ V k) wl (fun v => a₁ (x,gnomonicChart (e i) (T i) v)) W θ)
    (he₂ : ∀ x θ, θ∈closedBall (0:V) M →
      b₂ (x,gnomonicChart (e i) (T i) θ)=normalizedEndpointWord
        (fun k => stdOrthonormalBasis ℝ V k) wr (fun v => a₂ (x,gnomonicChart (e i) (T i) v)) W θ)
    (ρ : Measure ℝ) [SFinite ρ] (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (ξ : ShellPairSpace E) :
    let σ := (volume : Measure V).restrict (closedBall 0 M)
    let τ := (volume : Measure E).toSphere
    let axis := fun k => stdOrthonormalBasis ℝ V k
    let A := shellSignedEndpointMask axis wl (shellCellAngularMask e T a₁ i) (shellCellPhase₁ p Φ e T i) W
    let B := shellSignedEndpointMask axis wr (shellCellAngularMask e T a₂ i) (shellCellPhase₂ p Φ e T i) W
    let As := shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p Φ)
    let Bs := shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p Φ)
    (∫⁻ r, ∫⁻ θ : V×V,
      ‖modulatedEmbeddedEndpoint μ shellEmbedLeft A r ξ θ.1‖ₑ^2 *
      ‖modulatedEmbeddedEndpoint ν shellEmbedRight B r (-ξ) θ.2‖ₑ^2 ∂σ.prod σ ∂ρ) ≤
    (shellGnomonicEnergyCost (Module.finrank ℝ E) M)^2*
      ∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint μ shellEmbedLeft As r ξ w‖ₑ^2 ∂τ)*
        (∫⁻ w, ‖modulatedEmbeddedEndpoint ν shellEmbedRight Bs r (-ξ) w‖ₑ^2 ∂τ) ∂ρ := by
  dsimp only
  let axis := fun k => stdOrthonormalBasis ℝ V k
  let A := shellSignedEndpointMask axis wl (shellCellAngularMask e T a₁ i) (shellCellPhase₁ p Φ e T i) W
  let B := shellSignedEndpointMask axis wr (shellCellAngularMask e T a₂ i) (shellCellPhase₂ p Φ e T i) W
  let As := shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p Φ)
  let Bs := shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p Φ)
  have hAs := shellCellSphereSignedMask_measurable b₁ _ hb₁ (shellCellSpherePhase_measurable p Φ hΦ).1
  have hBs := shellCellSphereSignedMask_measurable b₂ _ hb₂ (shellCellSpherePhase_measurable p Φ hΦ).2
  have hA : Measurable A := shellSignedEndpointMask_measurable _ _ _ _ W (shellCell_angularMask_measurable e T a₁ ha₁ i)
    (fun x => (hs₁ x).comp (gnomonicChart_contDiff (e i) (T i))) (shellCell_phase_measurable p Φ hΦ e T i).1
  have hB : Measurable B := shellSignedEndpointMask_measurable _ _ _ _ W (shellCell_angularMask_measurable e T a₂ ha₂ i)
    (fun x => (hs₂ x).comp (gnomonicChart_contDiff (e i) (T i))) (shellCell_phase_measurable p Φ hΦ e T i).2
  exact shell_actual_endpoint_energy_le_sphere (e i) (T i) (he i).1 (he i).2 hd hM ρ μ ν
    shellEmbedLeft shellEmbedRight shellEmbedLeft_measurable shellEmbedRight_measurable
    A B As Bs hA hB hAs hBs
    (fun r θ x hθ => by unfold A As shellSignedEndpointMask shellCellSphereSignedMask shellCellAngularMask shellCellSpherePhase₁ shellCellPhase₁; dsimp only [gnomonicSphereChart]; rw [he₁ x θ hθ])
    (fun r θ x hθ => by unfold B Bs shellSignedEndpointMask shellCellSphereSignedMask shellCellAngularMask shellCellSpherePhase₂ shellCellPhase₂; dsimp only [gnomonicSphereChart]; rw [he₂ x θ hθ])
    ξ

end
end Falconer
