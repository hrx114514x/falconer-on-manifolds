import Falconer.ActualNamedShellGraphChild
import Falconer.ActualNamedShellH
import Falconer.ActualEmbeddedShellPairing

open Set MeasureTheory Metric Filter
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate
namespace Falconer
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- The normalized spatial cells used in B are precisely the affine
coordinates of the two separated A cells. -/
def shellGraphAffine (c : E) (s : ℝ) (hs : s≠0) : E≃ᵐ E :=
  ((Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft c)).toMeasurableEquiv

def shellGraphLeftCoord (p : ℝ×ℝ×E×E) (hp : p.2.1≠0) : E≃ᵐ E :=
  shellGraphAffine p.2.2.1 p.2.1 hp

def shellGraphRightCoord (p : ℝ×ℝ×E×E) (hp : p.2.1≠0) : E≃ᵐ E :=
  shellGraphAffine (p.2.2.1+p.2.1 • p.2.2.2) p.2.1 hp

theorem shellGraphLeftCoord_apply (p : ℝ×ℝ×E×E) (hp : p.2.1≠0) (x : E) :
    shellGraphLeftCoord p hp x = p.2.2.1+p.2.1 • x := rfl

theorem shellGraphRightCoord_apply (p : ℝ×ℝ×E×E) (hp : p.2.1≠0) (x : E) :
    shellGraphRightCoord p hp x = p.2.2.1+p.2.1 • (p.2.2.2+x) := by
  change p.2.2.1+p.2.1 • p.2.2.2+p.2.1 • x = _
  rw [smul_add,add_assoc]

/-- Exact positive profiles used in B; Fourier carrier is a purely
spatial factor and cannot alter angular differentiation scale. -/
def shellGraphCarrier (ex : E→H) (ξ : H) (b : E×E→ℂ) : E×E→ℂ :=
  fun z => star (endpointChar ξ (ex z.1)*b z)

theorem shellGraphCarrier_measurable (ex : E→H) (hex : Measurable ex) (ξ : H)
    (b : E×E→ℂ) (hb : Measurable b) : Measurable (shellGraphCarrier ex ξ b) := by
  unfold shellGraphCarrier
  have h : Continuous (endpointChar ξ : H→ℂ) := by
    unfold endpointChar
    fun_prop
  have hm : Measurable (fun z:E×E => endpointChar ξ (ex z.1)) := h.measurable.comp (hex.comp measurable_fst)
  exact Complex.continuous_conj.measurable.comp (hm.mul hb)

theorem shellGraphCarrier_norm (ex : E→H) (ξ : H) (b : E×E→ℂ) (z : E×E) :
    ‖shellGraphCarrier ex ξ b z‖ = ‖b z‖ := by
  rw [shellGraphCarrier,norm_star,norm_mul,norm_endpointChar,one_mul]

/-- Actual A full-sphere H with a separated Fourier carrier equals
the B graph energy on exactly the transported cell restrictions and
same normalized phase Ψ. The radial factor remains explicit. -/
theorem shellActualA_eq_graphChild {S : Set E} (hS : MeasurableSet S)
    (p : ℝ×ℝ×E×E) (hp : p.2.1≠0)
    (Ψ : ℝ×(E×E)→ℝ) (Φ : E×E→ℝ) (hΦ : Measurable Φ)
    (hscale : ∀ w : DirectionSphere E, ∀ x∈S, Φ (w,p.1 • x)=p.1*Ψ (p.1,(w,x)))
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X, shellGraphLeftCoord p hp x∈S)
    (hYS : ∀ y∈Y, shellGraphRightCoord p hp y∈S)
    {M₁ M₂ : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (ex ey : E→H) (hex : Measurable ex) (hey : Measurable ey) (ξ : H)
    (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (d : ℕ) {P R : ℝ} (hP : 0<P) (hR : 0<R) :
    let α := (volume : Measure E).toSphere
    ENNReal.ofReal ((R/P)^d/R)*
      (∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure μ X M₁) ex
        (shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p Φ)) r ξ w‖ₑ^2 ∂α)*
        (∫⁻ w, ‖modulatedEmbeddedEndpoint (shellModelMeasure ν Y M₂) ey
        (shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p Φ)) r (-ξ) w‖ₑ^2 ∂α)
        ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))) =
      ENNReal.ofReal ((R/P)^d) *
      (∫⁻ z, ‖actualGraphChild Ψ p.1 R
        (shellGraphCellMeasure S (shellGraphLeftCoord p hp) μ X)
        (shellGraphCellMeasure S (shellGraphRightCoord p hp) ν Y)
        (shellGraphCellSymbol S (shellGraphLeftCoord p hp) (shellGraphCarrier ex ξ b₁))
        (shellGraphCellSymbol S (shellGraphRightCoord p hp) (shellGraphCarrier ey (-ξ) b₂))
        z / ((M₁*M₂:ℝ):ℂ)‖ₑ^2 ∂actualGraphParameterMeasure (α.prod α)) := by
  dsimp only
  rw [shellNamedH_from_actual_sphere p Φ μ ν X Y hM₁ hM₂ ex ey ξ b₁ b₂ d P R]
  exact shellNamedH_eq_actualGraphChild hS (shellGraphLeftCoord p hp) (shellGraphRightCoord p hp)
    μ ν X Y hX hY hXS hYS Ψ p.1 M₁ M₂ _ _
    (shellGraphCarrier ex ξ b₁) (shellGraphCarrier ey (-ξ) b₂)
    (hΦ.comp (by fun_prop)) (hΦ.comp (by fun_prop))
    (shellGraphCarrier_measurable ex hex ξ b₁ hb₁) (shellGraphCarrier_measurable ey hey (-ξ) b₂ hb₂)
    (fun w x hx => by change Φ (w,p.1 • (p.2.2.1+p.2.1 • x)) = _; rw [←shellGraphLeftCoord_apply p hp]; exact hscale w _ (hXS x hx))
    (fun w x hx => by change Φ (w,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+x))) = _; rw [←shellGraphRightCoord_apply p hp]; exact hscale w _ (hYS x hx))
    d hR hP

end
end Falconer
