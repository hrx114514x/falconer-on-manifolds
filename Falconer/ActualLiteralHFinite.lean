import Falconer.ActualNamedTerminal
import Falconer.ActualLiteralNamedFullCarrier
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The named H of an actual bounded endpoint state is finite at every scale,
with no extra phase regularity assumption. Off-sphere endpoints are immaterial. -/
theorem shellNamedH_finite_of_sphereBound
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (X Y : Set E) {M₁ M₂ : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hb₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hb₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    (d : ℕ) {P R : ℝ} (hP : 0<P) (hR : 0<R) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R≠∞ := by
  classical
  let b₁' := fun z : E×E=>if ‖z.2‖=1 then b₁ z else 0
  let b₂' := fun z : E×E=>if ‖z.2‖=1 then b₂ z else 0
  have h₁' : ∀ z, ‖b₁' z‖≤1 := by
    intro z
    by_cases hz : ‖z.2‖=1
    · simpa [b₁',hz] using hb₁ z.1 ⟨z.2,mem_sphere_zero_iff_norm.mpr hz⟩
    · simp [b₁',hz]
  have h₂' : ∀ z, ‖b₂' z‖≤1 := by
    intro z
    by_cases hz : ‖z.2‖=1
    · simpa [b₂',hz] using hb₂ z.1 ⟨z.2,mem_sphere_zero_iff_norm.mpr hz⟩
    · simp [b₂',hz]
  have he₁ : (fun z : (ℝ×sphere (0:E) 1)×E=>b₁' (z.2,z.1.2)) =
      (fun z : (ℝ×sphere (0:E) 1)×E=>b₁ (z.2,z.1.2)) := by
    funext z
    simp [b₁',mem_sphere_zero_iff_norm.mp z.1.2.property]
  have he₂ : (fun z : (ℝ×sphere (0:E) 1)×E=>b₂' (z.2,z.1.2)) =
      (fun z : (ℝ×sphere (0:E) 1)×E=>b₂ (z.2,z.1.2)) := by
    funext z
    simp [b₂',mem_sphere_zero_iff_norm.mp z.1.2.property]
  have H : shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁' b₂' d P R =
      shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R := by
    unfold shellNamedH
    rw [he₁,he₂]
  rw [←H]
  let K₁ := μ.real X/M₁
  let K₂ := ν.real Y/M₂
  have hK₁ : 0≤K₁ := div_nonneg measureReal_nonneg hM₁.le
  have hK₂ : 0≤K₂ := div_nonneg measureReal_nonneg hM₂.le
  have hmass₁ : μ.real X≤K₁*M₁ := by dsimp [K₁]; rw [div_mul_cancel₀ _ hM₁.ne']
  have hmass₂ : ν.real Y≤K₂*M₂ := by dsimp [K₂]; rw [div_mul_cancel₀ _ hM₂.ne']
  have HH := shellNamedH_terminal_bound μ ν X Y hM₁ hM₂ hK₁ hK₂ hmass₁ hmass₂
    Φ₁ Φ₂ b₁' b₂' h₁' h₂' d hP hR
  refine ne_top_of_le_ne_top ?_ HH
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _))
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))
end
end Falconer
