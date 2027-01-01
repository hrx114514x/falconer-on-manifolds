import Falconer.ActualNamedTerminal
import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualLiteralNamedFarRetained

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Terminal angular energy ignores every value off the unit sphere.
Clip the ambient extension there to instantiate the already verified
terminal bound without any unnecessary off-sphere norm premise. -/
theorem actual_named_terminal_H_sphere_power
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (X Y : Set E) {M₁ M₂ K₁ K₂ : ℝ}
    (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hMass₁ : μ.real X≤K₁*M₁) (hMass₂ : ν.real Y≤K₂*M₂)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hb₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hb₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    {a v q N d : ℕ} (hN : 0<N) (hav : a≤v) (hv : v≤a+100*q)
    {σ η : ℝ} (h₁ : K₁≤((2:ℝ)^N)^σ) (h₂ : K₂≤((2:ℝ)^N)^σ)
    (hC : 4*((volume : Measure E).toSphere.real univ)^2≤((2:ℝ)^N)^η) :
    (shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d ((2:ℝ)^a) ((2:ℝ)^v)).toReal
      ≤ ((2:ℝ)^N)^(η+(d:ℝ)*(100*q)/N+4*σ) := by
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
  have H : shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁' b₂' d ((2:ℝ)^a) ((2:ℝ)^v) =
      shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d ((2:ℝ)^a) ((2:ℝ)^v) := by
    unfold shellNamedH
    rw [he₁,he₂]
  rw [←H]
  exact actual_named_terminal_H_power μ ν X Y hM₁ hM₂ hK₁ hK₂ hMass₁ hMass₂ Φ₁ Φ₂ b₁' b₂' h₁' h₂'
    hN hav hv h₁ h₂ hC

def ActualLiteralFullState.sphereBound (ctx : ActualLiteralNamedContext E d N) :
    ActualLiteralFullState E V d→Prop
  | .raw (.positive ..) => True
  | .raw (.angular a₀ t₀ a v i P Q m₁ m₂) =>
    (∀ x (w : DirectionSphere E), ‖ctx.angularSymbol a₀ t₀ a i m₁ (x,w)‖≤1) ∧
    (∀ x (w : DirectionSphere E), ‖ctx.angularSymbol a₀ t₀ a i m₂ (x,w)‖≤1)
  | .lifted a₀ t₀ a v i P Q u₁ u₂ =>
    (∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1) ∧
    (∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)

/-- Every terminal full literal state (positive, raw angular, or
persistent actual lifted angular) has the same explicit global loss
from actual model masses and angular width. -/
theorem actualLiteralFull_terminal_power
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)] (hD : Measurable ctx.distance)
    (x : ActualLiteralFullState E V d) (hx : x.valid) (hbound : x.sphereBound ctx)
    (hN : 0<N) (hterm : x.frame.finish≤x.frame.start+100*ctx.q)
    (hM : 0<ctx.mass x.frame.start) (K₁ K₂ : ℝ) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hMass₁ : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.1)≤K₁*ctx.mass x.frame.start)
    (hMass₂ : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.2)≤K₂*ctx.mass x.frame.start)
    (σ η : ℝ) (hη : 0≤η) (h₁ : K₁≤((2:ℝ)^N)^σ) (h₂ : K₂≤((2:ℝ)^N)^σ)
    (hC : 4*((volume : Measure E).toSphere.real univ)^2≤((2:ℝ)^N)^η) :
    ctx.fullEnergy x≤((2:ℝ)^N)^(η+(max 1 (d:ℝ))*(100*ctx.q)/N+4*σ) := by
  have hR : (1:ℝ)≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hExpD : (100*ctx.q:ℝ)/N+4*σ≤η+(max 1 (d:ℝ))*(100*ctx.q)/N+4*σ := by
    have h := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (d:ℝ))
      (show 0≤(100*ctx.q:ℝ)/N by positivity)
    simp only [←mul_div_assoc,one_mul] at h
    linarith
  have hExpH : η+(d:ℝ)*(100*ctx.q)/N+4*σ≤η+(max 1 (d:ℝ))*(100*ctx.q)/N+4*σ := by
    have h := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (d:ℝ))
      (show 0≤(100*ctx.q:ℝ)/N by positivity)
    simp only [←mul_div_assoc] at h
    linarith
  cases x with
  | raw x =>
    cases x with
    | positive a t i P Q =>
      refine (actual_named_terminal_D_power ctx.profile ctx.q a t i ctx.basis ctx.origin ctx.cube P Q
        ctx.tests (ctx.directionOn P Q) ctx.distance hD ctx.measure ctx.cutoff
        hM hK₁ hK₂ hMass₁ hMass₂ hN hx.2.2 hterm h₁ h₂).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hR hExpD
    | angular a₀ t₀ a v i P Q m₁ m₂ =>
      refine (actual_named_terminal_H_sphere_power ctx.measure ctx.measure _ _ hM hM hK₁ hK₂ hMass₁ hMass₂
        ctx.phase ctx.phase (ctx.angularSymbol a₀ t₀ a i m₁) (ctx.angularSymbol a₀ t₀ a i m₂)
        hbound.1 hbound.2 hN hx.2.2 hterm h₁ h₂ hC).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hR hExpH
  | lifted a₀ t₀ a v i P Q u₁ u₂ =>
    refine (actual_named_terminal_H_sphere_power ctx.measure ctx.measure _ _ hM hM hK₁ hK₂ hMass₁ hMass₂
      ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
      hbound.1 hbound.2 hN hx.2.2 hterm h₁ h₂ hC).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hR hExpH

end
end Falconer
