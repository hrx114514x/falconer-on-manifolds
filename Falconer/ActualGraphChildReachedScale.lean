import Falconer.ActualGraphChildSplitBounded
import Falconer.ActualGraphChildReachedDrop
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators
namespace Falconer
set_option maxHeartbeats 250000
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
/-- Real child-scale version of reached-factor removal, compatible with
the exact normalized near state, not a change of the original measure. -/
theorem actualGraphChild_angular_block_drop_scaled {S : Set E} {I J : Type}
    (s : Finset I) (t : Finset J)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (a R M : ℝ)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b₁ b₂ : DirectionSphere E→S→ℂ)
    (f : I→DirectionSphere E→S→ℂ) (g : J→DirectionSphere E→S→ℂ)
    (c : I→DirectionSphere E→ℂ) (d : J→DirectionSphere E→ℂ)
    (h₁ : ∀ q, ∀ᵐ x ∂μ, b₁ q x=∑ i∈s,c i q*f i q x)
    (h₂ : ∀ q, ∀ᵐ x ∂ν, b₂ q x=∑ j∈t,d j q*g j q x)
    (hb₁ : Measurable (fun p : DirectionSphere E×S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E×S => b₂ p.1 p.2))
    (hbm₁ : ∀ q x, ‖b₁ q x‖≤1) (hbm₂ : ∀ q x, ‖b₂ q x‖≤1)
    (hfm : ∀ i, Measurable (fun p : DirectionSphere E×S => f i p.1 p.2))
    (hgm : ∀ i, Measurable (fun p : DirectionSphere E×S => g i p.1 p.2))
    (hfB : ∀ i q x, ‖f i q x‖≤1) (hgB : ∀ i q x, ‖g i q x‖≤1)
    (α : Measure (ActualGraphAngles E)) [IsFiniteMeasure α]
    (C D H childScale : ℝ) (hC : 0≤C) (hD : 0≤D) (hH : 0≤H) (hcs : 0 < childScale)
    (hc : ∀ i∈s, ∀ q, ‖c i q‖≤C) (hd : ∀ j∈t, ∀ q, ‖d j q‖≤D)
    (hchild : ∀ i∈s×ˢt, childScale*(∫ z, ‖actualGraphChild Ψ a R μ ν (f i.1) (g i.2) z/(M:ℂ)‖^2
      ∂actualGraphParameterMeasure α)≤H) :
    childScale*(∫ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M:ℂ)‖^2 ∂actualGraphParameterMeasure α) ≤
      ((s.card:ℝ)*(t.card:ℝ))^2*(C*D)^2*H := by
  have heq₁ := actualGraphChild_energy_ofReal hU hΨ a R M 1 hdom μ ν b₁ b₂ hb₁ hb₂ hbm₁ hbm₂ α
  simp only [mul_one] at heq₁
  have hEq (i:I×J) := actualGraphChild_energy_ofReal hU hΨ a R M 1 hdom μ ν (f i.1) (g i.2)
    (hfm i.1) (hgm i.2) (hfB i.1) (hgB i.2) α
  simp only [mul_one] at hEq
  have hi (i:I) (q:DirectionSphere E) (r:ℝ) := actualGraphEndpoint_integrable_of_bound hU hΨ a R hdom μ (f i) (hfm i) (hfB i) q r
  have hj (j:J) (q:DirectionSphere E) (r:ℝ) := actualGraphEndpoint_integrable_of_bound hU hΨ a R hdom ν (g j) (hgm j) (hgB j) q r
  have hh := actualGraphChild_angular_block_drop s t Ψ a R M μ ν b₁ b₂ f g c d h₁ h₂
    (fun i _ => hi i) (fun j _ => hj j) α (ENNReal.ofReal C) (ENNReal.ofReal D)
    (fun i h q => by rw [←ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hc i h q))
    (fun j h q => by rw [←ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hd j h q))
    (fun i _ => (actualGraphChild_measurable hU hΨ a R hdom μ ν (f i.1) (g i.2) (hfm i.1) (hgm i.2)).div_const _)
    (ENNReal.ofReal (H/childScale))
    (fun i hi' => by rw [hEq i]; exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hcs).mpr (by simpa only [mul_comm] using hchild i hi')))
  rw [heq₁] at hh
  have he : ((s.card:ℝ≥0∞)*(t.card:ℝ≥0∞))^2*(ENNReal.ofReal C*ENNReal.ofReal D)^2*ENNReal.ofReal (H/childScale) =
      ENNReal.ofReal (((s.card:ℝ)*(t.card:ℝ))^2*(C*D)^2*(H/childScale)) := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity : 0≤(s.card:ℝ)),
      ←ENNReal.ofReal_pow (by positivity : 0≤(s.card:ℝ)*(t.card:ℝ)),←ENNReal.ofReal_mul hC,
      ←ENNReal.ofReal_pow (mul_nonneg hC hD),←ENNReal.ofReal_mul (by positivity : 0≤((s.card:ℝ)*(t.card:ℝ))^2),
      ←ENNReal.ofReal_mul (by positivity)]
  rw [he] at hh
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤((s.card:ℝ)*(t.card:ℝ))^2*(C*D)^2*(H/childScale))).mp hh
  calc
    _ ≤ childScale*(((s.card:ℝ)*(t.card:ℝ))^2*(C*D)^2*(H/childScale)) := mul_le_mul_of_nonneg_left hreal hcs.le
    _ = _ := by field_simp [hcs.ne']
end
end Falconer
