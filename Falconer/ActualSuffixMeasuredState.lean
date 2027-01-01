import Falconer.ActualSuffixMeasureHistogram

open Set Metric MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision

theorem suffix_collision_measure_mono (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ≤ν) (ε C : ℝ) :
    (μ.prod μ) (collision ε C 0)≤(ν.prod ν) (collision ε C 0) := by
  rw [Measure.prod_apply (measurableSet_collision ..),Measure.prod_apply (measurableSet_collision ..)]
  refine (lintegral_mono (fun x => hμ _)).trans ?_
  exact lintegral_mono' hμ (fun _ => le_rfl)

/-- Actual measured suffix grouping, after the original source
restriction has been dominated by the positive retained cell
laws and those laws lie in the nested coarse test relation.
The fine and coarse model normalizations cancel exactly, leaving
only the local projection cost and fixed overlap coefficient. -/
theorem actual_suffix_measured_state
    {G I : Type*} [Fintype G] [DecidableEq G] (ι : G ↪ ℤ)
    (members : G → Finset I) (μ : I → Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (target coarse : Measure ℝ) [IsFiniteMeasure target] [IsFiniteMeasure coarse]
    (a p t : ℕ) (hap : a≤p) (hpt : p≤t)
    (r : ℕ) (hr : 1≤r) (Cf Cc C R M : ℝ)
    (hCf : 0≤Cf) (hCc : (2*(r:ℝ))≤Cc) (hC : 0≤C) (hR : 0≤R) (hM : 0<M)
    (hlocal : ∀ g, ∀ i∈members g,
      (((μ i).prod (μ i)) (collision ((2:ℝ)^(-(t:ℝ))) 1 0)).toReal ≤
        C*R*((2:ℝ)^(t-p))⁻¹*((μ i univ).toReal)^2)
    (hfull : ∀g, ∀ᵐ x ∂(∑ i∈members g,μ i),
      |x/((2:ℝ)^(-(p:ℝ)))-(ι g:ℝ)|≤(r:ℝ)-1)
    (hdom₁ : target≤Measure.sum (fun g : G => ∑ i∈members g,μ i))
    (hdom₂ : Measure.sum (fun g : G => ∑ i∈members g,μ i)≤coarse) :
    (2:ℝ)^(t-a)*(M^4)⁻¹*((target.prod target) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal ≤
      (((2*⌈Cf⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*C*R *
        ((2:ℝ)^(p-a)*(M^4)⁻¹*((coarse.prod coarse) (collision ((2:ℝ)^(-(p:ℝ))) Cc 0)).toReal) := by
  let ef := (2:ℝ)^(-(t:ℝ))
  let ec := (2:ℝ)^(-(p:ℝ))
  have hef : 0<ef := by dsimp [ef]; positivity
  have hec : 0<ec := by dsimp [ec]; positivity
  have hfe : ef≤ec := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    have h : (p:ℝ)≤t := by exact_mod_cast hpt
    linarith)
  let ν (g:G) := ∑ i∈members g,μ i
  let law := Measure.sum ν
  haveI : ∀g, IsFiniteMeasure (ν g) := by intro g; dsimp [ν]; infer_instance
  haveI : IsFiniteMeasure law := by dsimp [law]; infer_instance
  have H := suffix_grouped_measure_collision ι members μ hef hec hfe hCf
    (K:=C*R*((2:ℝ)^(t-p))⁻¹) (by positivity) r hr hlocal hfull
  have Hd₁ := ENNReal.toReal_mono (measure_ne_top _ _) (suffix_collision_measure_mono target law hdom₁ ef Cf)
  have Hd₂ := ENNReal.toReal_mono (measure_ne_top _ _) (suffix_collision_measure_mono law coarse hdom₂ ec (2*r))
  have hwidth : ((coarse.prod coarse) (collision ec (2*r) 0)).toReal ≤
      ((coarse.prod coarse) (collision ec Cc 0)).toReal := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro x hx
    change |x.1-x.2-0|≤(2*(r:ℝ))*ec at hx
    exact hx.trans (mul_le_mul_of_nonneg_right hCc hec.le)
  let C' : ℝ := (((2*⌈Cf⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)
  have hC' : 0≤C' := by dsimp [C']; positivity
  have hcost : ((target.prod target) (collision ef Cf 0)).toReal ≤
      C'*C*R*((2:ℝ)^(t-p))⁻¹*((coarse.prod coarse) (collision ec Cc 0)).toReal := by
    refine (Hd₁.trans H).trans ?_
    change C'*(C*R*((2:ℝ)^(t-p))⁻¹)*((law.prod law) (collision ec (2*r) 0)).toReal≤_
    rw [show C'*(C*R*((2:ℝ)^(t-p))⁻¹)=C'*C*R*((2:ℝ)^(t-p))⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left (Hd₂.trans hwidth) (by positivity)
  change (2:ℝ)^(t-a)*(M^4)⁻¹*((target.prod target) (collision ef Cf 0)).toReal ≤
      C'*C*R*((2:ℝ)^(p-a)*(M^4)⁻¹*((coarse.prod coarse) (collision ec Cc 0)).toReal)
  refine (mul_le_mul_of_nonneg_left hcost (by positivity)).trans_eq ?_
  have hpow : (2:ℝ)^(t-a)*((2:ℝ)^(t-p))⁻¹ = (2:ℝ)^(p-a) := by
    rw [show t-a=(t-p)+(p-a) by omega,pow_add,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]
  rw [← hpow]
  ring
end
end Falconer
