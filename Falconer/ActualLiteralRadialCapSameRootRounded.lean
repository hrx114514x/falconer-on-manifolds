import Falconer.RadialActualBootstrap
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
/-- On the literal prepared relation the physical Borel sphere
representative agrees pointwise with the original stationary root.
Consequently both original opposite-marginal cap tests are exactly
unchanged, and any larger rounded slack is allowed at the same depth. -/
theorem actualLiteral_radial_cap_of_same_root_rounded
    {E W:Type*} [MeasurableSpace E] [PseudoMetricSpace W]
    (μ ν:Measure E) (G:Set (E×E))
    (f:E×E→W) (g:E×E→W) (heq:∀ p∈G,f p=g p)
    (S σ₀ σ:ℝ) (hσ:σ₀≤σ) (N:ℕ)
    (hcap:radialCapEstimate (radialOriginalPinTest μ ν (fun x y=>g (x,y)) (fun y x=>g (x,y))) G S σ₀ N) :
    radialCapEstimate (radialOriginalPinTest μ ν (fun x y=>f (x,y)) (fun y x=>f (x,y))) G S σ N := by
  apply radialCapEstimate_restrict_depth _ G le_rfl
    (mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg N))
  intro p r hr hr1
  have hpin : radialOriginalPinTest μ ν (fun x y=>f (x,y)) (fun y x=>f (x,y)) G p r=
      radialOriginalPinTest μ ν (fun x y=>g (x,y)) (fun y x=>g (x,y)) G p r := by
    cases p with
    | inl p =>
      obtain ⟨x,u⟩:=p
      change ν ({y | (x,y)∈G} ∩ (fun y=>f (x,y)) ⁻¹' closedBall u r)=
        ν ({y | (x,y)∈G} ∩ (fun y=>g (x,y)) ⁻¹' closedBall u r)
      congr 1
      ext y
      constructor
      · intro hy
        refine ⟨hy.1,?_⟩
        change g (x,y)∈closedBall u r
        rw [←heq (x,y) hy.1]
        exact hy.2
      · intro hy
        refine ⟨hy.1,?_⟩
        change f (x,y)∈closedBall u r
        rw [heq (x,y) hy.1]
        exact hy.2
    | inr p =>
      obtain ⟨y,u⟩:=p
      change μ ({x | (x,y)∈G} ∩ (fun x=>f (x,y)) ⁻¹' closedBall u r)=
        μ ({x | (x,y)∈G} ∩ (fun x=>g (x,y)) ⁻¹' closedBall u r)
      congr 1
      ext x
      constructor
      · intro hx
        refine ⟨hx.1,?_⟩
        change g (x,y)∈closedBall u r
        rw [←heq (x,y) hx.1]
        exact hx.2
      · intro hx
        refine ⟨hx.1,?_⟩
        change f (x,y)∈closedBall u r
        rw [heq (x,y) hx.1]
        exact hx.2
  rw [hpin]
  exact hcap p r hr hr1
end
end Falconer
