import Falconer.ActualGraphChildExactSplit
import Falconer.ActualNearShellTransition
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ComplexConjugate ContDiff
namespace Falconer
set_option maxHeartbeats 500000
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
/-- Exact physical near/far partition in the same B graph measure and
same original restriction/symbol appearing in the named angular state.
The near term alone pays the bounded lattice degree and model ratio. -/
theorem actualGraphChild_near_split {S : Set E} {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0 < h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ)) (A B : (Fin d→ℤ)→Set S)
    (P Q : Set S) (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (a R M m : ℝ)
    (hM : 0 < M) (hm : 0 < m)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (b₁ b₂ : DirectionSphere E→S→ℂ)
    (f g : (Fin d→ℤ)→DirectionSphere E→S→ℂ)
    (hfm : ∀ i, Measurable (fun p : DirectionSphere E×S => f i p.1 p.2))
    (hgm : ∀ i, Measurable (fun p : DirectionSphere E×S => g i p.1 p.2))
    (hfB : ∀ i q x, ‖f i q x‖≤1) (hgB : ∀ i q x, ‖g i q x‖≤1)
    (hsum : ∀ z, actualGraphChild Ψ a R (μ.restrict P) (ν.restrict Q) b₁ b₂ z =
      ∑ i ∈ s₁×ˢs₂, actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2)) (f i.1) (g i.2) z)
    (α : Measure (ActualGraphAngles E)) [IsFiniteMeasure α]
    (H : ℝ) (hH : 0 ≤ H)
    (hchild : ∀ i∈s₁×ˢs₂, (∫ z, ‖actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2))
        (f i.1) (g i.2) z/(m:ℂ)‖^2 ∂actualGraphParameterMeasure α)≤H) :
    let ρ := actualGraphParameterMeasure α
    let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2))
      (f i.1) (g i.2) z/(m:ℂ)
    (∀ z, ‖actualGraphChild Ψ a R (μ.restrict P) (ν.restrict Q) b₁ b₂ z/(M:ℂ)‖^2 =
      (m/M)^2*(nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i => C i z)+
        farShellTerm b o₁ o₂ h k s₁ s₂ (fun i => C i z)).re) ∧
    ‖∫ z,nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i => C i z) ∂ρ‖ ≤
      (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*(s₁.card:ℝ)*(s₂.card:ℝ)*H := by
  dsimp only
  let ρ := actualGraphParameterMeasure α
  letI : IsFiniteMeasure ρ := actualGraphParameterMeasure_finite α
  let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2))
      (f i.1) (g i.2) z/(m:ℂ)
  have hC (i : NearShellGridPair d) : Measurable (C i) :=
    (actualGraphChild_measurable hU hΨ a R hdom _ _ _ _ (hfm _) (hgm _)).div_const _
  have hCi (i : NearShellGridPair d) : Integrable (fun z => ‖C i z‖^2) ρ := by
    apply (integrable_const ((((μ.restrict (A i.1)).real univ*(ν.restrict (B i.2)).real univ)/m)^2)).mono' ((hC i).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold C
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
    apply div_le_div_of_nonneg_right _ hm.le
    exact actualGraphChild_norm_le Ψ a R _ _ _ _ (hfB _) (hgB _) z
  constructor
  · intro z
    have he := hsum z
    rw [nearShellTerm_add_far]
    simp only [Complex.ofReal_re]
    rw [he]
    simp only [←Finset.sum_div]
    rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hM,abs_of_pos hm]
    generalize ‖∑ i ∈ s₁ ×ˢ s₂, actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2)) (f i.1) (g i.2) z‖ = L
    field_simp
    <;> ring
  · exact nearShellTerm_integrated b o₁ o₂ hh k s₁ s₂ ρ C (fun i _ => hC i) (fun i _ => hCi i) H hchild
end
end Falconer
