import Falconer.ActualGraphChildNearSplit
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ComplexConjugate ContDiff
namespace Falconer
set_option maxHeartbeats 500000
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
theorem actualGraphChild_near_power {S : Set E} {d : ℕ}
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
    (K H childScale R₀ I A₀ dstep loss₁ loss₂ : ℝ)
    (hK : 0≤K) (hH : 0≤H) (hcs : 0 < childScale) (hR₀ : 0 < R₀)
    (hratio : m/M = R₀^(-2*I))
    (hA₀ : A₀ = I-dstep/2)
    (hcard₁ : (s₁.card:ℝ)≤R₀^(I+loss₁))
    (hcard₂ : (s₂.card:ℝ)≤R₀^(I+loss₂))
    (hchild : ∀ i∈s₁×ˢs₂, childScale*(∫ z, ‖actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2))
        (f i.1) (g i.2) z/(m:ℂ)‖^2 ∂actualGraphParameterMeasure α)≤K*H) :
    let ρ := actualGraphParameterMeasure α
    let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2))
      (f i.1) (g i.2) z/(m:ℂ)
    (R₀^dstep*childScale)*(m/M)^2*‖∫ z,nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i => C i z) ∂ρ‖ ≤
      (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R₀^(-2*A₀+loss₁+loss₂)*K*H := by
  dsimp only
  let D : ℝ := ((2*k+1:ℕ)^(2*d):ℕ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ht := (actualGraphChild_near_split b o₁ o₂ hh k s₁ s₂ A B P Q μ ν hU hΨ a R M m hM hm hdom
    b₁ b₂ f g hfm hgm hfB hgB hsum α (K*H/childScale) (by positivity)
    (fun i hi => (le_div_iff₀ hcs).mpr (by simpa only [mul_comm] using hchild i hi))).2
  dsimp only at ht
  rw [hratio]
  calc
    _ ≤ (R₀^dstep*childScale)*(R₀^(-2*I))^2*
      (D*(s₁.card:ℝ)*(s₂.card:ℝ)*(K*H/childScale)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (R₀^dstep*childScale)*(R₀^(-2*I))^2*
      (D*R₀^(I+loss₁)*R₀^(I+loss₂)*(K*H/childScale)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hR₀.le]
      have hp : R₀^dstep * R₀^((-2*I)*2)*R₀^(I+loss₁)*R₀^(I+loss₂) =
          R₀^(-2*A₀+loss₁+loss₂) := by
        rw [←Real.rpow_add hR₀,←Real.rpow_add hR₀,←Real.rpow_add hR₀,hA₀]
        congr 1
        ring
      calc
        _ = D*(R₀^dstep * R₀^((-2*I)*2)*R₀^(I+loss₁)*R₀^(I+loss₂))*K*H := by
          field_simp [hcs.ne']
          ring
        _ = _ := by rw [hp]
end
end Falconer
