import Falconer.ActualGraphShellEnergyBridge
import Falconer.ActualShellFiniteAssembly

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- On one positive child term, reached angular blocks (including
the finite Leibniz splitting of previously propagated words) are
spatially constant. They can therefore be moved outside the actual
endpoint integrations exactly. -/
theorem actualGraphChild_angular_block_expansion {S : Set E} {I J : Type}
    (s : Finset I) (t : Finset J) (Ψ : ℝ×(E×E)→ℝ) (a R : ℝ)
    (μ ν : Measure S)
    (b₁ b₂ : DirectionSphere E→S→ℂ)
    (f : I→DirectionSphere E→S→ℂ) (g : J→DirectionSphere E→S→ℂ)
    (c : I→DirectionSphere E→ℂ) (d : J→DirectionSphere E→ℂ)
    (h₁ : ∀ q, ∀ᵐ x ∂μ, b₁ q x=∑ i∈s,c i q*f i q x)
    (h₂ : ∀ q, ∀ᵐ x ∂ν, b₂ q x=∑ j∈t,d j q*g j q x)
    (z : ActualGraphAngles E×ℝ)
    (hi : ∀ i∈s, Integrable (actualGraphEndpoint Ψ a R (f i) z.1.1 z.2) μ)
    (hj : ∀ j∈t, Integrable (actualGraphEndpoint Ψ a R (g j) z.1.2 z.2) ν) :
    actualGraphChild Ψ a R μ ν b₁ b₂ z =
      ∑ ij∈s×ˢt,(c ij.1 z.1.1*d ij.2 z.1.2)*actualGraphChild Ψ a R μ ν (f ij.1) (g ij.2) z := by
  have hleft :
      (fun x => actualGraphEndpoint Ψ a R b₁ z.1.1 z.2 x) =ᶠ[ae μ]
      fun x => ∑ i∈s, c i z.1.1 * actualGraphEndpoint Ψ a R (f i) z.1.1 z.2 x := by
    filter_upwards [h₁ z.1.1] with x hx
    unfold actualGraphEndpoint
    rw [hx,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hright :
      (fun x => actualGraphEndpoint Ψ a R b₂ z.1.2 z.2 x) =ᶠ[ae ν]
      fun x => ∑ j∈t, d j z.1.2 * actualGraphEndpoint Ψ a R (g j) z.1.2 z.2 x := by
    filter_upwards [h₂ z.1.2] with x hx
    unfold actualGraphEndpoint
    rw [hx,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold actualGraphChild
  rw [show (∫ x,actualGraphEndpoint Ψ a R b₁ z.1.1 z.2 x ∂μ) =
      ∫ x, ∑ i∈s,c i z.1.1 *actualGraphEndpoint Ψ a R (f i) z.1.1 z.2 x ∂μ from integral_congr_ae hleft,
    show (∫ x,actualGraphEndpoint Ψ a R b₂ z.1.2 z.2 x ∂ν) =
      ∫ x, ∑ j∈t,d j z.1.2 *actualGraphEndpoint Ψ a R (g j) z.1.2 z.2 x ∂ν from integral_congr_ae hright]
  rw [integral_finset_sum _ (fun i hi' => (hi i hi').const_mul _),
    integral_finset_sum _ (fun j hj' => (hj j hj').const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_mul,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj'
  ring

/-- Reached blocks can be removed from positive child angular energy
at the precise finite word multiplicity and uniform coefficient
cost. The remaining factors are evaluated in exactly the same graph
measure and original child normalization. -/
theorem actualGraphChild_angular_block_drop {S : Set E} {I J : Type}
    (s : Finset I) (t : Finset J) (Ψ : ℝ×(E×E)→ℝ) (a R M : ℝ)
    (μ ν : Measure S)
    (b₁ b₂ : DirectionSphere E→S→ℂ)
    (f : I→DirectionSphere E→S→ℂ) (g : J→DirectionSphere E→S→ℂ)
    (c : I→DirectionSphere E→ℂ) (d : J→DirectionSphere E→ℂ)
    (h₁ : ∀ q, ∀ᵐ x ∂μ, b₁ q x=∑ i∈s,c i q*f i q x)
    (h₂ : ∀ q, ∀ᵐ x ∂ν, b₂ q x=∑ j∈t,d j q*g j q x)
    (hi : ∀ i∈s, ∀ q r, Integrable (actualGraphEndpoint Ψ a R (f i) q r) μ)
    (hj : ∀ j∈t, ∀ q r, Integrable (actualGraphEndpoint Ψ a R (g j) q r) ν)
    (α : Measure (ActualGraphAngles E)) (C D : ℝ≥0∞)
    (hc : ∀ i∈s, ∀ q, ‖c i q‖ₑ≤C) (hd : ∀ j∈t, ∀ q, ‖d j q‖ₑ≤D)
    (hm : ∀ i∈s×ˢt, Measurable (fun z => actualGraphChild Ψ a R μ ν (f i.1) (g i.2) z/(M:ℂ)))
    (H : ℝ≥0∞)
    (hH : ∀ i∈s×ˢt, (∫⁻ z, ‖actualGraphChild Ψ a R μ ν (f i.1) (g i.2) z/(M:ℂ)‖ₑ^2 ∂actualGraphParameterMeasure α)≤H) :
    (∫⁻ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M:ℂ)‖ₑ^2 ∂actualGraphParameterMeasure α) ≤
      ((s.card:ℝ≥0∞)*(t.card:ℝ≥0∞))^2*(C*D)^2*H := by
  classical
  let ρ := actualGraphParameterMeasure α
  let F := fun (i:I×J) z => actualGraphChild Ψ a R μ ν (f i.1) (g i.2) z/(M:ℂ)
  have heq (z) : actualGraphChild Ψ a R μ ν b₁ b₂ z/(M:ℂ) =
      ∑ i∈s×ˢt,(c i.1 z.1.1*d i.2 z.1.2)*F i z := by
    rw [actualGraphChild_angular_block_expansion s t Ψ a R μ ν b₁ b₂ f g c d h₁ h₂ z
      (fun i h => hi i h _ _) (fun j h => hj j h _ _),Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_div_assoc]
  have hpoint (z) : ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/(M:ℂ)‖ₑ^2 ≤
      (((s×ˢt).card:ℝ≥0∞)*(C*D)^2)*∑ i∈s×ˢt,‖F i z‖ₑ^2 := by
    rw [heq]
    refine (enorm_sum_sq_le_card _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_left'
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [enorm_mul,mul_pow]
    gcongr
    · exact hc _ (Finset.mem_product.mp hi).1 _
    · exact hd _ (Finset.mem_product.mp hi).2 _
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i hi => (hm i hi).enorm.pow_const _),
    lintegral_finset_sum _ (fun i hi => (hm i hi).enorm.pow_const _)]
  refine (mul_le_mul_left' (Finset.sum_le_sum hH) _).trans_eq ?_
  simp [Finset.card_product,nsmul_eq_mul,pow_two] <;> ac_rfl

end
end Falconer
