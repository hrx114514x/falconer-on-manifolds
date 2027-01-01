import Falconer.ActualGraphShellEnergyBridge
import Falconer.IntegratedGraph
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The B parent transform is literally the sum of its original
restricted child transforms, not a replacement normalized law. -/
theorem actualGraphChild_split_same_symbol {S : Set E} {L D : Type}
    (s₁ : Finset L) (s₂ : Finset D) (A : L→Set S) (B : D→Set S)
    (P Q : Set S) (μ ν : Measure S)
    (hP : P=⋃ i∈s₁,A i) (hQ : Q=⋃ i∈s₂,B i)
    (hA : ∀ i∈s₁, MeasurableSet (A i)) (hB : ∀ i∈s₂, MeasurableSet (B i))
    (hAd : Set.PairwiseDisjoint (↑s₁) A) (hBd : Set.PairwiseDisjoint (↑s₂) B)
    (Ψ : ℝ×(E×E)→ℝ) (a R : ℝ)
    (b₁ b₂ : DirectionSphere E→S→ℂ)
    (f : L→DirectionSphere E→S→ℂ) (g : D→DirectionSphere E→S→ℂ)
    (hf : ∀ i∈s₁, ∀ q, ∀ x∈A i, f i q x=b₁ q x)
    (hg : ∀ i∈s₂, ∀ q, ∀ x∈B i, g i q x=b₂ q x)
    (z : ActualGraphAngles E×ℝ)
    (hint₁ : ∀ i∈s₁, IntegrableOn (actualGraphEndpoint Ψ a R b₁ z.1.1 z.2) (A i) μ)
    (hint₂ : ∀ i∈s₂, IntegrableOn (actualGraphEndpoint Ψ a R b₂ z.1.2 z.2) (B i) ν) :
    actualGraphChild Ψ a R (μ.restrict P) (ν.restrict Q) b₁ b₂ z =
      ∑ i ∈ s₁×ˢs₂, actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2))
        (f i.1) (g i.2) z := by
  unfold actualGraphChild
  rw [integral_transform_eq_sum_disjoint_cells μ s₁ A P _ hP hA hAd hint₁,
    integral_transform_eq_sum_disjoint_cells ν s₂ B Q _ hQ hB hBd hint₂,
    Finset.sum_mul,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  · apply setIntegral_congr_fun (hA i hi)
    intro x hx
    rw [actualGraphEndpoint,actualGraphEndpoint,hf i hi _ x hx]
  · apply setIntegral_congr_fun (hB j hj)
    intro x hx
    rw [actualGraphEndpoint,actualGraphEndpoint,hg j hj _ x hx]

/-- Conversion of the nonnegative A lintegral to the exact real
B energy. Integrability follows directly from bounded symbols and
the genuine finite positive graph parameter measure. -/
theorem actualGraphChild_energy_ofReal {S : Set E}
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a R M₁ M₂ : ℝ)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b₁ b₂ : DirectionSphere E→S→ℂ)
    (hb₁ : Measurable (fun p : DirectionSphere E×S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E×S => b₂ p.1 p.2))
    (hm₁ : ∀ w x, ‖b₁ w x‖≤1) (hm₂ : ∀ w x, ‖b₂ w x‖≤1)
    (α : Measure (ActualGraphAngles E)) [IsFiniteMeasure α] :
    (∫⁻ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/((M₁*M₂:ℝ):ℂ)‖ₑ^2
      ∂actualGraphParameterMeasure α) =
    ENNReal.ofReal (∫ z, ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/((M₁*M₂:ℝ):ℂ)‖^2
      ∂actualGraphParameterMeasure α) := by
  let ρ := actualGraphParameterMeasure α
  letI : IsFiniteMeasure ρ := actualGraphParameterMeasure_finite α
  let F := fun z => actualGraphChild Ψ a R μ ν b₁ b₂ z/((M₁*M₂:ℝ):ℂ)
  have hF : Measurable F := (actualGraphChild_measurable hU hΨ a R hdom μ ν b₁ b₂ hb₁ hb₂).div_const _
  have hFb (z) : ‖F z‖≤(μ.real univ*ν.real univ)/|(M₁*M₂:ℝ)| := by
    change ‖actualGraphChild Ψ a R μ ν b₁ b₂ z/((M₁*M₂:ℝ):ℂ)‖≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact actualGraphChild_norm_le Ψ a R μ ν b₁ b₂ hm₁ hm₂ z
  have hInt : Integrable (fun z => ‖F z‖^2) ρ := by
    apply (integrable_const (((μ.real univ*ν.real univ)/|(M₁*M₂:ℝ)|)^2)).mono'
      (hF.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hFb z) 2
  change (∫⁻ z, ‖F z‖ₑ^2 ∂ρ)=ENNReal.ofReal (∫ z, ‖F z‖^2 ∂ρ)
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun z => sq_nonneg _))]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

end
end Falconer
