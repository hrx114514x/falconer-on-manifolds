import Falconer.ActualGraphChildExactSplit
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators
namespace Falconer
set_option maxHeartbeats 250000
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
theorem actualGraphEndpoint_integrable_of_bound {S : Set E}
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (a R : ℝ)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (μ : Measure S) [IsFiniteMeasure μ] (b : DirectionSphere E→S→ℂ)
    (hb : Measurable (fun p : DirectionSphere E×S => b p.1 p.2))
    (hm : ∀ q x, ‖b q x‖≤1) (q : DirectionSphere E) (r : ℝ) :
    Integrable (actualGraphEndpoint Ψ a R b q r) μ := by
  have he : Measurable (fun x : S => ((q,r),x)) := measurable_const.prodMk measurable_id
  have hj := actualGraphEndpoint_joint_measurable hU hΨ a R hdom b hb
  have hme : Measurable (actualGraphEndpoint Ψ a R b q r) := by
    have ht := hj.comp he
    simpa only [Function.comp_def] using ht
  exact (integrable_const (μ:=μ) (1:ℝ)).mono' hme.aestronglyMeasurable
    (Eventually.of_forall (actualGraphEndpoint_norm_le Ψ a R b hm q r))
/-- Exact original product grid decomposition, with integrability
derived from the actual compact chart and bounded parent symbols. -/
theorem actualGraphChild_split_bounded {S : Set E} {L D : Type}
    (s₁ : Finset L) (s₂ : Finset D) (A : L→Set S) (B : D→Set S)
    (P Q : Set S) (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hP : P=⋃ i∈s₁,A i) (hQ : Q=⋃ i∈s₂,B i)
    (hA : ∀ i∈s₁, MeasurableSet (A i)) (hB : ∀ i∈s₂, MeasurableSet (B i))
    (hAd : Set.PairwiseDisjoint (↑s₁) A) (hBd : Set.PairwiseDisjoint (↑s₂) B)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (a R : ℝ)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (b₁ b₂ : DirectionSphere E→S→ℂ)
    (hb₁ : Measurable (fun p : DirectionSphere E×S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E×S => b₂ p.1 p.2))
    (hbm₁ : ∀ q x, ‖b₁ q x‖≤1) (hbm₂ : ∀ q x, ‖b₂ q x‖≤1)
    (f : L→DirectionSphere E→S→ℂ) (g : D→DirectionSphere E→S→ℂ)
    (hf : ∀ i∈s₁, ∀ q, ∀ x∈A i, f i q x=b₁ q x)
    (hg : ∀ i∈s₂, ∀ q, ∀ x∈B i, g i q x=b₂ q x)
    (z : ActualGraphAngles E×ℝ) :
    actualGraphChild Ψ a R (μ.restrict P) (ν.restrict Q) b₁ b₂ z =
      ∑ i ∈ s₁×ˢs₂, actualGraphChild Ψ a R (μ.restrict (A i.1)) (ν.restrict (B i.2))
        (f i.1) (g i.2) z := by
  have i1 := actualGraphEndpoint_integrable_of_bound hU hΨ a R hdom μ b₁ hb₁ hbm₁ z.1.1 z.2
  have i2 := actualGraphEndpoint_integrable_of_bound hU hΨ a R hdom ν b₂ hb₂ hbm₂ z.1.2 z.2
  exact actualGraphChild_split_same_symbol s₁ s₂ A B P Q μ ν hP hQ hA hB hAd hBd Ψ a R b₁ b₂ f g hf hg z
    (fun _ _ => i1.integrableOn) (fun _ _ => i2.integrableOn)
end
end Falconer
