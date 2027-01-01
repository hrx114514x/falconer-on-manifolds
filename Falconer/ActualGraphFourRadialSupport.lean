import Falconer.ActualGraphFourTransform
import Falconer.ActualGraphFourTransformRadial

open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A true angular cap cutoff may be moved to the angular measure for
radial rejection, with no change to the original four-transform edge. -/
theorem actualGraphFourTransforms_restrict_angles {S : Set E}
    (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (α : Measure (ActualGraphAngles E)) [SFinite α] (μ₁ μ₂ ν₁ ν₂ : Measure S)
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (A : Set (ActualGraphAngles E)) (hA : MeasurableSet A)
    (hw : ∀ q∉A, w q=0) :
    actualGraphFourTransforms ψ e R α μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ =
      actualGraphFourTransforms ψ e R (α.restrict A) μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ := by
  unfold actualGraphFourTransforms
  rw [← Measure.restrict_univ (μ := volume.restrict (Ioc (1/4:ℝ) 4)),Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have h : p.1∉A := by simpa only [mem_prod,mem_univ,and_true] using hp
  simp [hw p.1 h]

theorem actualGraphFourTransforms_radial_restriction_mass
    {S : Set E} {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} (hI : IsCompact I) (hS : IsCompact S)
    (hcS : Convex ℝ S) (hdom : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U) :
    ∃ M ≥ (0:ℝ), ∀ (α : Measure (ActualGraphAngles E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
      [IsFiniteMeasure α] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
      [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (J : ℕ),
      ∀ e∈I, ∀ q₁₀ q₂₀ : DirectionSphere E,
      ∀ x₁₀ y₁₀ x₂₀ y₂₀ : S,
      ∀ (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ),
      Measurable w →
      Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2) →
      (∀ q, ‖w q‖ ≤ 1) → (∀ q x, ‖b₁ q x‖ ≤ 1) → (∀ q x, ‖b₂ q x‖ ≤ 1) →
      (∀ q x, ‖c₁ q x‖ ≤ 1) → (∀ q x, ‖c₂ q x‖ ≤ 1) →
      ∀ {R τ s ρ₁ ρ₂ δ₁ δ₂ : ℝ}, 0 < R → 0 < τ →
      0 ≤ s → 0 ≤ ρ₁ → 0 ≤ ρ₂ → 0 ≤ δ₁ → 0 ≤ δ₂ →
      ‖e • (x₁₀:E)-e • (y₁₀:E)‖≤ρ₁ →
      ‖e • (x₂₀:E)-e • (y₂₀:E)‖≤ρ₂ →
      M*(4*s+ρ₁*δ₁+ρ₂*δ₂)≤τ/2 →
      τ < |actualGraphScalarSum ψ e q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀| →
      (∀ q, w q≠0 → dist q.1 q₁₀≤δ₁ ∧ dist q.2 q₂₀≤δ₂) →
      (∀ᵐ z ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂),
        ‖e • (z.1.1:E)-e • (x₁₀:E)‖≤s ∧
        ‖e • (z.2.1:E)-e • (y₁₀:E)‖≤s ∧
        ‖e • (z.1.2:E)-e • (x₂₀:E)‖≤s ∧
        ‖e • (z.2.2:E)-e • (y₂₀:E)‖≤s) →
      ‖actualGraphFourTransforms ψ e R α μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂‖ ≤
        α.real univ * ((μ₁.real univ*μ₂.real univ)*(ν₁.real univ*ν₂.real univ)) *
          (graphRadialCutoffConstant J/(R*(τ/2))^J) := by
  obtain ⟨M,hM,HM⟩ := actualGraphFourTransforms_radial_rejection_uniform hU hψ hI hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro α μ₁ μ₂ ν₁ ν₂ iα iμ₁ iμ₂ iν₁ iν₂ J e he q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀
    w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂ hwB hb₁B hb₂B hc₁B hc₂B
    R τ s ρ₁ ρ₂ δ₁ δ₂ hR hτ hs hρ₁ hρ₂ hδ₁ hδ₂ hpair₁ hpair₂ hbudget hfail hcap hclose
  let A := closedBall q₁₀ δ₁ ×ˢ closedBall q₂₀ δ₂
  have hA : MeasurableSet A := measurableSet_closedBall.prod measurableSet_closedBall
  have hwA : ∀ q∉A, w q=0 := by
    intro q hq; by_contra hn; exact hq (by simpa only [A,mem_prod,mem_closedBall] using hcap q hn)
  rw [actualGraphFourTransforms_restrict_angles ψ e R α μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ A hA hwA]
  let μ := (μ₁.prod μ₂).prod (ν₁.prod ν₂)
  have h₁ : ∀ᵐ z ∂(α.restrict A).prod μ, z.1∈A :=
    (Measure.quasiMeasurePreserving_fst (μ:=α.restrict A) (ν:=μ)).tendsto_ae.eventually (ae_restrict_mem hA)
  have h₂ : ∀ᵐ z ∂(α.restrict A).prod μ,
        ‖e • (z.2.1.1:E)-e • (x₁₀:E)‖≤s ∧ ‖e • (z.2.2.1:E)-e • (y₁₀:E)‖≤s ∧
        ‖e • (z.2.1.2:E)-e • (x₂₀:E)‖≤s ∧ ‖e • (z.2.2.2:E)-e • (y₂₀:E)‖≤s :=
    (Measure.quasiMeasurePreserving_snd (μ:=α.restrict A) (ν:=μ)).tendsto_ae.eventually hclose
  have h := HM (α.restrict A) μ₁ μ₂ ν₁ ν₂ J e he q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀
    w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂ hwB hb₁B hb₂B hc₁B hc₂B
    hR hτ hs hρ₁ hρ₂ hδ₁ hδ₂ hpair₁ hpair₂ hbudget hfail (by
      filter_upwards [h₁,h₂] with z hz hx
      exact ⟨hz.1,hz.2,hx⟩)
  rw [← univ_prod_univ (α:=ActualGraphAngles E) (β:=ActualGraphPoints S),measureReal_prod_prod,
    measureReal_prod_four_univ] at h
  refine h.trans ?_
  have hA' : (α.restrict A).real univ ≤ α.real univ := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ A)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity))
    (div_nonneg (graphRadialCutoffConstant_nonneg J) (by positivity))
end
end Falconer
