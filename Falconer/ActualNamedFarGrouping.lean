import Falconer.ActualNamedFarOriginal
import Falconer.ActualNamedFarRaw
import Falconer.ActualFarCellEnergySum

open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- One actual fine quadruple, in internal-source-pair and
internal-target-pair order. -/
def actualNamedFarFineRect (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E)
    (h : ℝ) (X Y : Set E) (z : FarCoarseQuad d) : Set ((E×E)×(E×E)) :=
  (nearShellCell b o₁ h X z.1.1 ×ˢ nearShellCell b o₁ h X z.2.1) ×ˢ
  (nearShellCell b o₂ h Y z.1.2 ×ˢ nearShellCell b o₂ h Y z.2.2)

theorem actualNamedFarFineRect_measurable (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) {h : ℝ} (hh : 0<h) (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (z : FarCoarseQuad d) :
    MeasurableSet (actualNamedFarFineRect b o₁ o₂ h X Y z) :=
  ((nearShellCell_measurable b o₁ hh hX _).prod (nearShellCell_measurable b o₁ hh hX _)).prod
    ((nearShellCell_measurable b o₂ hh hY _).prod (nearShellCell_measurable b o₂ hh hY _))

theorem actualNamedFarFineRect_disjoint (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (X Y : Set E) (Q : Finset (FarCoarseQuad d)) :
    Set.PairwiseDisjoint (↑Q) (actualNamedFarFineRect b o₁ o₂ h X Y) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro p hp hp'
  have hi₁ : nearShellAddress b o₁ h p.1.1=i.1.1 := hp.1.1.2
  have hi₂ : nearShellAddress b o₁ h p.1.2=i.2.1 := hp.1.2.2
  have hi₃ : nearShellAddress b o₂ h p.2.1=i.1.2 := hp.2.1.2
  have hi₄ : nearShellAddress b o₂ h p.2.2=i.2.2 := hp.2.2.2
  have hj₁ : nearShellAddress b o₁ h p.1.1=j.1.1 := hp'.1.1.2
  have hj₂ : nearShellAddress b o₁ h p.1.2=j.2.1 := hp'.1.2.2
  have hj₃ : nearShellAddress b o₂ h p.2.1=j.1.2 := hp'.2.1.2
  have hj₄ : nearShellAddress b o₂ h p.2.2=j.2.2 := hp'.2.2.2
  exact hij (Prod.ext (Prod.ext (hi₁.symm.trans hj₁) (hi₃.symm.trans hj₃))
    (Prod.ext (hi₂.symm.trans hj₂) (hi₄.symm.trans hj₄)))

/-- The raw named edge is an integral on exactly its original
half-open fine rectangle. The same original class fourfold product
measure is used for every fine edge. -/
theorem shellNamedFarRaw_originalIntegral {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a R : ℝ) (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0<h)
    (z : FarCoarseQuad d) :
    shellNamedFarRawEdge S F G μ ν X Y Ψ a R b₁ b₂ b o₁ o₂ h z.1 z.2 =
      ∫ p in actualNamedFarFineRect b o₁ o₂ h X Y z,
        shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ R (volume : Measure E).toSphere (volume : Measure E).toSphere p
        ∂(μ.prod μ).prod (ν.prod ν) := by
  unfold shellNamedFarRawEdge
  rw [actualGraphFourTransforms_original_internal_pairs hS F G μ ν
    (nearShellCell b o₁ h X z.1.1) (nearShellCell b o₁ h X z.2.1)
    (nearShellCell b o₂ h Y z.1.2) (nearShellCell b o₂ h Y z.2.2)
    (nearShellCell_measurable b o₁ hh hX _) (nearShellCell_measurable b o₁ hh hX _)
    (nearShellCell_measurable b o₂ hh hY _) (nearShellCell_measurable b o₂ hh hY _)
    (fun x hx=>hXS x hx.1) (fun x hx=>hXS x hx.1) (fun y hy=>hYS y hy.1) (fun y hy=>hYS y hy.1)
    hU hΨ a R hdom Φ₁ Φ₂ b₁ b₂ hb₁ hb₂ hB₁ hB₂
    (fun w x hx=>hP₁ w x (hx.elim And.left And.left))
    (fun w y hy=>hP₂ w y (hy.elim And.left And.left))]
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
  rfl

/-- Fine subrectangles grouped into a coarse rectangle are counted
only once, even if the fine partition crosses a dyadic boundary.
The exact bound is before any stationary-phase estimate. -/
theorem actualNamedFar_fineGroup_bound
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0<h)
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (μ ν : Measure E) (Q : Finset (FarCoarseQuad d))
    (W : Set ((E×E)×(E×E))) (K : (E×E)×(E×E)→ℂ)
    (hQ : ∀ z∈Q, actualNamedFarFineRect b o₁ o₂ h X Y z⊆W) :
    ‖∑ z∈Q, ∫ p in actualNamedFarFineRect b o₁ o₂ h X Y z, K p ∂(μ.prod μ).prod (ν.prod ν)‖ₑ ≤
      ∫⁻ p in W, ‖K p‖ₑ ∂(μ.prod μ).prod (ν.prod ν) := by
  let ρ := (μ.prod μ).prod (ν.prod ν)
  let S := actualNamedFarFineRect b o₁ o₂ h X Y
  let I := fun z => ∫ p in S z,K p ∂ρ
  calc
    _ ≤ ∑ z∈Q, ‖I z‖ₑ := by
      simp only [← ofReal_norm_eq_enorm,← ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ z∈Q, ∫⁻ p in S z,‖K p‖ₑ ∂ρ :=
      Finset.sum_le_sum fun z _ => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ p in ⋃ z∈Q,S z,‖K p‖ₑ ∂ρ :=
      (lintegral_biUnion_finset (actualNamedFarFineRect_disjoint b o₁ o₂ h X Y Q)
        (fun z _=>actualNamedFarFineRect_measurable b o₁ o₂ hh X Y hX hY z) _).symm
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ (iUnion₂_subset hQ)) le_rfl

end
end Falconer
