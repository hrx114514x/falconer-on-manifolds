import Falconer.ActualLowNamedHighBandBridge
import Falconer.ActualShellAtoGraph
import Falconer.ActualShellCellBorel
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Exact physical endpoints of the normalized A pair cells. -/
def actualLowPhysicalLeftCoord (p : ℝ×ℝ×E×E) (h₁ : p.1≠0) (h₂ : p.2.1≠0) : E≃ᵐ E :=
  (shellGraphLeftCoord p h₂).trans (shellGraphAffine 0 p.1 h₁)
def actualLowPhysicalRightCoord (p : ℝ×ℝ×E×E) (h₁ : p.1≠0) (h₂ : p.2.1≠0) : E≃ᵐ E :=
  (shellGraphRightCoord p h₂).trans (shellGraphAffine 0 p.1 h₁)
theorem actualLowPhysicalLeftCoord_apply (p : ℝ×ℝ×E×E) (h₁ : p.1≠0) (h₂ : p.2.1≠0) (x : E) :
    actualLowPhysicalLeftCoord p h₁ h₂ x=p.1 • (p.2.2.1+p.2.1 • x) := by
  change (0:E)+p.1 • (shellGraphLeftCoord p h₂ x)=_
  rw [zero_add,shellGraphLeftCoord_apply]
theorem actualLowPhysicalRightCoord_apply (p : ℝ×ℝ×E×E) (h₁ : p.1≠0) (h₂ : p.2.1≠0) (x : E) :
    actualLowPhysicalRightCoord p h₁ h₂ x=p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+x)) := by
  change (0:E)+p.1 • (shellGraphRightCoord p h₂ x)=_
  rw [zero_add,shellGraphRightCoord_apply]
/-- The exact positive physical target of the named low law agrees
with the normalized A theorem's target. All changes are pushforwards
of the original endpoint model measures by the exact affine cell maps.
The same phase parameter, distances, and actual symbols appear. -/
theorem actualLowNamedTarget_eq_normalizedA {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t i n : ℕ) (M : ℝ)
    (D : E×E→ℝ) (hD : Measurable D)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : E×E→DirectionSphere E) (hw : Measurable w)
    (p : ℝ×ℝ×E×E) (h₁ : p.1≠0) (h₂ : p.2.1≠0)
    (hscale : (p.1*p.2.1)⁻¹=(2:ℝ)^a)
    (Dframe : FixedFrameMorseParameter E→ℝ) (hDf : Measurable Dframe)
    (w₀ : FixedFrameMorseParameter E→E) (hw₀ : Measurable w₀)
    (hgeom : ∀ x∈SuffixParent b o C₀ P, ∀ y∈SuffixParent b o C₀ Q,
      let r := shellCellFrame p ((actualLowPhysicalLeftCoord p h₁ h₂).symm x,(actualLowPhysicalRightCoord p h₁ h₂).symm y)
      Dframe r=D (x,y) ∧ w₀ r=(w (x,y):E))
    (r : ℝ) :
    let X := SuffixParent b o C₀ P
    let Y := SuffixParent b o C₀ Q
    let L := actualLowPhysicalLeftCoord p h₁ h₂
    let R := actualLowPhysicalRightCoord p h₁ h₂
    let μ := (shellModelMeasure ρ X M).map L.symm
    let ν := (shellModelMeasure ρ Y M).map R.symm
    let a₁ := fun z : E×E => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (L z.1,z.2):ℂ)
    let a₂ := fun z : E×E => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (R z.1,z.2):ℂ)
    shellPhysicalTargetAggregate (shellModelMeasure ρ X M) (shellModelMeasure ρ Y M) D
      (fun z => (actualLowPhysicalPairMask N b o C₀ A q a t i F pole w z:ℂ)) n ((2:ℝ)^a) r =
    shellPhysicalTargetAggregate μ ν (fun z => Dframe (shellCellFrame p z))
      (fun z => a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z))))
      n ((p.1*p.2.1)⁻¹) r := by
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let L := actualLowPhysicalLeftCoord p h₁ h₂
  let R := actualLowPhysicalRightCoord p h₁ h₂
  let μ := shellModelMeasure ρ X M
  let ν := shellModelMeasure ρ Y M
  haveI : IsFiniteMeasure μ := shellModelMeasure_finite ρ X M
  haveI : IsFiniteMeasure ν := shellModelMeasure_finite ρ Y M
  let a₁ := fun z : E×E => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (L z.1,z.2):ℂ)
  let a₂ := fun z : E×E => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (R z.1,z.2):ℂ)
  let e : E×E→E×E := Prod.map L.symm R.symm
  have he : Measurable e := L.symm.measurable.prodMap R.symm.measurable
  have hₐ := actualLowPhysicalEndpointMask_measurable N b o C₀ A q a t i F pole
  have ha₁ : Measurable a₁ :=
    Complex.continuous_ofReal.measurable.comp (hₐ.comp ((L.measurable.comp measurable_fst).prodMk measurable_snd))
  have ha₂ : Measurable a₂ :=
    Complex.continuous_ofReal.measurable.comp (hₐ.comp ((R.measurable.comp measurable_fst).prodMk measurable_snd))
  let DD := fun z => Dframe (shellCellFrame p z)
  let AA := fun z : E×E => a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))
  have hDD : Measurable DD := hDf.comp (shellCellFrame_measurable p)
  have hAA : Measurable AA := shellCell_stationary_symbol_measurable p w₀ hw₀ a₁ a₂ ha₁ ha₂
  let target := fun z => shellPhysicalDistanceTarget n ((2:ℝ)^a) r (DD z) (AA z)
  have htarget : Measurable target := by
    unfold target shellPhysicalDistanceTarget realPhaseExp
    fun_prop
  have hXc : μ Xᶜ=0 := by
    have hx : MeasurableSet X := suffixPhysicalCube_measurable b o _
    change (ENNReal.ofReal M⁻¹ • ρ.restrict X) Xᶜ=0
    rw [Measure.smul_apply,Measure.restrict_apply hx.compl,compl_inter_self,measure_empty,smul_eq_mul,mul_zero]
  have hYc : ν Yᶜ=0 := by
    have hy : MeasurableSet Y := suffixPhysicalCube_measurable b o _
    change (ENNReal.ofReal M⁻¹ • ρ.restrict Y) Yᶜ=0
    rw [Measure.smul_apply,Measure.restrict_apply hy.compl,compl_inter_self,measure_empty,smul_eq_mul,mul_zero]
  have hXY : ∀ᵐ z ∂μ.prod ν, z∈X×ˢY := ae_iff.mpr (Measure.measure_prod_compl_eq_zero hXc hYc)
  rw [hscale]
  change (∫ z, shellPhysicalDistanceTarget n ((2:ℝ)^a) r (D z)
    (actualLowPhysicalPairMask N b o C₀ A q a t i F pole w z:ℂ) ∂μ.prod ν) =
      ∫ z,target z ∂(μ.map L.symm).prod (ν.map R.symm)
  rw [Measure.map_prod_map μ ν L.symm.measurable R.symm.measurable,
    integral_map he.aemeasurable htarget.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hXY] with z hz
  obtain ⟨hD',hw'⟩ := hgeom z.1 hz.1 z.2 hz.2
  unfold target DD AA e a₁ a₂
  have hD'' : Dframe (shellCellFrame p (Prod.map L.symm R.symm z))=D z := hD'
  have hw'' : w₀ (shellCellFrame p (Prod.map L.symm R.symm z))=(w z:E) := hw'
  rw [hD'',hw'']
  simp [actualLowPhysicalPairMask,Prod.map_apply,Complex.ofReal_mul]
end
end Falconer
