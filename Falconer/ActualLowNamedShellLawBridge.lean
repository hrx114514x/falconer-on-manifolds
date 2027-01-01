import Falconer.ActualLowPhysicalEndpointMask
import Falconer.ActualShellAHighBudget
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
/-- Transporting a pullback density commutes exactly with the
original measure map. -/
theorem actualLow_map_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (f : X→Y) (hf : Measurable f) (u : Y→ℝ≥0∞) (hu : Measurable u) :
    (m.withDensity (u∘f)).map f = (m.map f).withDensity u := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hu hf]
  rfl
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Stationary product of the two actual original endpoint masks,
on the physical chart and the same actual positive touching angle. -/
def actualLowPhysicalPairMask {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (z : E×E) : ℝ :=
  actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (z.1,w z)*
  actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (z.2,w z)
theorem actualLowPhysicalPairMask_measurable {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (hw : Measurable w) :
    Measurable (actualLowPhysicalPairMask N b o C₀ A q a t i F pole w) := by
  unfold actualLowPhysicalPairMask
  exact ((actualLowPhysicalEndpointMask_measurable N b o C₀ A q a t i F pole).comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp hw))).mul
      ((actualLowPhysicalEndpointMask_measurable N b o C₀ A q a t i F pole).comp
      (measurable_snd.prodMk (measurable_subtype_coe.comp hw)))
theorem actualLowPhysicalPairMask_nonneg {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (z : E×E) :
    0≤actualLowPhysicalPairMask N b o C₀ A q a t i F pole w z := by
  exact mul_nonneg (actualLowPhysicalEndpointMask_bounds N b o C₀ A q a t i F pole z.1 (w z)).1
    (actualLowPhysicalEndpointMask_bounds N b o C₀ A q a t i F pole z.2 (w z)).1
/-- Exact original weighted positive law in the named low transition,
after the ambient original pair inclusion, is the same law as A's
physical stationary target, with both model masses M. -/
theorem actualLowNamedLaw_eq_shellPositiveDistanceLaw {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t i n : ℕ) (M : ℝ)
    (D : E×E→ℝ) (hD : Measurable D)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : E×E→DirectionSphere E) (hw : Measurable w) :
    let X := SuffixParent b o C₀ P
    let Y := SuffixParent b o C₀ Q
    let μ := ρ.comap ((↑):X→E)
    let ν := ρ.comap ((↑):Y→E)
    let D' := fun xy : X×Y=>D (xy.1,xy.2)
    let w' := fun xy : X×Y=>w (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w')
    m.map D' = shellPositiveDistanceLaw (ρ.restrict X) (ρ.restrict Y) D
      (actualLowPhysicalPairMask N b o C₀ A q a t i F pole w) n ((2:ℝ)^a) M M := by
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  let e : X×Y→E×E := Prod.map Subtype.val Subtype.val
  have he : Measurable e := measurable_subtype_coe.prodMap measurable_subtype_coe
  let B := actualLowPhysicalPairMask N b o C₀ A q a t i F pole w
  let W := fun z : E×E => ENNReal.ofReal ((((2:ℝ)^a*D z)^(-(n:ℝ)/2))*B z/(M*M))
  have hB : Measurable B := actualLowPhysicalPairMask_measurable N b o C₀ A q a t i F pole w hw
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (((measurable_const.mul hD).pow_const _).mul hB |>.div_const _)
  let D' := fun xy : X×Y=>D (xy.1,xy.2)
  let w' := fun xy : X×Y=>w (xy.1,xy.2)
  let u := actualLowOriginalDensity A q a t i n M D' F pole
    (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w'
  have hu : u=W∘e := by
    funext xy
    unfold u actualLowOriginalDensity W B actualLowPhysicalPairMask
    rw [actualLowFullMask_eq_physical b o C₀ P Q A q a t i F pole w' xy]
    simp only [Function.comp_apply,e,Prod.map_apply,w',D',pow_two]
    rfl
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  have hmap : (μ.prod ν).map e=(ρ.restrict X).prod (ρ.restrict Y) := by
    change (μ.prod ν).map (Prod.map Subtype.val Subtype.val) = _
    rw [←Measure.map_prod_map μ ν measurable_subtype_coe measurable_subtype_coe,
      show μ.map Subtype.val=ρ.restrict X from map_comap_subtype_coe (suffixPhysicalCube_measurable b o _) ρ,
      show ν.map Subtype.val=ρ.restrict Y from map_comap_subtype_coe (suffixPhysicalCube_measurable b o _) ρ]
  change ((μ.prod ν).withDensity u).map D' = shellPositiveDistanceLaw (ρ.restrict X) (ρ.restrict Y) D B n ((2:ℝ)^a) M M
  rw [hu,show D'=D∘e from rfl,←Measure.map_map hD he,actualLow_map_withDensity _ e he W hW,hmap]
  rfl
end
end Falconer
