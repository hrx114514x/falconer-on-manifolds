import Falconer.ActualLowNamedShellLawBridge
open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The original measurable stationary angle on a physical parent
rectangle can be extended without modifying it on any original
pair, only to provide an ambient measurable target symbol. -/
theorem actualLow_parent_angle_extend {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (pole : DirectionSphere E)
    (w : SuffixParent b o C₀ P×SuffixParent b o C₀ Q→DirectionSphere E) (hw : Measurable w) :
    ∃ u : E×E→DirectionSphere E,Measurable u ∧
      ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q, u (xy.1,xy.2)=w xy := by
  have he : MeasurableEmbedding (Prod.map (Subtype.val : SuffixParent b o C₀ P→E)
      (Subtype.val : SuffixParent b o C₀ Q→E)) :=
    (MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable b o _)).prodMap
      (MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable b o _))
  obtain ⟨u,hu,heq⟩ := he.exists_measurable_extend hw (fun _=>⟨pole⟩)
  exact ⟨u,hu,fun xy=>congrFun heq xy⟩

/-- Exact Fourier-energy identity: the high remainder in the actual
low transition is the squared norm of A's original physical target,
not a separately selected measure or phase. -/
theorem actualLowNamedEnergy_eq_A {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t i n : ℕ) (M : ℝ) (hM : 0 < M)
    (D : E×E→ℝ) (hD : Measurable D) (dmin : ℝ) (hdmin : 0 < dmin)
    (hsep : ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q,dmin≤(2:ℝ)^a*D (xy.1,xy.2))
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (r : ℝ) :
    let X := SuffixParent b o C₀ P
    let Y := SuffixParent b o C₀ Q
    let μ := ρ.comap ((↑):X→E)
    let ν := ρ.comap ((↑):Y→E)
    let D' := fun xy : X×Y=>D (xy.1,xy.2)
    let w' := fun xy : X×Y=>w (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w')
    lowDistanceEnergy m D' r =
      ‖shellPhysicalTargetAggregate (shellModelMeasure ρ X M) (shellModelMeasure ρ Y M) D
        (fun z => (actualLowPhysicalPairMask N b o C₀ A q a t i F pole w z:ℂ)) n ((2:ℝ)^a) r‖^2 := by
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  let D' := fun xy : X×Y=>D (xy.1,xy.2)
  let w' := fun xy : X×Y=>w (xy.1,xy.2)
  let wgt := actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w'
  let m := (μ.prod ν).withDensity wgt
  let W := ENNReal.ofReal (dmin^(-(n:ℝ)/2)/M^2)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  have hD' : Measurable D' := hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  have hm : m≤W • (μ.prod ν) := by
    change (μ.prod ν).withDensity wgt≤_
    rw [←withDensity_const]
    apply withDensity_mono
    apply Eventually.of_forall
    intro p
    have hu := actualLowOriginalDensity_nested_bound A q a t t i n (le_refl t) M hM D' dmin hdmin
      hsep F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w' p
    refine hu.trans ?_
    by_cases hp:p∈actualSuffixTestRelation A q a t (i+1) F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w'
    · rw [indicator_of_mem hp]
    · simp [hp]
  haveI : IsFiniteMeasure (W • (μ.prod ν)) := ⟨by
    rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  let B := actualLowPhysicalPairMask N b o C₀ A q a t i F pole w
  have hB : Measurable B := actualLowPhysicalPairMask_measurable N b o C₀ A q a t i F pole w hw
  have hXc : (ρ.restrict X) Xᶜ=0 := by
    have hx : MeasurableSet X := suffixPhysicalCube_measurable b o _
    rw [Measure.restrict_apply hx.compl,compl_inter_self,measure_empty]
  have hYc : (ρ.restrict Y) Yᶜ=0 := by
    have hy : MeasurableSet Y := suffixPhysicalCube_measurable b o _
    rw [Measure.restrict_apply hy.compl,compl_inter_self,measure_empty]
  have hXY : ∀ᵐ z ∂(ρ.restrict X).prod (ρ.restrict Y), z∈X×ˢY :=
    ae_iff.mpr (Measure.measure_prod_compl_eq_zero hXc hYc)
  have hbnd : ∀ᵐ z ∂(ρ.restrict X).prod (ρ.restrict Y), 0≤D z ∧ 0≤B z := by
    filter_upwards [hXY] with z hz
    have hpos : dmin≤(2:ℝ)^a*D z := hsep (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
    exact ⟨(pos_of_mul_pos_right (hdmin.trans_le hpos) (by positivity)).le,
      actualLowPhysicalPairMask_nonneg N b o C₀ A q a t i F pole w z⟩
  have htarget := shellActualA_target_positive_law ρ ρ X Y D B hD hB n
    (P:=(2:ℝ)^a) (by positivity) hM hM hbnd r
  have hlaw : m.map D'=shellPositiveDistanceLaw (ρ.restrict X) (ρ.restrict Y) D B n ((2:ℝ)^a) M M :=
    actualLowNamedLaw_eq_shellPositiveDistanceLaw (N:=N) b o C₀ P Q ρ A q a t i n M D hD F pole w hw
  rw [←hlaw] at htarget
  have hrm : Measurable (realPhaseExp r) := by unfold realPhaseExp; fun_prop
  rw [integral_map hD'.aemeasurable hrm.aestronglyMeasurable] at htarget
  change lowDistanceEnergy m D' r = ‖shellPhysicalTargetAggregate (shellModelMeasure ρ X M) (shellModelMeasure ρ Y M)
    D (fun z=>(B z:ℂ)) n ((2:ℝ)^a) r‖^2
  rw [htarget]
  exact (shell_distance_fourier_norm_sq m D' hD' r).symm
end
end Falconer
