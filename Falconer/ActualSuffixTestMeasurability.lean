import Falconer.ActualSuffixProjectionGap

open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- A genuine original projection test good set is Borel when its
actual covector is continuous on the sphere. -/
theorem suffixOriginalProjectionTests_good_measurable
    (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (ρ : Measure E) [IsFiniteMeasure ρ] (R σ J c : ℝ) (hc : 0<c) (Q : ℕ→ℕ→ℝ)
    (hodd : ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ b o C j (-w) =
      -suffixProjectionCovector Φ b o C j w)
    (hgap : ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
      ∀ xy∈suffixProjectionDomain b o C j,
      ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j)
    (i : ℕ) (j : SuffixAnchorIndex d)
    (hcont : Continuous (suffixProjectionCovector Φ b o C j)) :
    MeasurableSet ((suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap).good i j) := by
  let S := {p : DirectionSphere E × (E×E) | p.2∈suffixProjectionDomain b o C j ∧
    ‖suffixProjectionCovector Φ b o C j p.1 (p.2.1-p.2.2)‖≤suffixProjectionWidth R σ J i j}
  have hdom : MeasurableSet (suffixProjectionDomain b o C j) := by
    unfold suffixProjectionDomain
    split
    · exact (suffixPhysicalCube_measurable b o _).prod (suffixPhysicalCube_measurable b o _)
    · exact MeasurableSet.empty
  have hfun : Continuous (fun p : DirectionSphere E × (E×E) =>
      suffixProjectionCovector Φ b o C j p.1 (p.2.1-p.2.2)) :=
    (hcont.comp continuous_fst).clm_apply ((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd))
  have hS : MeasurableSet S := (hdom.preimage measurable_snd).inter
    (hfun.norm.measurable measurableSet_Iic)
  have HM : Measurable (fun w : DirectionSphere E => (ρ.prod ρ) (Prod.mk w ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  exact measurableSet_le HM measurable_const

/-- Both parts of the actual mixed family are measurable once the
original projection and parallel tests are measurable. -/
theorem suffixMixedTests_good_measurable
    (P T : FullAnchorTests (SuffixAnchorIndex d) E) (i : ℕ) (j : SuffixAnchorIndex d)
    (hP : MeasurableSet (P.good i j)) (hT : MeasurableSet (T.good i j)) :
    MeasurableSet ((suffixMixedTests P T).good i j) := by
  change MeasurableSet (if j.1.2.2 then T.good i j else P.good i j)
  split <;> assumption


/-- The compact original same-phase covector is continuous at every
actual original descendant centre. -/
theorem suffixProjectionCovector_continuous_actual
    (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (O U : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hroot : suffixPhysicalCube b o C⊆U)
    (hunit : ∀ w:E, ‖w‖=1 → w∈O) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU))
    (j : SuffixAnchorIndex d) :
    Continuous (suffixProjectionCovector Φ b o C j) := by
  let F := fun p : E×E => fderiv ℝ (fun z => Φ (p.1,z)) p.2
  let z := suffixPhysicalCentre b o (C.descend j.2)
  have hF : ContDiffOn ℝ ∞ F (O×ˢU) := smoothPatch_partial_right_smooth Φ (hO.prod hU) hΦ
  have hz : z∈U := hroot (C.descend_subset j.2 (suffixPhysicalCentre_mem b o _))
  exact hF.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun w => ⟨hunit w (mem_sphere_zero_iff_norm.mp w.property),hz⟩)

/-- Finite original parallel-test good sets are Borel from continuous
actual candidate differences, even when the full count has jumps. -/
theorem fullAnchorParallelTests_good_measurable
    {I L V : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V]
    (candidates : I→Finset L) (F : I→DirectionSphere E→L→V)
    (W : ℕ→I→ℝ) (threshold : I→ℝ≥0∞)
    (r : I→ℝ) (hr : ∀ i, 0<r i)
    (hodd : ∀ i (w : DirectionSphere E) l, F i (-w) l = -F i w l)
    (hgap : ∀ n i (w v : DirectionSphere E), dist w v<4*r i →
      ∀ l∈candidates i, ‖F i v l-F i w l‖≤W n i-W (n+1) i)
    (n : ℕ) (i : I) (hcont : ∀ l∈candidates i, Continuous (fun w => F i w l)) :
    MeasurableSet ((fullAnchorParallelTests candidates F W threshold r hr hodd hgap).good n i) := by
  change MeasurableSet {w | parallelTestCount (candidates i)
      (fun l => {v | ‖F i v l‖≤W n i}) w≤threshold i}
  apply measurableSet_le _ measurable_const
  unfold parallelTestCount
  exact Finset.measurable_sum _ (fun l hl =>
    measurable_const.indicator ((hcont l hl).norm.measurable measurableSet_Iic))


/-- Finite anchor lookup of original Borel good sets remains Borel. -/
theorem suffixPrefix_good_measurable
    {X : Type*} [MeasurableSpace X] {N : ℕ}
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (i : ℕ) (desc : MaskDescriptor)
    (leaf : X→FrostmanCube.GridLeaf d N) (w : X→DirectionSphere E) (hw : Measurable w)
    (hleaf : ∀ z, MeasurableSet {x | suffixDepthPrefix (p:=desc.1) (leaf x)=z})
    (hgood : ∀ z, MeasurableSet (F.good i (desc,z))) :
    MeasurableSet {x | w x∈F.good i (desc,(leaf x).val.take desc.1)} := by
  have he : {x | w x∈F.good i (desc,(leaf x).val.take desc.1)} =
      ⋃ z : SuffixDepthPrefix d N desc.1,
        {x | suffixDepthPrefix (p:=desc.1) (leaf x)=z} ∩ w ⁻¹' (F.good i (desc,z.val)) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨suffixDepthPrefix (p:=desc.1) (leaf x),rfl,hx⟩
    · intro hx
      obtain ⟨z,hz,hx⟩ := mem_iUnion.mp hx
      have H : (leaf x).val.take desc.1=z.val := congrArg Subtype.val hz
      change w x∈F.good i (desc,z.val) at hx
      change w x∈F.good i (desc,(leaf x).val.take desc.1)
      simpa only [H] using hx
  rw [he]
  haveI : Fintype (SuffixDepthPrefix d N desc.1) := Fintype.ofFinite _
  exact MeasurableSet.iUnion (fun z => (hleaf z).inter ((hgood _).preimage hw))

/-- The full two-endpoint tested original relation is Borel when
the actual stationary parameter and the original anchor tests are Borel.
This is the precise hypothesis needed for the low positive measure
comparison. -/
theorem actualSuffixTestRelation_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ}
    (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (hw : Measurable w)
    (hX : ∀ desc∈listedMaskDescriptors A q N a t, ∀ z,
      MeasurableSet {x | suffixDepthPrefix (p:=desc.1) (leafX x)=z})
    (hY : ∀ desc∈listedMaskDescriptors A q N a t, ∀ z,
      MeasurableSet {y | suffixDepthPrefix (p:=desc.1) (leafY y)=z})
    (hgood : ∀ desc∈listedMaskDescriptors A q N a t, ∀ z, MeasurableSet (F.good i (desc,z))) :
    MeasurableSet (actualSuffixTestRelation A q a t i F leafX leafY w) := by
  have he : actualSuffixTestRelation A q a t i F leafX leafY w =
      ⋂ desc ∈ listedMaskDescriptors A q N a t,
      {xy : X×Y | w xy∈F.good i (desc,(leafX xy.1).val.take desc.1)} ∩
      {xy : X×Y | w xy∈F.good i (desc,(leafY xy.2).val.take desc.1)} := by
    ext xy
    simp [actualSuffixTestRelation]
  rw [he]
  exact (listedMaskDescriptors A q N a t).measurableSet_biInter (fun desc hd =>
    (suffixPrefix_good_measurable F i desc (fun xy : X×Y => leafX xy.1) w hw
      (fun z => (hX desc hd z).preimage measurable_fst) (hgood desc hd)).inter
    (suffixPrefix_good_measurable F i desc (fun xy : X×Y => leafY xy.2) w hw
      (fun z => (hY desc hd z).preimage measurable_snd) (hgood desc hd)))


/-- Measurability of the original canonical stationary direction supplied
by the original Borel Morse root, not by new selection. -/
theorem suffixActualDirection_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X→E) (g : Y→E) (hf : Measurable f) (hg : Measurable g)
    (zoom : ℝ) (w₀ : FixedFrameMorseParameter E→E) (hw₀ : Measurable w₀)
    (w : X×Y→DirectionSphere E)
    (hw : ∀ xy, (w xy:E)=w₀ (smoothPatchPhysicalMorseParameter zoom (f xy.1,g xy.2))) :
    Measurable w := by
  have H : Measurable (fun xy : X×Y => w₀ (smoothPatchPhysicalMorseParameter zoom (f xy.1,g xy.2))) :=
    hw₀.comp ((smoothPatchPhysicalMorseParameter_measurable zoom).comp (hf.prodMap hg))
  have h' : Measurable (fun xy : X×Y => (w xy:E)) := by simpa only [hw] using H
  exact h'.subtype_mk

end
end Falconer
