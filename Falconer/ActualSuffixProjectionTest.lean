import Falconer.ActualSuffixWitnessRectangles
import Falconer.ActualSuffixCellLaw

open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
open TranslatedBinCollision

/-- The selected right-hand descriptor is indeed in the original full
test list; its actual anchor is the witness's depth-p prefix. -/
theorem actual_suffix_selected_projection
    {E : Type} {X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d N : ℕ} (A : ℕ→ℝ) {q a t p i : ℕ}
    (hq : 0<q) (ht : t≤N) (hwidth : a+100*q<t)
    (hp : IsSelectedRepresentative A q N a t p) (hs : a+t<2*p)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (leafX : X → FrostmanCube.GridLeaf d N)
    (leafY : Y → FrostmanCube.GridLeaf d N)
    (w : X×Y → DirectionSphere E) (xy : X×Y)
    (hwit : xy∈actualSuffixTestRelation A q a t i F leafX leafY w) :
    w xy ∈ F.good i ((p,t-p,true),(leafY xy.2).val.take p) := by
  have hdesc := (mem_listedMaskDescriptors_iff A q N a t (p,t-p,true)).2
    ((selected_full_descriptor hq ht hwidth hp).2 hs)
  exact (hwit _ hdesc).2

/-- Projection collision of the actual second-cell subtype equals
the full original conditional-pair event, at the same physical covector. -/
theorem suffix_projection_original_event
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasure ν] (Y : Set E) (hY : MeasurableSet Y)
    (D : E →L[ℝ] ℝ) (z : E) (e : ℝ) :
    let ν' := ν.comap ((↑):Y→E)
    let proj := fun y : Y => -(D ((y:E)-z))
    (ν'.prod ν') (Prod.map proj proj ⁻¹' collision e 1 0) =
      (ν.prod ν) {xy ∈ Y×ˢY | |D (xy.1-xy.2)|≤e} := by
  dsimp only
  let ν' := ν.comap ((↑):Y→E)
  let Q : Set (E×E) := {xy | |D (xy.1-xy.2)|≤e}
  have hQ : MeasurableSet Q := (D.continuous.measurable.comp
    (measurable_fst.sub measurable_snd)).abs measurableSet_Iic
  have H : (ν'.prod ν') (Prod.map ((↑):Y→E) ((↑):Y→E) ⁻¹' Q) =
      ((ν.restrict Y).prod (ν.restrict Y)) Q := by
    rw [← map_comap_subtype_coe hY ν, Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
      Measure.map_apply (measurable_subtype_coe.prodMap measurable_subtype_coe) hQ]
  rw [Measure.prod_restrict] at H
  have heq : Prod.map (fun y : Y => -(D ((y:E)-z))) (fun y : Y => -(D ((y:E)-z))) ⁻¹'
      collision e 1 0 = Prod.map ((↑):Y→E) ((↑):Y→E) ⁻¹' Q := by
    ext xy
    change |-(D ((xy.1:E)-z))-(-(D ((xy.2:E)-z)))-0|≤1*e ↔ |D ((xy.1:E)-(xy.2:E))|≤e
    simp only [map_sub,sub_zero,one_mul]
    rw [show -(D (xy.1:E)-D z) - -(D (xy.2:E)-D z) =
      -(D (xy.1:E)-D (xy.2:E)) by ring,abs_neg]
  rw [heq,H,Measure.restrict_apply hQ]
  congr 1
  ext xy
  exact and_comm

/-- The manuscript wide test interval contains the unit fine collision interval. -/
theorem suffix_projection_unit_le_width {R σ J i : ℝ} (hR : 1≤R)
    (hσ : 0≤σ) (hJ : 0<J) (hi : i≤J) (t : ℕ) :
    (2:ℝ)^(-(t:ℝ))≤directionTestWidth R σ J i t := by
  have h₁ : 1≤2-i/J := by
    have H : i/J≤1 := (div_le_iff₀ hJ).2 (by simpa using hi)
    linarith
  have h₂ : 1≤R^(500*σ) := Real.one_le_rpow hR (by positivity)
  unfold directionTestWidth
  calc
    _ = 1*(2:ℝ)^(-(t:ℝ))*1 := by ring
    _ ≤ _ := by gcongr

/-- A full original conditional test at any wider bandwidth gives
the exact local projected cost in the measured suffix transition. -/
theorem suffix_projection_test_cost
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasure ν] (Y : Set E) (hY : MeasurableSet Y)
    (D : E →L[ℝ] ℝ) (z : E) (e W : ℝ) (heW : e≤W) (Q : ℝ) (hQ : 0≤Q)
    (hgood : (ν.prod ν) {xy ∈ Y×ˢY | |D (xy.1-xy.2)|≤W} ≤
      ENNReal.ofReal (Q*(ν Y).toReal^2)) :
    let ν' := ν.comap ((↑):Y→E)
    let proj := fun y : Y => -(D ((y:E)-z))
    ((ν'.prod ν') (Prod.map proj proj ⁻¹' collision e 1 0)).toReal ≤
      Q*(ν' univ).toReal^2 := by
  dsimp only
  rw [suffix_projection_original_event ν Y hY D z e]
  have hmass : (ν.comap ((↑):Y→E)) univ = ν Y := by
    rw [comap_subtype_coe_apply hY,Set.image_univ,Subtype.range_coe]
  rw [hmass]
  have H : (ν.prod ν) {xy ∈ Y×ˢY | |D (xy.1-xy.2)|≤e} ≤
      ENNReal.ofReal (Q*(ν Y).toReal^2) := by
    refine (measure_mono ?_).trans hgood
    intro xy hxy
    exact ⟨hxy.1,hxy.2.trans heW⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end
end Falconer
