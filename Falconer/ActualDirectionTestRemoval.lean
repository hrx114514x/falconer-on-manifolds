import Falconer.ActualSuffixTestMeasurability

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Simultaneous removal of all bad original anchored tests on
both endpoints, restricted to the same prepared original pair set.
Each fibre is the actual original angular bad event at that endpoint.
Fubini and finite subadditivity pay the exact descriptor count, with
no independence or replacement of the prepared pair law. -/
theorem original_full_test_removal
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (hw : Measurable w)
    (hX : ∀ desc∈listedMaskDescriptors A q N a t, ∀ z,
      MeasurableSet {x | suffixDepthPrefix (p:=desc.1) (leafX x)=z})
    (hY : ∀ desc∈listedMaskDescriptors A q N a t, ∀ z,
      MeasurableSet {y | suffixDepthPrefix (p:=desc.1) (leafY y)=z})
    (hgood : ∀ desc∈listedMaskDescriptors A q N a t, ∀ z, MeasurableSet (F.good i (desc,z)))
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set (X×Y)) (hS : MeasurableSet S)
    (η₁ η₂ : ℝ≥0∞)
    (hbadX : ∀ desc∈listedMaskDescriptors A q N a t, ∀ x,
      ν {y | (x,y)∈S ∧ w (x,y)∉F.good i (desc,(leafX x).val.take desc.1)}≤η₁)
    (hbadY : ∀ desc∈listedMaskDescriptors A q N a t, ∀ y,
      μ {x | (x,y)∈S ∧ w (x,y)∉F.good i (desc,(leafY y).val.take desc.1)}≤η₂) :
    (μ.prod ν) (S \ actualSuffixTestRelation A q a t i F leafX leafY w) ≤
      ((listedMaskDescriptors A q N a t).card:ℝ≥0∞)*(μ univ*η₁+ν univ*η₂) := by
  classical
  let L := listedMaskDescriptors A q N a t
  let Bx (desc:MaskDescriptor) := {xy:X×Y | xy∈S ∧
      w xy∉F.good i (desc,(leafX xy.1).val.take desc.1)}
  let By (desc:MaskDescriptor) := {xy:X×Y | xy∈S ∧
      w xy∉F.good i (desc,(leafY xy.2).val.take desc.1)}
  have hBx (desc:MaskDescriptor) (hd:desc∈L) : MeasurableSet (Bx desc) :=
    hS.inter (suffixPrefix_good_measurable F i desc (fun xy : X×Y => leafX xy.1) w hw
      (fun z => (hX desc hd z).preimage measurable_fst) (hgood desc hd)).compl
  have hBy (desc:MaskDescriptor) (hd:desc∈L) : MeasurableSet (By desc) :=
    hS.inter (suffixPrefix_good_measurable F i desc (fun xy : X×Y => leafY xy.2) w hw
      (fun z => (hY desc hd z).preimage measurable_snd) (hgood desc hd)).compl
  have HX (desc:MaskDescriptor) (hd:desc∈L) : (μ.prod ν) (Bx desc)≤μ univ*η₁ := by
    rw [Measure.prod_apply (hBx desc hd)]
    refine (lintegral_mono (hbadX desc hd)).trans_eq ?_
    rw [lintegral_const,mul_comm]
  have HY (desc:MaskDescriptor) (hd:desc∈L) : (μ.prod ν) (By desc)≤ν univ*η₂ := by
    rw [Measure.prod_apply_symm (hBy desc hd)]
    refine (lintegral_mono (hbadY desc hd)).trans_eq ?_
    rw [lintegral_const,mul_comm]
  have hsub : S \ actualSuffixTestRelation A q a t i F leafX leafY w ⊆
      ⋃ desc∈L, Bx desc∪By desc := by
    intro xy hxy
    have hn := hxy.2
    change ¬ (∀ desc∈L, w xy∈F.good i (desc,(leafX xy.1).val.take desc.1) ∧
      w xy∈F.good i (desc,(leafY xy.2).val.take desc.1)) at hn
    push_neg at hn
    obtain ⟨desc,hd,h⟩ := hn
    exact mem_iUnion₂.mpr ⟨desc,hd,by
      by_cases hg : w xy∈F.good i (desc,(leafX xy.1).val.take desc.1)
      · exact Or.inr ⟨hxy.1,h hg⟩
      · exact Or.inl ⟨hxy.1,hg⟩⟩
  calc
    _ ≤ (μ.prod ν) (⋃ desc∈L, Bx desc∪By desc) := measure_mono hsub
    _ ≤ ∑ desc∈L, (μ.prod ν) (Bx desc∪By desc) := measure_biUnion_finset_le _ _
    _ ≤ ∑ desc∈L, (μ univ*η₁+ν univ*η₂) :=
      Finset.sum_le_sum (fun desc hd => (measure_union_le _ _).trans (add_le_add (HX desc hd) (HY desc hd)))
    _ = _ := by simp [L,nsmul_eq_mul,mul_add]
end
end Falconer
