import Falconer.SmoothPatchUnequalTangentActual
import Falconer.SmoothPatchEuclidCoords

open Set Metric MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal
namespace Falconer
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem FrostmanBound.null_regular_normal_patch_ambient {m : ℕ}
    {μ : Measure E} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (g : ℝ × (Fin m → ℝ) → W) (ψ : ℝ × (Fin m → ℝ) → E)
    (A : Set (ℝ × (Fin m → ℝ)))
    (hA : ∀ a ∈ A, g a = 0 ∧ ContDiffAt ℝ 1 g a ∧ ContDiffAt ℝ 1 ψ a ∧
      fderiv ℝ g a (1,0) ≠ 0) : μ (ψ '' A) = 0 := by
  classical
  have he : ∀ a : A, ∃ U : Set (ℝ × (Fin m → ℝ)), IsOpen U ∧ a.val ∈ U ∧
    ∃ r > (0 : ℝ), ∃ f : (Fin m → ℝ) → E,
      ContDiffOn ℝ 1 f (ball a.val.2 r) ∧
      ψ '' (U ∩ g ⁻¹' {0}) ⊆ f '' ball a.val.2 r := by
    intro a
    obtain ⟨hz,hg,hψ,hn⟩ := hA a a.property
    exact smoothPatch_normal_submersion_graph g ψ a hg hψ _
      (hg.differentiableAt le_rfl).hasFDerivAt hn hz
  choose U hU hUa r hr f hf hsub using he
  have hcover : A ⊆ ⋃ a : A, U a := fun a ha => mem_iUnion.mpr ⟨⟨a,ha⟩, hUa ⟨a,ha⟩⟩
  obtain ⟨J,hJ,hcov⟩ := (show IsLindelof A from IsLindelof.of_coe).elim_countable_subcover U hU hcover
  letI : Countable J := hJ.to_subtype
  have hn : ∀ a : J, μ (f a.val '' ball a.val.val.2 (r a.val)) = 0 := by
    intro a
    apply h.null_of_dimH_lt (zero_le _ |>.trans_lt hm)
    calc
      dimH (f a.val '' ball a.val.val.2 (r a.val)) ≤ dimH (ball a.val.val.2 (r a.val)) :=
        (hf a.val).dimH_image_le (convex_ball _ _) Subset.rfl
      _ ≤ dimH (univ : Set (Fin m → ℝ)) := dimH_mono (subset_univ _)
      _ = m := Real.dimH_univ_pi_fin m
      _ < (s : ℝ≥0∞) := by exact_mod_cast hm
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show ψ '' A ⊆ ⋃ a : J, f a.val '' ball a.val.val.2 (r a.val) from ?_)).trans_eq
    (measure_iUnion_null hn)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨haJ,hxU⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a,haJ⟩,hsub a ⟨x,⟨hxU,(hA x hx).1⟩,rfl⟩⟩


theorem FrostmanBound.null_regular_normal_fin_patch_ambient {m : ℕ}
    {μ : Measure E} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (g : (Fin (m+1) → ℝ) → W) (ψ : (Fin (m+1) → ℝ) → E)
    (A : Set (Fin (m+1) → ℝ))
    (hA : ∀ a ∈ A, g a = 0 ∧ ContDiffAt ℝ 1 g a ∧ ContDiffAt ℝ 1 ψ a ∧
      ∃ v, fderiv ℝ g a v ≠ 0) : μ (ψ '' A) = 0 := by
  classical
  let S : Fin (m+1) → Set (Fin (m+1) → ℝ) := fun i =>
    {a ∈ A | fderiv ℝ g a (Pi.single i 1) ≠ 0}
  have hcov : A ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨v,hv⟩ := (hA x hx).2.2.2
    obtain ⟨i,hi⟩ := smoothPatch_detect_coordinate (fderiv ℝ g x) v hv
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have hnull : ∀ i, μ (ψ '' S i) = 0 := by
    intro i
    let e := smoothPatch_insertCoord i
    let X := e ⁻¹' S i
    have hs : ∀ a ∈ X, (g ∘ e) a = 0 ∧ ContDiffAt ℝ 1 (g ∘ e) a ∧
        ContDiffAt ℝ 1 (ψ ∘ e) a ∧ fderiv ℝ (g ∘ e) a (1,0) ≠ 0 := by
      intro a ha
      obtain ⟨haz,hag,haψ,_⟩ := hA (e a) ha.1
      refine ⟨haz,hag.comp a e.contDiff.contDiffAt,haψ.comp a e.contDiff.contDiffAt,?_⟩
      rw [((hag.differentiableAt le_rfl).hasFDerivAt.comp a e.hasFDerivAt).fderiv]
      change fderiv ℝ g (e a) (e (1,0)) ≠ 0
      rw [smoothPatch_insertCoord_first i]
      exact ha.2
    have h0 := h.null_regular_normal_patch_ambient hm (g ∘ e) (ψ ∘ e) X hs
    apply le_antisymm _ (zero_le _)
    refine (measure_mono (show ψ '' S i ⊆ (ψ ∘ e) '' X from ?_)).trans_eq h0
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨e.symm x,?_,by simp⟩
    change e (e.symm x) ∈ S i
    simpa using hx
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show ψ '' A ⊆ ⋃ i, ψ '' S i from ?_)).trans_eq
    (measure_iUnion_null hnull)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
  exact mem_iUnion.mpr ⟨i,x,hi,rfl⟩


theorem FrostmanBound.null_regular_normal_euclid_patch {m : ℕ}
    {μ : Measure E} {s : ℝ≥0} (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (g : EuclideanSpace ℝ (Fin (m+1)) → W) (ψ : EuclideanSpace ℝ (Fin (m+1)) → E)
    (A : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hA : ∀ a ∈ A, g a = 0 ∧ ContDiffAt ℝ 1 g a ∧ ContDiffAt ℝ 1 ψ a ∧
      ∃ v, fderiv ℝ g a v ≠ 0) : μ (ψ '' A) = 0 := by
  let e := (patchEuclidCoords (m+1)).symm
  have hn := h.null_regular_normal_fin_patch_ambient hm (g ∘ e) (ψ ∘ e) (e ⁻¹' A) (by
    intro a ha
    obtain ⟨hz,hg,hψ,v,hv⟩ := hA (e a) ha
    refine ⟨hz,hg.comp a e.contDiff.contDiffAt,hψ.comp a e.contDiff.contDiffAt,e.symm v,?_⟩
    rw [((hg.differentiableAt le_rfl).hasFDerivAt.comp a e.hasFDerivAt).fderiv]
    change fderiv ℝ g (e a) (e (e.symm v)) ≠ 0
    simpa using hv)
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show ψ '' A ⊆ (ψ ∘ e) '' (e ⁻¹' A) from ?_)).trans_eq hn
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨e.symm x,by simpa using hx,by simp⟩

theorem FrostmanBound.null_joint_regular_log_plate_on_chart {m : ℕ}
    [SecondCountableTopology E]
    {μ ν : Measure E} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Log : E → E → E)
    (Q : E → E →L[ℝ] W)
    (ψ : (EuclideanSpace ℝ (Fin (m+1))) → E)
    (χ : E → (EuclideanSpace ℝ (Fin (m+1))))
    (U : Set (E × E)) (hU : IsOpen U)
    (K : Set E) (hK : MeasurableSet K)
    (hψχ : ∀ x ∈ K, ψ (χ x) = x)
    (hLog : ∀ p ∈ U, ContDiffAt ℝ 1 (Log p.1) p.2)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 1 ψ (χ p.2))
    (hg : ContinuousOn (fun p => Q p.1 (Log p.1 p.2)) U)
    (hD : ContinuousOn (fun p => (Q p.1).comp
      ((fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2)))) U) :
    ν.prod μ {p ∈ U ∩ (Prod.snd ⁻¹' K) | Q p.1 (Log p.1 p.2) = 0 ∧
      (Q p.1).comp ((fderiv ℝ (Log p.1) p.2).comp
        (fderiv ℝ ψ (χ p.2))) ≠ 0} = 0 := by
  let S := {p ∈ U ∩ (Prod.snd ⁻¹' K) | Q p.1 (Log p.1 p.2) = 0 ∧
      (Q p.1).comp ((fderiv ℝ (Log p.1) p.2).comp
        (fderiv ℝ ψ (χ p.2))) ≠ 0}
  have hS₀ := smoothPatch_regular_zero_measurable U hU _ _ hg hD
  have hS : MeasurableSet S := by
    convert hS₀.inter (measurable_snd hK) using 1
    ext p
    simp only [S,mem_setOf_eq,mem_inter_iff,mem_preimage]
    tauto
  apply Measure.measure_prod_null_of_ae_null hS
  filter_upwards [] with y
  let A := {a | (y,ψ a) ∈ U ∧ Q y (Log y (ψ a)) = 0 ∧
    (Q y).comp ((fderiv ℝ (Log y) (ψ a)).comp (fderiv ℝ ψ a)) ≠ 0 ∧
    χ (ψ a) = a}
  have hA : ∀ a ∈ A, (Q y (Log y (ψ a))) = 0 ∧
      ContDiffAt ℝ 1 (fun a => Q y (Log y (ψ a))) a ∧
      ContDiffAt ℝ 1 ψ a ∧
      ∃ v, fderiv ℝ (fun a => Q y (Log y (ψ a))) a v ≠ 0 := by
    intro a ha
    obtain ⟨haU,haz,haD,haχ⟩ := ha
    have hL := hLog (y,ψ a) haU
    have hs := hψ (y,ψ a) haU
    change ContDiffAt ℝ 1 ψ (χ (ψ a)) at hs
    rw [haχ] at hs
    refine ⟨haz,(Q y).contDiff.contDiffAt.comp a (hL.comp a hs),hs,?_⟩
    have hd := (Q y).hasFDerivAt.comp a
      ((hL.differentiableAt le_rfl).hasFDerivAt.comp a
        (hs.differentiableAt le_rfl).hasFDerivAt)
    change ∃ v, fderiv ℝ ((Q y) ∘ Log y ∘ ψ) a v ≠ 0
    rw [hd.fderiv]
    by_contra! he
    apply haD
    ext v
    exact he v
  have hn := h.null_regular_normal_euclid_patch hm (fun a => Q y (Log y (ψ a))) ψ A hA
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show Prod.mk y ⁻¹' S ⊆ ψ '' A from ?_)).trans_eq hn
  intro x hx
  change (y,x) ∈ S at hx
  obtain ⟨hxU,hxz,hxD⟩ := hx
  have hcx := hψχ x hxU.2
  refine ⟨χ x,?_,hcx⟩
  change (y,ψ (χ x)) ∈ U ∧ Q y (Log y (ψ (χ x))) = 0 ∧
    (Q y).comp ((fderiv ℝ (Log y) (ψ (χ x))).comp (fderiv ℝ ψ (χ x))) ≠ 0 ∧
      χ (ψ (χ x)) = χ x
  rw [hcx]
  exact ⟨hxU.1,hxz,hxD,rfl⟩


end Falconer
