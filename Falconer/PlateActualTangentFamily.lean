import Falconer.PlateProjectorContinuity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Measurable labels of the actual tangent kernels on a shared compact
Log collar, retaining the normal derivative and its inverse correction. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem plateKernelProjection_continuousOn {X : Type*} [PseudoMetricSpace X]
    (U : Set X) (A C : X → E →L[ℝ] E) (M : ℝ)
    (hM : 0 ≤ M) (hA : ContinuousOn A U)
    (hcor : ∀ x ∈ U, A x*C x*A x=A x)
    (hC : ∀ x ∈ U, ‖C x‖ ≤ M) :
    ContinuousOn (fun x => plateKernelProjection (A x)) U := by
  rw [Metric.continuousOn_iff] at hA ⊢
  intro b hb ε hε
  obtain ⟨δ,hδ,h⟩ := hA b hb (ε/(2*M+1)) (div_pos hε (by linarith))
  refine ⟨δ,hδ,?_⟩
  intro a ha hab
  rw [dist_eq_norm]
  have hh := h a ha hab
  rw [dist_eq_norm] at hh
  have hm := plateKernelProjection_uniform (A a) (A b) (C a) (C b)
    (hcor a ha) (hcor b hb) (hC a ha) (hC b hb)
  calc
    _ ≤ 2*M*‖A a-A b‖ := hm
    _ ≤ (2*M+1)*‖A a-A b‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (2*M+1)*(ε/(2*M+1)) := mul_lt_mul_of_pos_left hh (by linarith)
    _ = ε := by field_simp

theorem plateKernelProjection_compact_continuousOn {X : Type*} [PseudoMetricSpace X]
    (U : Set X) (A C : X → E →L[ℝ] E)
    (hU : IsCompact U) (hA : ContinuousOn A U) (hC : ContinuousOn C U)
    (hcor : ∀ x ∈ U, A x*C x*A x=A x) :
    ∃ M ≥ 0, (∀ x ∈ U, ‖C x‖ ≤ M) ∧
      ContinuousOn (fun x => plateKernelProjection (A x)) U := by
  obtain ⟨m,hm⟩ := hU.bddAbove_image hC.norm
  let M := max 0 m
  have hM : 0 ≤ M := le_max_left _ _
  have hc : ∀ x ∈ U, ‖C x‖ ≤ M := fun x hx =>
    (hm (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  exact ⟨M,hM,hc,plateKernelProjection_continuousOn U A C M hM hA hcor hc⟩

/-- Extension off the compact collar preserves the canonical actual
projection there and supplies a total measurable label. -/
theorem plateKernelProjection_measurable_extension {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    (U : Set X) (hU : MeasurableSet U) (A : X → E →L[ℝ] E)
    (h : ContinuousOn (fun x => plateKernelProjection (A x)) U) :
    ∃ L : X → E →L[ℝ] E, Measurable L ∧
      ∀ x ∈ U, L x = plateKernelProjection (A x) := by
  have hm : Measurable (fun x : U => plateKernelProjection (A x)) :=
    h.restrict.measurable
  obtain ⟨L,hL,he⟩ := (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend hm
    (fun _ => ⟨0⟩)
  exact ⟨L,hL,fun x hx => congrFun he ⟨x,hx⟩⟩

/-- Partial target derivative of the shared log map, as an actual
restriction of the full continuous Fréchet derivative. -/
def plateLogTargetDerivative (Log : E × E → E) (p : E × E) : E →L[ℝ] E :=
  (fderiv ℝ Log p).comp (ContinuousLinearMap.inr ℝ E E)

theorem plateLogTargetDerivative_eq (Log : E × E → E) (p : E × E)
    (h : DifferentiableAt ℝ Log p) :
    plateLogTargetDerivative Log p = fderiv ℝ (fun y => Log (p.1,y)) p.2 := by
  have hpin : HasFDerivAt (fun y : E => (p.1,y))
      (ContinuousLinearMap.inr ℝ E E) p.2 := by
    simpa using (hasFDerivAt_const (𝕜:=ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) p.2)
  exact ((h.hasFDerivAt.comp p.2 hpin).fderiv).symm

theorem plateLogTargetDerivative_continuousOn (Log : E × E → E)
    (U : Set (E × E)) (hU : IsOpen U) (hLog : ContDiffOn ℝ 1 Log U) :
    ContinuousOn (plateLogTargetDerivative Log) U := by
  have h := hLog.continuousOn_fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  exact h.clm_comp continuousOn_const

/-- The correction operator is the actual partial derivative of Exp
at (x,Log(x,y)). Smoothness provides the compact bound uniformly. -/
def plateExpCorrection (Exp Log : E × E → E) (p : E × E) : E →L[ℝ] E :=
  plateLogTargetDerivative Exp (p.1,Log p)

theorem plateExpCorrection_continuousOn (Exp Log : E × E → E)
    (S T : Set (E × E)) (hS : IsOpen S) (hExp : ContDiffOn ℝ 1 Exp S)
    (hLog : ContinuousOn Log T) (hmap : ∀ p ∈ T, (p.1,Log p) ∈ S) :
    ContinuousOn (plateExpCorrection Exp Log) T :=
  (plateLogTargetDerivative_continuousOn Exp S hS hExp).comp
    (continuous_fst.continuousOn.prodMk hLog) hmap

/-- Actual inverse relation differentiated in the target coordinate. -/
theorem plateLogExp_correction (Exp Log : E × E → E)
    (S T : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ 1 Exp S) (hLog : ContDiffOn ℝ 1 Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (p : E × E) (hp : p ∈ T) :
    plateLogTargetDerivative Log p * plateExpCorrection Exp Log p = 1 := by
  have hs := (hr p hp).1
  have he := (hr p hp).2
  have hED : DifferentiableAt ℝ Exp (p.1,Log p) :=
    (hExp.contDiffAt (hS.mem_nhds hs)).differentiableAt (by norm_num)
  have hLD : DifferentiableAt ℝ Log p :=
    (hLog.contDiffAt (hT.mem_nhds hp)).differentiableAt (by norm_num)
  have hE : HasFDerivAt (fun z => Exp (p.1,z))
    (plateExpCorrection Exp Log p) (Log p) := by
    rw [plateExpCorrection,plateLogTargetDerivative_eq _ _ hED]
    exact ((hED.comp _ ((differentiableAt_const (𝕜:=ℝ) p.1).prodMk differentiableAt_id))).hasFDerivAt
  have hL : HasFDerivAt (fun y => Log (p.1,y))
    (plateLogTargetDerivative Log p) (Exp (p.1,Log p)) := by
    rw [he,plateLogTargetDerivative_eq _ _ hLD]
    exact (hLD.comp _ ((differentiableAt_const (𝕜:=ℝ) p.1).prodMk differentiableAt_id)).hasFDerivAt
  have hc := hL.comp (Log p) hE
  have hloc : (fun z => Log (p.1,Exp (p.1,z))) =ᶠ[nhds (Log p)] id := by
    have hpin : Continuous (fun z : E => (p.1,z)) := continuous_const.prodMk continuous_id
    filter_upwards [hpin.continuousAt.eventually_mem (hS.mem_nhds hs)] with z hz
    exact (hl (p.1,z) hz).2
  have hid := hc.congr_of_eventuallyEq hloc.symm
  exact hid.unique (hasFDerivAt_id (Log p))


/-- The geometric tangent plane has exactly the dimension of H:
it is its image under the inverse of the log derivative. -/
theorem plateLogKernel_finrank (H : Submodule ℝ E)
    (T : E ≃L[ℝ] E) :
    Module.finrank ℝ (LinearMap.ker ((1-plateLogPlaneProjection H)*
      T.toContinuousLinearMap).toLinearMap) = Module.finrank ℝ H := by
  rw [plateKernelProjection_same_normal]
  have heq : LinearMap.ker (Hᗮ.orthogonalProjection.comp T.toContinuousLinearMap).toLinearMap =
      H.map T.symm.toLinearEquiv.toLinearMap := by
    ext v
    change Hᗮ.orthogonalProjection (T v) = 0 ↔ v ∈ H.map T.symm.toLinearEquiv.toLinearMap
    rw [Submodule.mem_map]
    simp only [ContinuousLinearEquiv.coe_toLinearEquiv,LinearEquiv.coe_coe]
    constructor
    · intro hv
      refine ⟨T v, ?_, T.symm_apply_apply v⟩
      simpa using hv
    · rintro ⟨w,hw,rfl⟩
      simpa using hw
  rw [heq,LinearEquiv.finrank_map_eq]

/-- Actual rank for the shared Log and Exp at each point of their
common inverse collar, without requiring an extra equivalence input. -/
theorem plateActualLogKernel_finrank (H : Submodule ℝ E)
    (Exp Log : E × E → E) (S T : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ 1 Exp S) (hLog : ContDiffOn ℝ 1 Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (p : E × E) (hp : p ∈ T) :
    Module.finrank ℝ (LinearMap.ker ((1-plateLogPlaneProjection H)*
      plateLogTargetDerivative Log p).toLinearMap) = Module.finrank ℝ H := by
  let A := plateLogTargetDerivative Log p
  let C := plateExpCorrection Exp Log p
  have hac : A*C=1 := plateLogExp_correction Exp Log S T hS hT hExp hLog hr hl p hp
  have hsurj : Function.Surjective A.toLinearMap := by
    intro v
    refine ⟨C v,?_⟩
    exact congrArg (fun f : E →L[ℝ] E => f v) hac
  let L := (LinearEquiv.ofBijective A.toLinearMap
      ⟨LinearMap.injective_iff_surjective.mpr hsurj,hsurj⟩).toContinuousLinearEquiv
  have heq : L.toContinuousLinearMap = A := by ext; rfl
  change Module.finrank ℝ (LinearMap.ker ((1-plateLogPlaneProjection H)*A).toLinearMap) = Module.finrank ℝ H
  rw [← heq]
  exact plateLogKernel_finrank H L


/-- Joint geometric parameters (pin, target, plane) may be encoded
as a continuous pair map and plane projection field. On the compact
collar the actual inverse field provides a uniform bound, without
choosing a moving basis. The measurable extension is a true label. -/
theorem plateActualTangentFamily {X : Type*} [PseudoMetricSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    (U : Set X) (hU : IsCompact U)
    (pair : X → E × E) (hp : ContinuousOn pair U)
    (P : X → E →L[ℝ] E) (hP : ContinuousOn P U)
    (hidem : ∀ p ∈ U, P p*P p=P p)
    (Exp Log : E × E → E) (S T : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ 1 Exp S) (hLog : ContDiffOn ℝ 1 Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (hpair : MapsTo pair U T) :
    ∃ M ≥ 0, (∀ p ∈ U, ‖plateExpCorrection Exp Log (pair p)‖ ≤ M) ∧
      ∃ L : X → E →L[ℝ] E, Measurable L ∧
        ∀ p ∈ U, L p =
          plateKernelProjection ((1-P p)*plateLogTargetDerivative Log (pair p)) := by
  let A := fun p => (1-P p)*plateLogTargetDerivative Log (pair p)
  let C := fun p => plateExpCorrection Exp Log (pair p)
  have hA : ContinuousOn A U :=
    (continuousOn_const.sub hP).mul
      ((plateLogTargetDerivative_continuousOn Log T hT hLog).comp hp hpair)
  have hC : ContinuousOn C U :=
    (plateExpCorrection_continuousOn Exp Log S T hS hExp hLog.continuousOn
      (fun p h => (hr p h).1)).comp hp hpair
  have hcor : ∀ p ∈ U, A p*C p*A p=A p := fun p h =>
    plateKernelProjection_log_correction _ _ _ (hidem p h)
      (plateLogExp_correction Exp Log S T hS hT hExp hLog hr hl (pair p) (hpair h))
  obtain ⟨M,hM,hm,hcont⟩ := plateKernelProjection_compact_continuousOn U A C hU hA hC hcor
  obtain ⟨L,hL,heq⟩ := plateKernelProjection_measurable_extension U hU.isClosed.measurableSet A hcont
  exact ⟨M,hM,hm,L,hL,heq⟩

/-- The gap of any two such total labels evaluated on their measurable
certificate relations is a Borel event, in the exact pair-gap form. -/
theorem plateActualTangentGap_measurable {X Y H : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (C D : Set (Y × X))
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (L M : Y → H) (hL : Measurable L) (hM : Measurable M) (δ : ℝ) :
    MeasurableSet {p : Y × (X × X) | (p.1,p.2.1) ∈ C ∧
      (p.1,p.2.2) ∈ D ∧ δ < dist (L p.1) (M p.1)} :=
  ((measurable_fst.prodMk measurable_snd.fst) hC).inter
    (((measurable_fst.prodMk measurable_snd.snd) hD).inter
      (measurableSet_lt measurable_const
        ((hL.comp measurable_fst).dist (hM.comp measurable_fst))))


end
end Falconer
