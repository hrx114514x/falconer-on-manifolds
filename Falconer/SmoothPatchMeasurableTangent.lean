import Falconer.SmoothPatchUnequalChartSupport
import Falconer.SmoothPatchChartFrostman

open Set Metric MeasureTheory Filter TopologicalSpace
open scoped Topology ContDiff NNReal ENNReal
namespace Falconer
section TangentMeasurable

variable {X V W E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- True membership in a varying finite-dimensional tangent range is
Borel, by countably many approximations from a fixed dense parameter
set. No measurable choice of a basis or orthogonal projection. -/
theorem smoothPatch_measurable_range_member
    (C : X → V →L[ℝ] E) (v : X → E)
    (hC : ∀ u, Measurable (fun p => C p u)) (hv : Measurable v) :
    MeasurableSet {p | v p ∈ LinearMap.range (C p).toLinearMap} := by
  obtain ⟨A,hA,hAd⟩ := exists_countable_dense V
  letI : Countable A := hA.to_subtype
  have he (p : X) : v p ∈ LinearMap.range (C p).toLinearMap ↔
      ∀ n : ℕ, ∃ a : A, dist (v p) (C p a) < 1/((n:ℝ)+1) := by
    have hclose : IsClosed (LinearMap.range (C p).toLinearMap : Set E) :=
      Submodule.closed_of_finiteDimensional _
    constructor
    · rintro ⟨u,hu⟩ n
      have hε : 0 < 1/((n:ℝ)+1) := by positivity
      have hnh : (fun a : V => C p a) ⁻¹' ball (v p) (1/((n:ℝ)+1)) ∈ 𝓝 u :=
        (C p).continuous.continuousAt.preimage_mem_nhds
          (by rw [show C p u = v p from hu]; exact ball_mem_nhds _ hε)
      obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hnh
      obtain ⟨a,ha,hau⟩ := hAd.exists_dist_lt u hr
      refine ⟨⟨a,ha⟩,?_⟩
      rw [dist_comm]
      exact hrsub (mem_ball.mpr (by rwa [dist_comm]))
    · intro h
      change v p ∈ (LinearMap.range (C p).toLinearMap : Set E)
      rw [← hclose.closure_eq,Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n,hn⟩ := exists_nat_gt (ε⁻¹)
      have hbound : 1/((n:ℝ)+1) < ε := by
        apply (div_lt_iff₀ (by positivity)).2
        have hmul := (inv_lt_iff_one_lt_mul₀ hε).mp (show ε⁻¹ < (n:ℝ)+1 by linarith)
        nlinarith
      obtain ⟨a,ha⟩ := h n
      exact ⟨C p a,⟨a,rfl⟩,ha.trans hbound⟩
  have hset : {p | v p ∈ LinearMap.range (C p).toLinearMap} =
      ⋂ n : ℕ, ⋃ a : A, {p | dist (v p) (C p a) < 1/((n:ℝ)+1)} := by
    ext p
    simpa only [mem_setOf_eq,mem_iInter,mem_iUnion] using he p
  rw [hset]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun a =>
    measurableSet_lt (hv.dist (hC a)) measurable_const

theorem smoothPatch_measurable_range_le
    (C : X → V →L[ℝ] E) (D : X → W →L[ℝ] E)
    (hC : ∀ u, Measurable (fun p => C p u)) (hD : ∀ w, Measurable (fun p => D p w)) :
    MeasurableSet {p | LinearMap.range (C p).toLinearMap ≤ LinearMap.range (D p).toLinearMap} := by
  obtain ⟨A,hA,hAd⟩ := exists_countable_dense V
  letI : Countable A := hA.to_subtype
  have he (p : X) : LinearMap.range (C p).toLinearMap ≤ LinearMap.range (D p).toLinearMap ↔
      ∀ a : A, C p a ∈ LinearMap.range (D p).toLinearMap := by
    constructor
    · intro h a
      exact h ⟨a,rfl⟩
    · intro h
      rintro _ ⟨v,rfl⟩
      let B := (fun w => C p w) ⁻¹' (LinearMap.range (D p).toLinearMap : Set E)
      have hB : IsClosed B := (Submodule.closed_of_finiteDimensional _).preimage (C p).continuous
      have hsub : A ⊆ B := fun a ha => h ⟨a,ha⟩
      have hc := closure_minimal hsub hB
      rw [hAd.closure_eq] at hc
      exact hc (mem_univ v)
  have heq : {p | LinearMap.range (C p).toLinearMap ≤ LinearMap.range (D p).toLinearMap} =
      ⋂ a : A, {p | C p a ∈ LinearMap.range (D p).toLinearMap} := by
    ext p
    simpa only [mem_setOf_eq,mem_iInter] using he p
  rw [heq]
  exact MeasurableSet.iInter fun a => smoothPatch_measurable_range_member D _ hD (hC a)

theorem smoothPatch_measurable_range_eq
    (C : X → V →L[ℝ] E) (D : X → W →L[ℝ] E)
    (hC : ∀ u, Measurable (fun p => C p u)) (hD : ∀ w, Measurable (fun p => D p w)) :
    MeasurableSet {p | LinearMap.range (C p).toLinearMap = LinearMap.range (D p).toLinearMap} := by
  have he : {p | LinearMap.range (C p).toLinearMap = LinearMap.range (D p).toLinearMap} =
      {p | LinearMap.range (C p).toLinearMap ≤ LinearMap.range (D p).toLinearMap} ∩
      {p | LinearMap.range (D p).toLinearMap ≤ LinearMap.range (C p).toLinearMap} := by
    ext p
    simp only [mem_setOf_eq,mem_inter_iff]
    exact le_antisymm_iff
  rw [he]
  exact (smoothPatch_measurable_range_le C D hC hD).inter (smoothPatch_measurable_range_le D C hD hC)

end TangentMeasurable
end Falconer

namespace Falconer
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The true tangency relation and unequal-tangent test are measurable
using only evaluation measurability of the chart derivatives; normal
projections may be selected separately on each fixed-pin fibre.
The exceptional set is null for the original ambient product law. -/
theorem FrostmanBound.null_joint_actual_log_noninclusion {m : ℕ}
    {μ ν : Measure E} {s : ℝ≥0} (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Log : E → E → E) (K : E → V →L[ℝ] E)
    (ψ : EuclideanSpace ℝ (Fin (m+1)) → E) (χ : E → EuclideanSpace ℝ (Fin (m+1)))
    (J : Set (E × E)) (hJ : MeasurableSet J)
    (hchart : ∀ p ∈ J, ψ (χ p.2) = p.2 ∧ ContDiffAt ℝ 1 ψ (χ p.2) ∧
      ContDiffAt ℝ 1 (Log p.1) p.2)
    (hK : ∀ v, Measurable (fun p : E × E => K p.1 v))
    (hL : Measurable (fun p : E × E => Log p.1 p.2))
    (hB : ∀ w, Measurable (fun p : E × E =>
      (fderiv ℝ (Log p.1) p.2) (fderiv ℝ ψ (χ p.2) w))) :
    (ν.prod μ) {p ∈ J | Log p.1 p.2 ∈ LinearMap.range (K p.1).toLinearMap ∧
      ¬ LinearMap.range ((fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2))).toLinearMap ≤
        LinearMap.range (K p.1).toLinearMap} = 0 := by
  let B := fun p : E × E => (fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2))
  let T := fun p : E × E => K p.1
  let S := {p ∈ J | Log p.1 p.2 ∈ LinearMap.range (T p).toLinearMap ∧
      ¬ LinearMap.range (B p).toLinearMap ≤ LinearMap.range (T p).toLinearMap}
  have hM := smoothPatch_measurable_range_member T (fun p => Log p.1 p.2) hK hL
  have hN := smoothPatch_measurable_range_le B T hB hK
  have hS : MeasurableSet S := by
    exact hJ.inter (hM.inter hN.compl)
  apply Measure.measure_prod_null_of_ae_null hS
  filter_upwards [] with y
  let H := LinearMap.range (K y).toLinearMap
  letI : IsClosed (H : Set E) := Submodule.closed_of_finiteDimensional H
  let Q : E →L[ℝ] (E ⧸ H) := H.mkQ.toContinuousLinearMap
  have hQ (z : E) : Q z = 0 ↔ z ∈ H := Submodule.Quotient.mk_eq_zero H
  let A := {a | (y,ψ a) ∈ S ∧ χ (ψ a) = a}
  have hn := h.null_regular_normal_euclid_patch hm (fun a => Q (Log y (ψ a))) ψ A (by
    classical
    classical
    intro a ha
    obtain ⟨hja,hz,hne⟩ := ha.1
    obtain ⟨hInv,hψ,hLog⟩ := hchart (y,ψ a) hja
    change ContDiffAt ℝ 1 ψ (χ (ψ a)) at hψ
    rw [ha.2] at hψ
    refine ⟨(hQ _).2 hz,Q.contDiff.contDiffAt.comp a (hLog.comp a hψ),hψ,?_⟩
    have hd := Q.hasFDerivAt.comp a ((hLog.differentiableAt le_rfl).hasFDerivAt.comp a
      (hψ.differentiableAt le_rfl).hasFDerivAt)
    rw [show (fun a => Q (Log y (ψ a))) = Q ∘ Log y ∘ ψ from rfl,hd.fderiv]
    by_contra! hzero
    apply hne
    rintro z ⟨w,rfl⟩
    have he := hzero w
    simp only [ContinuousLinearMap.comp_apply] at he
    change (fderiv ℝ (Log y) (ψ a)) (fderiv ℝ ψ (χ (ψ a)) w) ∈ H
    rw [ha.2]
    exact (hQ _).1 he)
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show Prod.mk y ⁻¹' S ⊆ ψ '' A from ?_)).trans_eq hn
  intro x hx
  have hInv := (hchart (y,x) hx.1).1
  refine ⟨χ x,?_,hInv⟩
  change (y,ψ (χ x)) ∈ S ∧ χ (ψ (χ x)) = χ x
  rw [hInv]
  exact ⟨hx,rfl⟩

theorem FrostmanBound.null_joint_actual_log_noninclusion_measurable_extension {m : ℕ}
    {μ ν : Measure E} {s : ℝ≥0} (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Log : E → E → E) (K : E → V →L[ℝ] E)
    (ψ : EuclideanSpace ℝ (Fin (m+1)) → E) (χ : E → EuclideanSpace ℝ (Fin (m+1)))
    (J : Set (E × E)) (hJ : MeasurableSet J)
    (hchart : ∀ p ∈ J, ψ (χ p.2) = p.2 ∧ ContDiffAt ℝ 1 ψ (χ p.2) ∧
      ContDiffAt ℝ 1 (Log p.1) p.2)
    (hK : ∀ v, Measurable (fun p : E × E => K p.1 v))
    (L₀ : E × E → E) (B₀ : E × E → EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] E)
    (hL : Measurable L₀) (hB : ∀ w, Measurable (fun p : E × E => B₀ p w))
    (hLeq : ∀ p ∈ J, L₀ p = Log p.1 p.2)
    (hBeq : ∀ p ∈ J, B₀ p = (fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2))) :
    (ν.prod μ) {p ∈ J | Log p.1 p.2 ∈ LinearMap.range (K p.1).toLinearMap ∧
      ¬ LinearMap.range ((fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2))).toLinearMap ≤
        LinearMap.range (K p.1).toLinearMap} = 0 := by
  let B := fun p : E × E => (fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2))
  let T := fun p : E × E => K p.1
  let S := {p ∈ J | Log p.1 p.2 ∈ LinearMap.range (T p).toLinearMap ∧
      ¬ LinearMap.range (B p).toLinearMap ≤ LinearMap.range (T p).toLinearMap}
  have hM := smoothPatch_measurable_range_member T L₀ hK hL
  have hN := smoothPatch_measurable_range_le B₀ T hB hK
  have hS : MeasurableSet S := by
    convert hJ.inter (hM.inter hN.compl) using 1
    ext p
    simp only [S,mem_setOf_eq,mem_inter_iff,mem_compl_iff]
    constructor
    · rintro ⟨hp,hz,hne⟩
      rw [hLeq p hp,hBeq p hp]
      exact ⟨hp,hz,hne⟩
    · rintro ⟨hp,hz,hne⟩
      rw [hBeq p hp] at hne
      change L₀ p ∈ LinearMap.range (T p).toLinearMap at hz
      rw [hLeq p hp] at hz
      exact ⟨hp,hz,hne⟩
  apply Measure.measure_prod_null_of_ae_null hS
  filter_upwards [] with y
  let H := LinearMap.range (K y).toLinearMap
  letI : IsClosed (H : Set E) := Submodule.closed_of_finiteDimensional H
  let Q : E →L[ℝ] (E ⧸ H) := H.mkQ.toContinuousLinearMap
  have hQ (z : E) : Q z = 0 ↔ z ∈ H := Submodule.Quotient.mk_eq_zero H
  let A := {a | (y,ψ a) ∈ S ∧ χ (ψ a) = a}
  have hn := h.null_regular_normal_euclid_patch hm (fun a => Q (Log y (ψ a))) ψ A (by
    classical
    intro a ha
    obtain ⟨hja,hz,hne⟩ := ha.1
    obtain ⟨hInv,hψ,hLog⟩ := hchart (y,ψ a) hja
    change ContDiffAt ℝ 1 ψ (χ (ψ a)) at hψ
    rw [ha.2] at hψ
    refine ⟨(hQ _).2 hz,Q.contDiff.contDiffAt.comp a (hLog.comp a hψ),hψ,?_⟩
    have hd := Q.hasFDerivAt.comp a ((hLog.differentiableAt le_rfl).hasFDerivAt.comp a
      (hψ.differentiableAt le_rfl).hasFDerivAt)
    rw [show (fun a => Q (Log y (ψ a))) = Q ∘ Log y ∘ ψ from rfl,hd.fderiv]
    by_contra! hzero
    apply hne
    rintro z ⟨w,rfl⟩
    have he := hzero w
    simp only [ContinuousLinearMap.comp_apply] at he
    change (fderiv ℝ (Log y) (ψ a)) (fderiv ℝ ψ (χ (ψ a)) w) ∈ H
    rw [ha.2]
    exact (hQ _).1 he)
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show Prod.mk y ⁻¹' S ⊆ ψ '' A from ?_)).trans_eq hn
  intro x hx
  have hInv := (hchart (y,x) hx.1).1
  refine ⟨χ x,?_,hInv⟩
  change (y,ψ (χ x)) ∈ S ∧ χ (ψ (χ x)) = χ x
  rw [hInv]
  exact ⟨hx,rfl⟩

end Falconer
