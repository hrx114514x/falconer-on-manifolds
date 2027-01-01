import Falconer.SmoothPatchUnequalTangent
import Mathlib.MeasureTheory.Measure.Prod

/-! Identify the true tangent of an exponential plate using the local
inverse equations, and remove its unequal-tangent intersection with
the original chart and original product measure. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace Falconer

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiating the actual two local inverse equations gives both
inverse linear maps, without assuming a formal inverse derivative. -/
theorem smoothPatch_expLog_derivative_inverse
    (Exp Log : E → E) (x : E) (D B : E →L[ℝ] E)
    (hExp : HasFDerivAt Exp D (Log x)) (hLog : HasFDerivAt Log B x)
    (hE : Exp (Log x) = x)
    (hright : ∀ᶠ z in 𝓝 x, Exp (Log z) = z)
    (hleft : ∀ᶠ w in 𝓝 (Log x), Log (Exp w) = w) :
    (∀ u, D (B u) = u) ∧ (∀ w, B (D w) = w) := by
  have h₁ := (hExp.comp x hLog).congr_of_eventuallyEq
    (hright.mono fun z hz => hz.symm)
  have h₁' := h₁.unique (hasFDerivAt_id x)
  have hLog' : HasFDerivAt Log B (Exp (Log x)) := hE.symm ▸ hLog
  have h₂ := (hLog'.comp (Log x) hExp).congr_of_eventuallyEq
    (hleft.mono fun z hz => hz.symm)
  have h₂' := h₂.unique (hasFDerivAt_id (Log x))
  exact ⟨fun u => congrArg (fun L : E →L[ℝ] E => L u) h₁',
    fun w => congrArg (fun L : E →L[ℝ] E => L w) h₂'⟩

/-- The normal derivative kernel equals the image of the pin tangent
under the derivative of the actual exponential. -/
theorem smoothPatch_plate_kernel_eq_map
    (Q : E →L[ℝ] W) (H : Submodule ℝ E)
    (hQ : LinearMap.ker Q.toLinearMap = H)
    (D B : E →L[ℝ] E) (hDB : ∀ u, D (B u) = u)
    (hBD : ∀ w, B (D w) = w) :
    LinearMap.ker (Q.comp B).toLinearMap = H.map D.toLinearMap := by
  ext u
  change Q (B u) = 0 ↔ u ∈ H.map D.toLinearMap
  constructor
  · intro hu
    refine Submodule.mem_map.mpr ⟨B u, ?_, hDB u⟩
    rw [← hQ]
    exact hu
  · rintro ⟨w,hw,rfl⟩
    change Q (B (D w)) = 0
    rw [hBD]
    rw [← hQ] at hw
    exact hw

/-- The derivative of the actual parametrized exponential plate on H
has precisely the mapped tangent, not just an inclusion into it. -/
theorem smoothPatch_exp_plate_range
    (Exp : E → E) (z : E) (D : E →L[ℝ] E)
    (hExp : HasFDerivAt Exp D z) (H : Submodule ℝ E)
    [CompleteSpace H] (hz : z ∈ H) :
    LinearMap.range (fderiv ℝ (fun t : H => Exp (t : E)) ⟨z,hz⟩).toLinearMap =
      H.map D.toLinearMap := by
  have hd := hExp.comp (⟨z,hz⟩ : H)
    H.subtypeL.hasFDerivAt
  rw [show (fun t : H => Exp (t : E)) = Exp ∘ H.subtypeL from rfl, hd.fderiv]
  ext u
  constructor
  · rintro ⟨w,rfl⟩
    exact Submodule.mem_map.mpr ⟨w,w.property,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,rfl⟩

/-- Actual inverse exponential and logarithm give the equal kernel
identity, and the known Frostman-null unequal-tangent result can be
applied with the true exponential tangent as the comparison plane. -/
theorem FrostmanBound.null_unequal_actual_exp_plate {d m : ℕ}
    {μ : Measure (Fin d → ℝ)} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Exp Log : (Fin d → ℝ) → (Fin d → ℝ))
    (Q : (Fin d → ℝ) →L[ℝ] W)
    (H : Submodule ℝ (Fin d → ℝ)) (hQ : LinearMap.ker Q.toLinearMap = H)
    (ψ : (Fin (m+1) → ℝ) → (Fin d → ℝ))
    (A : Set (Fin (m+1) → ℝ))
    (hA : ∀ a ∈ A,
      Log (ψ a) ∈ H ∧ ContDiffAt ℝ 1 Log (ψ a) ∧ ContDiffAt ℝ 1 ψ a ∧
      DifferentiableAt ℝ Exp (Log (ψ a)) ∧ Exp (Log (ψ a)) = ψ a ∧
      (∀ᶠ z in 𝓝 (ψ a), Exp (Log z) = z) ∧
      (∀ᶠ w in 𝓝 (Log (ψ a)), Log (Exp w) = w) ∧
      let T := LinearMap.range (fderiv ℝ ψ a).toLinearMap
      let P := H.map (fderiv ℝ Exp (Log (ψ a))).toLinearMap
      Module.finrank ℝ T = Module.finrank ℝ P ∧ T ≠ P) :
    μ (ψ '' A) = 0 := by
  apply h.null_unequal_tangent_log_plate hm Log Q ψ A
  intro a ha
  obtain ⟨hz,hLog,hψ,hExp,hE,hright,hleft,hdim,hne⟩ := hA a ha
  obtain ⟨hDB,hBD⟩ := smoothPatch_expLog_derivative_inverse Exp Log (ψ a)
    _ _ hExp.hasFDerivAt (hLog.differentiableAt le_rfl).hasFDerivAt hE hright hleft
  have he := smoothPatch_plate_kernel_eq_map Q H hQ _ _ hDB hBD
  refine ⟨?_,hLog,hψ,?_,?_⟩
  · rw [← hQ] at hz
    exact hz
  · rw [he]
    exact hdim
  · rw [he]
    exact hne

/-- The original ambient-pair regular normal zero relation, whose
derivative is the actual chart derivative evaluated using a local
coordinate inverse. Fubini removes this set for the original laws;
no measurability or change-of-variables for the scalar detecting
coordinate is required. -/
theorem FrostmanBound.null_joint_regular_log_plate {d m : ℕ}
    {μ ν : Measure (Fin d → ℝ)} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Log : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (Q : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] W)
    (ψ : (Fin (m+1) → ℝ) → (Fin d → ℝ))
    (χ : (Fin d → ℝ) → (Fin (m+1) → ℝ))
    (U : Set ((Fin d → ℝ) × (Fin d → ℝ))) (hU : IsOpen U)
    (hψχ : ∀ p ∈ U, ψ (χ p.2) = p.2)
    (hLog : ∀ p ∈ U, ContDiffAt ℝ 1 (Log p.1) p.2)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 1 ψ (χ p.2))
    (hg : ContinuousOn (fun p => Q p.1 (Log p.1 p.2)) U)
    (hD : ContinuousOn (fun p => (Q p.1).comp
      ((fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2)))) U) :
    ν.prod μ {p ∈ U | Q p.1 (Log p.1 p.2) = 0 ∧
      (Q p.1).comp ((fderiv ℝ (Log p.1) p.2).comp
        (fderiv ℝ ψ (χ p.2))) ≠ 0} = 0 := by
  let S := {p ∈ U | Q p.1 (Log p.1 p.2) = 0 ∧
      (Q p.1).comp ((fderiv ℝ (Log p.1) p.2).comp
        (fderiv ℝ ψ (χ p.2))) ≠ 0}
  have hS : MeasurableSet S := smoothPatch_regular_zero_measurable U hU _ _ hg hD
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
  have hn := h.null_regular_normal_fin_patch hm (fun a => Q y (Log y (ψ a))) ψ A hA
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show Prod.mk y ⁻¹' S ⊆ ψ '' A from ?_)).trans_eq hn
  intro x hx
  change (y,x) ∈ S at hx
  obtain ⟨hxU,hxz,hxD⟩ := hx
  have hcx := hψχ (y,x) hxU
  refine ⟨χ x,?_,hcx⟩
  change (y,ψ (χ x)) ∈ U ∧ Q y (Log y (ψ (χ x))) = 0 ∧
    (Q y).comp ((fderiv ℝ (Log y) (ψ (χ x))).comp (fderiv ℝ ψ (χ x))) ≠ 0 ∧
      χ (ψ (χ x)) = χ x
  rw [hcx]
  exact ⟨hxU,hxz,hxD,rfl⟩

/-- The ordinary joint smooth logarithm and smooth chart on open
collars supply continuous normal defining function and coordinate
derivative; only continuity of the ambient coordinate inverse and
pin-dependent normal projection is needed. -/
theorem smoothPatch_joint_normal_continuity
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Log : E × E → E) (Q : E → E →L[ℝ] W) (ψ : V → E) (χ : E → V)
    (U : Set (E × E)) (hU : IsOpen U) (P : Set V) (hP : IsOpen P)
    (hLog : ContDiffOn ℝ 2 Log U) (hQ : Continuous Q)
    (hψ : ContDiffOn ℝ 2 ψ P) (hχ : Continuous χ)
    (hχP : ∀ p ∈ U, χ p.2 ∈ P) :
    ContinuousOn (fun p => Q p.1 (Log p)) U ∧
    ContinuousOn (fun p => (Q p.1).comp
      ((fderiv ℝ (fun x => Log (p.1,x)) p.2).comp (fderiv ℝ ψ (χ p.2)))) U := by
  have hq : ContinuousOn (fun p : E × E => Q p.1) U :=
    (hQ.comp continuous_fst).continuousOn
  refine ⟨hq.clm_apply hLog.continuousOn, hq.clm_comp ?_⟩
  have hC : ContinuousOn (fun p => (fderiv ℝ Log p).comp
      (ContinuousLinearMap.inr ℝ E E)) U :=
    (hLog.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_comp
      continuous_const.continuousOn
  have hL : ContinuousOn (fun p : E × E =>
      fderiv ℝ (fun x => Log (p.1,x)) p.2) U := by
    apply hC.congr
    intro p hp
    exact (((hLog.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  exact hL.clm_comp ((hψ.continuousOn_fderiv_of_isOpen hP (by norm_num)).comp
    (hχ.comp continuous_snd).continuousOn hχP)

/-- Actual unequal-tangent pairs form a subset of the Borel
regular-zero relation. Thus even without knowing that the specified
subset is measurable its original product outer measure is zero. -/
theorem FrostmanBound.null_joint_unequal_actual_exp_plate {d m : ℕ}
    {μ ν : Measure (Fin d → ℝ)} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Exp Log : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (Q : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] W)
    (H : (Fin d → ℝ) → Submodule ℝ (Fin d → ℝ))
    (hQ : ∀ y, LinearMap.ker (Q y).toLinearMap = H y)
    (ψ : (Fin (m+1) → ℝ) → (Fin d → ℝ))
    (χ : (Fin d → ℝ) → (Fin (m+1) → ℝ))
    (U : Set ((Fin d → ℝ) × (Fin d → ℝ))) (hU : IsOpen U)
    (hψχ : ∀ p ∈ U, ψ (χ p.2) = p.2)
    (hLog : ∀ p ∈ U, ContDiffAt ℝ 1 (Log p.1) p.2)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 1 ψ (χ p.2))
    (hg : ContinuousOn (fun p => Q p.1 (Log p.1 p.2)) U)
    (hD : ContinuousOn (fun p => (Q p.1).comp
      ((fderiv ℝ (Log p.1) p.2).comp (fderiv ℝ ψ (χ p.2)))) U)
    (A : Set ((Fin d → ℝ) × (Fin d → ℝ))) (hAU : A ⊆ U)
    (hA : ∀ p ∈ A,
      Log p.1 p.2 ∈ H p.1 ∧ DifferentiableAt ℝ (Exp p.1) (Log p.1 p.2) ∧
      Exp p.1 (Log p.1 p.2) = p.2 ∧
      (∀ᶠ z in 𝓝 p.2, Exp p.1 (Log p.1 z) = z) ∧
      (∀ᶠ w in 𝓝 (Log p.1 p.2), Log p.1 (Exp p.1 w) = w) ∧
      let T := LinearMap.range (fderiv ℝ ψ (χ p.2)).toLinearMap
      let P := (H p.1).map (fderiv ℝ (Exp p.1) (Log p.1 p.2)).toLinearMap
      Module.finrank ℝ T = Module.finrank ℝ P ∧ T ≠ P) :
    ν.prod μ A = 0 := by
  have hn := h.null_joint_regular_log_plate (ν := ν) hm Log Q ψ χ U hU hψχ hLog hψ hg hD
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show A ⊆ {p ∈ U | Q p.1 (Log p.1 p.2) = 0 ∧
      (Q p.1).comp ((fderiv ℝ (Log p.1) p.2).comp
        (fderiv ℝ ψ (χ p.2))) ≠ 0} from ?_)).trans_eq hn
  intro p hp
  obtain ⟨hz,hExp,hE,hright,hleft,hdim,hne⟩ := hA p hp
  obtain ⟨hDB,hBD⟩ := smoothPatch_expLog_derivative_inverse (Exp p.1) (Log p.1) p.2
    _ _ hExp.hasFDerivAt ((hLog p (hAU hp)).differentiableAt le_rfl).hasFDerivAt
    hE hright hleft
  have he := smoothPatch_plate_kernel_eq_map (Q p.1) (H p.1) (hQ p.1) _ _ hDB hBD
  rw [← he] at hdim hne
  refine ⟨hAU hp,?_,?_⟩
  · rw [← hQ p.1] at hz
    exact hz
  · obtain ⟨v,hv⟩ := smoothPatch_unequal_tangent_detect
      ((Q p.1).comp (fderiv ℝ (Log p.1) p.2))
      (fderiv ℝ ψ (χ p.2)) _ rfl hdim hne
    intro hzero
    apply hv
    exact congrArg (fun L : (Fin (m+1) → ℝ) →L[ℝ] W => L v) hzero

/-- Injective chart and exponential differentials preserve their
parameter dimensions. In particular, equal pin and chart dimensions
supply the equal-rank hypothesis of the unequal-tangent argument. -/
theorem smoothPatch_plate_tangent_finrank
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : V →L[ℝ] E) (D : E →L[ℝ] E)
    (H : Submodule ℝ E) (hC : Function.Injective C)
    (hD : Function.Injective D) (hdim : Module.finrank ℝ V = Module.finrank ℝ H) :
    Module.finrank ℝ (LinearMap.range C.toLinearMap) =
      Module.finrank ℝ (H.map D.toLinearMap) := by
  have he : LinearMap.range (D.toLinearMap.comp H.subtype) =
      H.map D.toLinearMap := by
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      exact Submodule.mem_map.mpr ⟨w,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
  have hi : Function.Injective (D.toLinearMap.comp H.subtype) := by
    intro u v huv
    apply Subtype.ext
    exact hD huv
  rw [← he, LinearMap.finrank_range_of_inj hC,
    LinearMap.finrank_range_of_inj hi, hdim]

end Falconer
