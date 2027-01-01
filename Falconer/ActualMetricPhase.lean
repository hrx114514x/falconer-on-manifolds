import Falconer.MetricPhaseDifferential
import Falconer.MetricPhaseCovectors

/-! A genuine signed inverse phase of positive smooth coordinate metrics.
The parameter scale is retained explicitly to make the flat and physical
coordinate conventions unambiguous. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A common signed phase, its physical foot, and its terminal tangent.
The differential identity includes the spatial, angular and scale
derivatives; the tangent has unit metric length. -/
theorem exists_actual_metricPhase {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C)
    {S : ℝ} (hS : 0 < S) (hnz : ∃ x : E, ‖x‖ ≠ 0) :
    ∃ δ > (0:ℝ), ∃ ρ > (0:ℝ), ∃ φ : MetricPhaseInput E → ℝ,
      ∃ P T : MetricPhaseInput E → E, ∃ R : ℝ × (E × E) → E × E,
      let A := (Ioo (-δ) δ ×ˢ O) ×ˢ ball (0:E) (S/4)
      ContDiffOn ℝ ∞ φ A ∧ ContDiffOn ℝ ∞ P A ∧ ContDiffOn ℝ ∞ T A ∧
      (∀ e q q' z, ((e,q),z) ∈ A → ((e,q'),z) ∈ A →
        radialNormalize q' = radialNormalize q → φ ((e,q'),z) = φ ((e,q),z)) ∧
      (∀ e q z, ((e,q),z) ∈ A → ((e,-q),z) ∈ A →
        φ ((e,-q),z) = -φ ((e,q),z)) ∧
      (∃ ψ : MetricPhaseInput E → ℝ, ContDiffOn ℝ ∞ ψ A ∧
        (∀ w ∈ A, φ w = w.1.1 * ψ w) ∧
        (∀ q z, ((0,q),z) ∈ A → ψ ((0,q),z) = ⟪z,radialNormalize q⟫_ℝ) ∧
        (∀ e q q' z, ((e,q),z) ∈ A → ((e,q'),z) ∈ A →
          radialNormalize q' = radialNormalize q → ψ ((e,q'),z) = ψ ((e,q),z)) ∧
        (∀ e q z, ((e,q),z) ∈ A → ((e,-q),z) ∈ A →
          ψ ((e,-q),z) = -ψ ((e,q),z))) ∧
      ∀ w ∈ A,
        let θ := radialNormalize w.1.2
        let x := w.1.1 • w.2
        let c := fun s : ℝ ↦ R (s,(P w,movingMetricNormal (G (P w)).inverse θ))
        P w ∈ U ∧ |φ w| ≤ ρ ∧ (c (φ w)).1 = x ∧ (c (φ w)).2 = T w ∧
        ⟪θ,P w⟫_ℝ = 0 ∧
        (∀ s ∈ Ioo (-2*ρ) (2*ρ), (c s).1 ∈ U ∧
          HasDerivAt (fun r ↦ (c r).1) (c s).2 s ∧
          HasDerivAt (fun r ↦ (c r).2)
            (-metricSprayCoefficient G (c s).1 (c s).2 (c s).2) s ∧
          ⟪G (c s).1 (c s).2,(c s).2⟫_ℝ = 1) ∧
        (∀ h : MetricPhaseInput E,
          fderiv ℝ φ w h = ⟪G x (T w),w.1.1 • h.2 + h.1.1 • w.2⟫_ℝ +
            (Real.sqrt ⟪θ,(G (P w)).inverse θ⟫_ℝ)⁻¹ *
              ⟪P w,fderiv ℝ radialNormalize w.1.2 h.1.2⟫_ℝ) ∧
        (w.1.1 ≠ 0 → HasFDerivAt (fun y : E ↦ φ (w.1,w.1.1⁻¹ • y))
          (innerSL ℝ (G x (T w))) x) ∧
        (‖w.1.2‖ = 1 → HasFDerivAt (fun q : E ↦ φ ((w.1.1,q),w.2))
          (innerSL ℝ ((Real.sqrt ⟪θ,(G (P w)).inverse θ⟫_ℝ)⁻¹ • P w)) w.1.2) ∧ ‖P w‖ ≤ |w.1.1| *S := by
  obtain ⟨δ,hδ,ρ,hρ,ε,_,g,R,hg,hR,hident,hflat,H⟩ :=
    exists_metricInverseRayFamily hU hG hp hsym h0 hG0 hC hC₀ hO hOC hS hnz
  let A := (Ioo (-δ) δ ×ˢ O) ×ˢ ball (0:E) (S/4)
  let B := (scaleSprayVelocity ρ : E × E → E × E) ⁻¹' ball (0:E × E) ε
  have hA : IsOpen A := (isOpen_Ioo.prod hO).prod isOpen_ball
  let direction : MetricPhaseInput E → E := fun w ↦ w.1.2
  let scale : MetricPhaseInput E → ℝ := fun w ↦ w.1.1
  let a : MetricPhaseInput E → E := fun w ↦ radialNormalize (direction w)
  let τ : MetricPhaseInput E → ℝ := fun w ↦ scale w * ambientNormalTime (a w) (g w)
  let p : MetricPhaseInput E → E := fun w ↦ scale w • ambientNormalFoot (a w) (g w)
  let n : MetricPhaseInput E → E := fun w ↦ movingMetricNormal (G (p w)).inverse (a w)
  let Tend : MetricPhaseInput E → E := fun w ↦ (R (τ w,(p w,n w))).2
  have hdir : ContDiff ℝ ∞ direction := contDiff_snd.comp contDiff_fst
  have hsc : ContDiff ℝ ∞ scale := contDiff_fst.comp contDiff_fst
  have hne (w : MetricPhaseInput E) (hw : w ∈ A) : direction w ≠ 0 :=
    hC₀ _ (hOC hw.1.2)
  have ha : ContDiffOn ℝ ∞ a A :=
    ((hdir.contDiffOn.norm ℝ hne).inv (fun w hw ↦ norm_ne_zero_iff.mpr (hne w hw))).smul
      hdir.contDiffOn
  have hτ : ContDiffOn ℝ ∞ τ A := hsc.contDiffOn.mul (hg.inner ℝ ha)
  have hpc : ContDiffOn ℝ ∞ p A :=
    hsc.contDiffOn.smul (hg.sub ((hg.inner ℝ ha).smul ha))
  have hpU (w : MetricPhaseInput E) (hw : w ∈ A) : p w ∈ U := by
    have hh := ((H w hw).2.2.2.2.2.1 0 ⟨by linarith,by linarith⟩).1
    have hi : R (0,(p w,n w)) = (p w,n w) := (H w hw).2.2.1
    change (R (0,(p w,n w))).1 ∈ U at hh
    rwa [hi] at hh
  have ha0 (w : MetricPhaseInput E) (hw : w ∈ A) : a w ≠ 0 := by
    have hh := norm_radialNormalize_of_ne_zero _ (hne w hw)
    change ‖a w‖ = 1 at hh
    intro he
    simp [he] at hh
  have hn : ContDiffOn ℝ ∞ n A :=
    contDiffOn_movingMetricNormal ((contDiffOn_coordinateMetric_inverse hG hp).comp hpc hpU) ha
      (fun w hw ↦ metric_inverse_pos _ (hp _ (hpU w hw)) (ha0 w hw))
  have htime (w : MetricPhaseInput E) (hw : w ∈ A) : τ w ∈ Ioo (-2*ρ) (2*ρ) := by
    have hh : |τ w| ≤ ρ := (H w hw).2.1
    have hz := abs_lt.mp (hh.trans_lt (by linarith : ρ < 2*ρ))
    exact ⟨by linarith [hz.1],hz.2⟩
  have hTend : ContDiffOn ℝ ∞ Tend A :=
    (hR.comp (hτ.prodMk (hpc.prodMk hn)) (fun w hw ↦ ⟨htime w hw,(H w hw).1⟩)).snd
  refine ⟨δ,hδ,ρ,hρ,τ,p,Tend,R,hτ,hpc,hTend,?_,?_,?_,?_⟩
  · intro e q q' z hz hz' hq
    have heq := hident e q q' z hz hz' (Or.inl hq)
    change e * ambientNormalTime (radialNormalize q') (g ((e,q'),z)) =
      e * ambientNormalTime (radialNormalize q) (g ((e,q),z))
    rw [hq,heq]
  · intro e q z hz hz'
    have heq := hident e q (-q) z hz hz' (Or.inr rfl)
    change e * ambientNormalTime (radialNormalize (-q)) (g ((e,-q),z)) =
      -(e * ambientNormalTime (radialNormalize q) (g ((e,q),z)))
    rw [radialNormalize_neg_eq,heq,ambientNormalTime_neg,mul_neg]
  · refine ⟨fun w ↦ ambientNormalTime (a w) (g w), hg.inner ℝ ha, ?_, ?_, ?_, ?_⟩
    · intro w _
      rfl
    · intro q z hz
      change ambientNormalTime (radialNormalize q) (g ((0,q),z)) = _
      rw [hflat q z hz]
      rfl
    · intro e q q' z hz hz' hq
      change ambientNormalTime (radialNormalize q') (g ((e,q'),z)) =
        ambientNormalTime (radialNormalize q) (g ((e,q),z))
      rw [hq,hident e q q' z hz hz' (Or.inl hq)]
    · intro e q z hz hz'
      change ambientNormalTime (radialNormalize (-q)) (g ((e,-q),z)) =
        -ambientNormalTime (radialNormalize q) (g ((e,q),z))
      rw [radialNormalize_neg_eq,hident e q (-q) z hz hz' (Or.inr rfl),ambientNormalTime_neg]
  · intro w hw
    obtain ⟨_,hbound,_,he,hperp,hflow,hPbound⟩ := H w hw
    have HD (h : MetricPhaseInput E) :
        fderiv ℝ τ w h = ⟪G (scale w • w.2) (Tend w),scale w • h.2 + h.1.1 • w.2⟫_ℝ +
          (Real.sqrt ⟪a w,(G (p w)).inverse (a w)⟫_ℝ)⁻¹ *
            ⟪p w,fderiv ℝ radialNormalize w.1.2 h.1.2⟫_ℝ := by
      have Hderiv := metricPhase_fderiv_from_smooth_ray_data hU hG hp hsym hA
        ha hpc hn hτ hρ (B := B) hR (by
          intro w hw
          obtain ⟨hi,ht,hinit,he,hperp,hflow,_⟩ := H w hw
          exact ⟨hi,ht,hinit,he,hperp,rfl,hflow⟩) hw h
      have hdirAt : HasFDerivAt direction
          ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) E)) w :=
        (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp w
          (ContinuousLinearMap.fst ℝ (ℝ × E) E).hasFDerivAt
      have hrad : DifferentiableAt ℝ radialNormalize (direction w) := by
        unfold radialNormalize
        exact ((differentiableAt_id.norm ℝ (hne w hw)).inv (norm_ne_zero_iff.mpr (hne w hw))).smul
          differentiableAt_id
      have heq : fderiv ℝ a w h = fderiv ℝ radialNormalize w.1.2 h.1.2 := by
        have H := (hrad.hasFDerivAt.comp w hdirAt).fderiv
        change fderiv ℝ a w = _ at H
        rw [H]
        rfl
      simpa only [heq] using Hderiv

    have hf := (hτ.contDiffAt (hA.mem_nhds hw)).differentiableAt (by simp)
    refine ⟨hpU w hw,hbound,he,rfl,hperp,hflow,HD,?_,?_,hPbound⟩
    · intro he0
      apply metricPhase_physical_spatial_covector he0 hf
      intro v
      simpa [scale] using HD ((0,0),v)
    · intro hq1
      have hap : a w = w.1.2 := by simp [a,direction,radialNormalize,hq1]
      apply metricPhase_unit_angular_covector hq1 hf (by have hh : ⟪a w,p w⟫_ℝ = 0 := hperp; rwa [hap] at hh)
      intro v
      simpa [scale] using HD ((0,v),0)

end Falconer
