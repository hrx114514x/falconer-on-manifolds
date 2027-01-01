import Falconer.MetricAngularFootprint
import Falconer.MetricAmbientInverse

/-! The metric footprint is a uniformly near-identity map on the enlarged
scaled foot ball. The smallness bound is derived at the flat scale. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

noncomputable def metricFootprintFactor (G : E → E →L[ℝ] E) (x a : E) : ℝ :=
  (Real.sqrt ⟪a,(G x).inverse a⟫_ℝ)⁻¹

theorem exists_uniform_metricFootprint_injOn {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    {S : ℝ} (hS : 0 < S) :
    ∃ δ > (0:ℝ), ∀ e, |e| < δ → ∀ q ∈ C,
      InjOn (fun p : E ↦ metricFootprintFactor G (e • p) (radialNormalize q) • p)
        (closedBall (0:E) S) := by
  obtain ⟨b,hb,hbU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let r := b/(2*S)
  have hr : 0 < r := div_pos hb (by positivity)
  let L : ℝ × (E × E) → E := fun w ↦ w.1 • w.2.2
  let A : Set (ℝ × (E × E)) := {w | w.2.1 ≠ 0} ∩ L ⁻¹' U
  let B := C ×ˢ closedBall (0:E) S
  let q0 : ℝ × (E × E) → E := fun w ↦ w.2.1
  let a : ℝ × (E × E) → E := fun w ↦ radialNormalize (q0 w)
  let c : ℝ × (E × E) → ℝ := fun w ↦ metricFootprintFactor G (L w) (a w)
  let F : ℝ × (E × E) → E := fun w ↦ c w • w.2.2
  have hq : ContDiff ℝ ∞ q0 := contDiff_fst.comp contDiff_snd
  have hL : ContDiff ℝ ∞ L := contDiff_fst.smul (contDiff_snd.comp contDiff_snd)
  have hA : IsOpen A := (isOpen_ne_fun hq.continuous continuous_const).inter
    (hU.preimage hL.continuous)
  have hac : ContDiffOn ℝ ∞ a A :=
    ((hq.contDiffOn.norm ℝ (fun _ h ↦ h.1)).inv
      (fun _ h ↦ norm_ne_zero_iff.mpr h.1)).smul hq.contDiffOn
  have hnorm (w : ℝ × (E × E)) (hw : w ∈ A) : ‖a w‖ = 1 :=
    norm_radialNormalize_of_ne_zero _ hw.1
  have han (w : ℝ × (E × E)) (hw : w ∈ A) : a w ≠ 0 := by
    intro h
    have hh := hnorm w hw
    simp [h] at hh
  have hcpos (w : ℝ × (E × E)) (hw : w ∈ A) :
      0 < ⟪a w,(G (L w)).inverse (a w)⟫_ℝ :=
    metric_inverse_pos _ (hp _ hw.2) (han _ hw)
  have hK := (contDiffOn_coordinateMetric_inverse hG hp).comp hL.contDiffOn
    (fun w (hw : w ∈ A) ↦ hw.2)
  have hcc : ContDiffOn ℝ ∞ c A :=
    ((hac.inner ℝ (hK.clm_apply hac)).sqrt (fun w hw ↦ (hcpos w hw).ne')).inv
      (fun w hw ↦ (Real.sqrt_pos.2 (hcpos w hw)).ne')
  have hF : ContDiffOn ℝ ∞ F A :=
    hcc.smul (contDiff_snd.comp contDiff_snd).contDiffOn
  have hcollar : Icc (-r) r ×ˢ B ⊆ A := by
    rintro ⟨e,q,p⟩ h
    refine ⟨hC₀ _ h.2.1,hbU ?_⟩
    have hn : ‖p‖ ≤ S := by
      simpa using (show p ∈ closedBall (0:E) S from h.2.2)
    rw [mem_ball,dist_zero_right]
    change ‖e • p‖ < b
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ r*S := mul_le_mul (abs_le.mpr h.1) hn (norm_nonneg _) hr.le
      _ = b/2 := by dsimp [r]; field_simp [hS.ne']; ring
      _ < b := by linarith
  have hflat (v : E × E) (hv : ((0:ℝ),v) ∈ A) : F (0,v) = v.2 := by
    have hh : (G 0).inverse (a (0,v)) = a (0,v) := by
      have hi := metric_inverse_left (G 0) (hp _ h0) (a (0,v))
      simpa only [hG0,ContinuousLinearMap.id_apply] using hi
    change (Real.sqrt ⟪a (0,v),(G ((0:ℝ) • v.2)).inverse (a (0,v))⟫_ℝ)⁻¹ • v.2 = v.2
    rw [zero_smul,hh,real_inner_self_eq_norm_sq,hnorm _ hv]
    norm_num
  obtain ⟨δ,hδ,hbnd⟩ := compact_uniform_spatial_fderiv_close_id hA hF
    (hC.prod (isCompact_closedBall _ _)) hr hcollar hflat (by norm_num : (0:ℝ) < 1/2)
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro e he q hq'
  let f : E → E := fun p ↦ F (e,q,p)
  have hd (p : E) (h : p ∈ closedBall (0:E) S) : DifferentiableAt ℝ f p := by
    have hmem : (e,q,p) ∈ Icc (-r) r ×ˢ B :=
      ⟨abs_le.mp (he.le.trans (min_le_right _ _)),hq',h⟩
    have hx := hcollar hmem
    have ht := (hF.contDiffAt (hA.mem_nhds hx)).differentiableAt (by simp)
    have hin : DifferentiableAt ℝ (fun x : E ↦ (e,q,x)) p :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
    exact ht.comp p hin
  apply angular_footprint_injOn_of_derivative_error (convex_closedBall _ _)
    (k := (1/2:ℝ)) (by norm_num)
  · intro p h
    exact (hd p h).sub differentiableAt_id
  · intro p h
    change ‖fderiv ℝ (fun x ↦ f x - id x) p‖ ≤ _
    rw [fderiv_sub (hd p h) differentiableAt_id,fderiv_id]
    exact (hbnd e (he.trans_le (min_le_left _ _)) (q,p) ⟨hq',h⟩).le

theorem exists_uniform_physicalMetricFootprint_injOn
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0) :
    ∃ r > (0:ℝ), ∀ q ∈ C,
      InjOn (fun p : E ↦ metricFootprintFactor G p (radialNormalize q) • p)
        (closedBall (0:E) r) := by
  obtain ⟨δ,hδ,H⟩ :=
    exists_uniform_metricFootprint_injOn hU hG hp h0 hG0 hC hC₀ (S := 1) zero_lt_one
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  refine ⟨r,hr,fun q hq ↦ ?_⟩
  have hsmall : |r| < δ := by rw [abs_of_pos hr]; exact half_lt_self hδ
  have hi := H r hsmall q hq
  intro x hx y hy hxy
  have hmem (z : E) (hz : z ∈ closedBall (0:E) r) :
      r⁻¹ • z ∈ closedBall (0:E) 1 := by
    have hzz : ‖z‖ ≤ r := by simpa using hz
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left hzz (inv_nonneg.mpr hr.le)).trans
      (le_of_eq (inv_mul_cancel₀ hr.ne'))
  have hs (z : E) : r • (r⁻¹ • z) = z := by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have h := hi (hmem _ hx) (hmem _ hy) (by
    change metricFootprintFactor G (r • (r⁻¹ • x)) (radialNormalize q) • (r⁻¹ • x) =
      metricFootprintFactor G (r • (r⁻¹ • y)) (radialNormalize q) • (r⁻¹ • y)
    rw [hs,hs,smul_comm (metricFootprintFactor G x (radialNormalize q)) r⁻¹,
      smul_comm (metricFootprintFactor G y (radialNormalize q)) r⁻¹]
    exact congrArg (fun v : E ↦ r⁻¹ • v) hxy)
  have hh := congrArg (fun v : E ↦ r • v) h
  simpa only [hs] using hh

end Falconer
