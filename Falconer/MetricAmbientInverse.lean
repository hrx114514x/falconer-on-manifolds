import Falconer.MetricNormalRay

/-! A common inverse for ambient normal charts built from the actual
positive inverse metric. The caller supplies a coordinate collar. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_metricAmbientInverse {G : E → E →L[ℝ] E}
    {U : Set E} (hG : ContDiffOn ℝ ∞ G U)
    (hGpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    (Exp : E × E → E) (hE : ContDiff ℝ ∞ Exp)
    (hzero : ∀ x, Exp (x,0) = x)
    (hjet : ∀ v, HasDerivAt (fun t : ℝ ↦ Exp (0,t • v)) v 0)
    {D : Set ((ℝ × E) × E)} (hD : IsOpen D)
    (hq : ∀ w ∈ D, w.1.2 ≠ 0)
    (hx : ∀ w ∈ D, w.1.1 • ambientNormalFoot (radialNormalize w.1.2) w.2 ∈ U)
    {C O : Set E} (hC : IsCompact C) (hO : IsOpen O) (hOC : O ⊆ C)
    {r S : ℝ} (hr : 0 < r) (hS : 0 < S)
    (hc : ∀ e ∈ Icc (-r) r, ∀ q ∈ C, ∀ u ∈ closedBall (0 : E) S, ((e,q),u) ∈ D)
    (hnz : ∃ x : E, ‖x‖ ≠ 0) :
    ∃ δ > 0, ∃ g : (ℝ × E) × E → E,
      let P := Ioo (-δ) δ ×ˢ O
      let f := ambientNormalChart Exp (fun x ↦ (G x).inverse)
      ContDiffOn ℝ ∞ g (P ×ˢ ball (0 : E) (S/4)) ∧
      (∀ p ∈ P, ∀ z ∈ ball (0 : E) (S/4), g (p,z) ∈ closedBall (0 : E) (S/2) ∧
        f (p,g (p,z)) = z) ∧
      (∀ p ∈ P, ∀ z ∈ ball (0 : E) (S/4), ∀ x ∈ ball (0 : E) S,
        f (p,x) = z → x = g (p,z)) := by
  let K := fun x ↦ (G x).inverse
  have hK := contDiffOn_coordinateMetric_inverse hG hGpos
  have hKid : K 0 = ContinuousLinearMap.id ℝ E := by
    ext v
    have h := metric_inverse_left (G 0) (hGpos _ h0) v
    change (G 0).inverse v = v
    simpa only [hG0, ContinuousLinearMap.id_apply] using h
  have hpos (w : (ℝ × E) × E) (hw : w ∈ D) :
      let a := radialNormalize w.1.2
      0 < ⟪a,K (w.1.1 • ambientNormalFoot a w.2) a⟫_ℝ := by
    have hn := norm_radialNormalize_of_ne_zero w.1.2 (hq w hw)
    have ha : radialNormalize w.1.2 ≠ 0 := by
      intro he
      simp [he] at hn
    exact metric_inverse_pos _ (hGpos _ (hx w hw)) ha
  let B : ℝ × (E × E) → (ℝ × E) × E := fun x ↦ ((x.1,x.2.1),x.2.2)
  have hB : ContDiff ℝ ∞ B := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hF := (contDiffOn_ambientNormalChart Exp K hE hK hq hx hpos).comp
    hB.contDiffOn (fun _ hw ↦ hw)
  exact exists_compact_local_inverse _ (hD.preimage hB.continuous) hF hC hO hOC hr hS
    (fun x hw ↦ hc x.1 hw.1 x.2.1 hw.2.1 x.2.2 hw.2.2)
    (fun p hw ↦ ambientNormalChart_zero Exp K hKid hjet p.1 p.2 (hq _ hw))
    (fun e q hw ↦ ambientNormalChart_at_origin Exp K hE hzero hjet e q (hq _ hw) hKid) hnz

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem exists_metricNormalCollar {U : Set E} (hU : IsOpen U) (h0 : (0:E) ∈ U)
    {C : Set E} (hC : ∀ q ∈ C, q ≠ 0) {S : ℝ} (hS : 0 < S) :
    ∃ r > 0, ∃ D : Set ((ℝ × E) × E), IsOpen D ∧
      (∀ w ∈ D, w.1.2 ≠ 0) ∧
      (∀ w ∈ D, w.1.1 • ambientNormalFoot (radialNormalize w.1.2) w.2 ∈ U) ∧
      ∀ e ∈ Icc (-r) r, ∀ q ∈ C, ∀ u ∈ closedBall (0 : E) S, ((e,q),u) ∈ D := by
  obtain ⟨b,hb,hbU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let A : Set ((ℝ × E) × E) := {w | w.1.2 ≠ 0}
  let phys : (ℝ × E) × E → E :=
    fun w ↦ w.1.1 • ambientNormalFoot (radialNormalize w.1.2) w.2
  have hq : Continuous (fun w : (ℝ × E) × E ↦ w.1.2) := continuous_snd.comp continuous_fst
  have hA : IsOpen A := isOpen_ne_fun hq continuous_const
  have hrad : ContinuousOn (fun w : (ℝ × E) × E ↦ radialNormalize w.1.2) A :=
    (hq.norm.continuousOn.inv₀ (fun w hw ↦ norm_ne_zero_iff.mpr hw)).smul hq.continuousOn
  have hu : ContinuousOn (fun w : (ℝ × E) × E ↦ w.2) A := continuous_snd.continuousOn
  have he : ContinuousOn (fun w : (ℝ × E) × E ↦ w.1.1) A :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hphys : ContinuousOn phys A := he.smul (hu.sub ((hu.inner hrad).smul hrad))
  let r := b / (4*S)
  have hr : 0 < r := div_pos hb (by positivity)
  refine ⟨r,hr,A ∩ phys ⁻¹' U,hphys.isOpen_inter_preimage hA hU,
    fun _ hw ↦ hw.1,fun _ hw ↦ hw.2,?_⟩
  intro e he' q hq' u hu'
  have hq0 := hC q hq'
  refine ⟨hq0,hbU ?_⟩
  rw [mem_ball,dist_zero_right]
  change ‖e • ambientNormalFoot (radialNormalize q) u‖ < b
  have ha := norm_radialNormalize_of_ne_zero q hq0
  have hnorm : ‖u‖ ≤ S := by simpa using hu'
  calc
    _ ≤ |e| * (2*S) := by
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,ha,mul_one]
      have hh := abs_real_inner_le_norm u (radialNormalize q)
      rw [ha,mul_one] at hh
      unfold ambientNormalTime
      linarith
    _ ≤ r * (2*S) := mul_le_mul_of_nonneg_right (abs_le.mpr he') (by positivity)
    _ < b := by
      have hh : r * (2*S) = b/2 := by dsimp [r]; field_simp [hS.ne']; ring
      rw [hh]
      linarith

/-- Shrink physical scale and velocity scale independently. The unit normal
need not itself lie in the small spray-input ball. -/
theorem exists_uniform_metricNormalRayInputs {G : E → E →L[ℝ] E}
    {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) (h0 : (0:E) ∈ U)
    {C : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε) :
    ∃ ρ > 0, ∃ δ > 0, ∀ e, |e| < δ → ∀ q ∈ C, ∀ u ∈ closedBall (0:E) S,
      let θ := radialNormalize q
      let p := e • ambientNormalFoot θ u
      let t := e * ambientNormalTime θ u
      let n := movingMetricNormal (G p).inverse θ
      (p,ρ • n) ∈ closedBall (0 : E × E) ε ∧ |t| ≤ ρ := by
  obtain ⟨r,hr,D,_,hq,hx,hcollar⟩ := exists_metricNormalCollar hU h0 hC₀ hS
  let B : ℝ × (E × E) → (ℝ × E) × E := fun x ↦ ((x.1,x.2.1),x.2.2)
  let K := C ×ˢ closedBall (0:E) S
  let A := Icc (-r) r ×ˢ K
  let θ : ℝ × (E × E) → E := fun z ↦ radialNormalize z.2.1
  let p : ℝ × (E × E) → E := fun z ↦ z.1 • ambientNormalFoot (θ z) z.2.2
  let t : ℝ × (E × E) → ℝ := fun z ↦ z.1 * ambientNormalTime (θ z) z.2.2
  let n : ℝ × (E × E) → E := fun z ↦ movingMetricNormal (G (p z)).inverse (θ z)
  have hc (z : ℝ × (E × E)) (hz : z ∈ A) : B z ∈ D :=
    hcollar z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2
  have hqcd : ContDiffOn ℝ ∞ (fun z : ℝ × (E × E) ↦ z.2.1) A :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hθ : ContDiffOn ℝ ∞ θ A :=
    ((hqcd.norm ℝ (fun z hz ↦ hq (B z) (hc z hz))).inv
      (fun z hz ↦ norm_ne_zero_iff.mpr (hq (B z) (hc z hz)))).smul hqcd
  have hu : ContDiffOn ℝ ∞ (fun z : ℝ × (E × E) ↦ z.2.2) A :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hpcd : ContDiffOn ℝ ∞ p A :=
    contDiff_fst.contDiffOn.smul (hu.sub ((hu.inner ℝ hθ).smul hθ))
  have htcd : ContDiffOn ℝ ∞ t A := contDiff_fst.contDiffOn.mul (hu.inner ℝ hθ)
  have hnc : ContDiffOn ℝ ∞ n A := by
    refine contDiffOn_movingMetricNormal
      ((contDiffOn_coordinateMetric_inverse hG hpos).comp hpcd
        (fun z hz ↦ hx (B z) (hc z hz))) hθ ?_
    intro z hz
    refine metric_inverse_pos _ (hpos _ (hx (B z) (hc z hz))) ?_
    have hn := norm_radialNormalize_of_ne_zero z.2.1 (hq _ (hc z hz))
    change radialNormalize z.2.1 ≠ 0
    intro he
    simp [he] at hn
  have hK : IsCompact K := hC.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hnc.continuousOn
  let ρ := ε / (|M| + 1)
  have hρ : 0 < ρ := div_pos hε (by positivity)
  obtain ⟨a,ha,hpbound⟩ :=
    compact_uniform_parameter_zero_on_collar hK hr hpcd.continuousOn hε
  obtain ⟨b,hb,htbound⟩ :=
    compact_uniform_parameter_zero_on_collar hK hr htcd.continuousOn hρ
  refine ⟨ρ,hρ,min r (min a b),lt_min hr (lt_min ha hb),?_⟩
  intro e he q hq' u hu'
  have hz : (e,q,u) ∈ A := ⟨abs_le.mp (he.le.trans (min_le_left _ _)),hq',hu'⟩
  have hpa := hpbound e (he.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (q,u) ⟨hq',hu'⟩
  have htb := htbound e (he.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    (q,u) ⟨hq',hu'⟩
  change (p (e,q,u),ρ • n (e,q,u)) ∈ closedBall (0:E × E) ε ∧ |t (e,q,u)| ≤ ρ
  refine ⟨?_,(by simpa only [t,zero_mul,Real.dist_eq,sub_zero] using htb.le)⟩
  apply mem_closedBall.mpr
  change dist (p (e,q,u),ρ • n (e,q,u)) (0,0) ≤ ε
  rw [Prod.dist_eq,max_le_iff]
  constructor
  · change dist (p (e,q,u)) 0 ≤ ε
    simpa only [p,zero_smul] using hpa.le
  · change dist (ρ • n (e,q,u)) 0 ≤ ε
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    calc
      _ ≤ ρ * (|M| + 1) :=
        mul_le_mul_of_nonneg_left ((hM _ hz).trans (by linarith [le_abs_self M])) hρ.le
      _ = ε := div_mul_cancel₀ _ (by positivity)

end Falconer
