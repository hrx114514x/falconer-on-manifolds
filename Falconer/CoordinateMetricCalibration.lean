import Falconer.PhaseExitMargin

/-! Metric phase calibration on smooth coordinate competitors, including
those that cross the outer ball and later return. This is coordinate path
length; no identification with a manifold distance is assumed. -/
open Set Metric MeasureTheory
open scoped InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def coordinateMetricSpeed (G : E → E →L[ℝ] E) (x v : E) : ℝ :=
  Real.sqrt ⟪G x v,v⟫_ℝ

theorem coordinateMetricPhase_path_lower_bound
    {D : Set E} {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G D) (hT : ContinuousOn T D)
    (hφ : ∀ x ∈ D, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hpos : ∀ x ∈ D, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ D, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ D, ⟪G x (T x),T x⟫_ℝ = 1)
    {a b : ℝ} (hab : a ≤ b) {γ v : ℝ → E} (hmap : MapsTo γ (Icc a b) D)
    (hγ : ContinuousOn γ (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) :
    |φ (γ b) - φ (γ a)| ≤ ∫ t in a..b, coordinateMetricSpeed G (γ t) (v t) := by
  have hΦ : ContinuousOn φ D := fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have hGc := hG.comp hγ hmap
  have hTc := hT.comp hγ hmap
  have hint : ContinuousOn (fun t ↦ ⟪G (γ t) (T (γ t)),v t⟫_ℝ) (Icc a b) :=
    (hGc.clm_apply hTc).inner hv
  have hs : ContinuousOn (fun t ↦ coordinateMetricSpeed G (γ t) (v t)) (Icc a b) :=
    ((hGc.clm_apply hv).inner hv).sqrt
  exact inverse_phase_increment_le_metric_length hab (hΦ.comp hγ hmap)
    (fun t ht ↦ (hφ _ (hmap (Ioo_subset_Icc_self ht))).comp_hasDerivAt t (hd t ht))
    (uIcc_of_le hab ▸ hint).intervalIntegrable (uIcc_of_le hab ▸ hs).intervalIntegrable
    (fun t ht ↦ hpos _ (hmap (Ioo_subset_Icc_self ht)))
    (fun t ht ↦ hsym _ (hmap (Ioo_subset_Icc_self ht)))
    (fun t ht ↦ hunit _ (hmap (Ioo_subset_Icc_self ht)))

theorem coordinateMetricPhase_lower_bound_with_exit
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    {R r m : ℝ} (hm : 0 ≤ m)
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hT : ContinuousOn T (closedBall (0:E) R))
    (hφ : ∀ x ∈ closedBall (0:E) R, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hpos : ∀ x ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ closedBall (0:E) R, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ closedBall (0:E) R, ⟪G x (T x),T x⟫_ℝ = 1)
    (hmetric : ∀ x ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    {a b : ℝ} (hab : a ≤ b) {γ v : ℝ → E}
    (hγ : ContinuousOn γ (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (ha : γ a ∈ ball (0:E) R) (ha' : ‖γ a‖ ≤ r)
    (hi : IntervalIntegrable (fun t ↦ coordinateMetricSpeed G (γ t) (v t)) volume a b)
    (hmargin : |φ (γ b) - φ (γ a)| ≤ m*(R-r)) :
    |φ (γ b) - φ (γ a)| ≤ ∫ t in a..b, coordinateMetricSpeed G (γ t) (v t) := by
  apply phase_competitor_length_of_exit_margin isOpen_ball closure_ball_subset_closedBall
    hγ ha hmargin hi (fun _ _ ↦ Real.sqrt_nonneg _)
  · intro hmap
    exact coordinateMetricPhase_path_lower_bound hG hT hφ hpos hsym hunit hab hmap hγ hv hd
  · intro t ht _ hnot hmap
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hd' (u : ℝ) (hu : u ∈ Ioo a t) : HasDerivAt γ (v u) u :=
      hd u ⟨hu.1,hu.2.trans_le ht.2⟩
    have hs : ContinuousOn (fun u ↦ coordinateMetricSpeed G (γ u) (v u)) (Icc a t) :=
      (((hG.comp (hγ.mono hsub) hmap).clm_apply (hv.mono hsub)).inner (hv.mono hsub)).sqrt
    have hint := (uIcc_of_le ht.1 ▸ hs).intervalIntegrable (μ := volume)
    apply projected_exit_margin_le_length ht.1 hm (hγ.mono hsub) (hv.mono hsub) hd' hint
      (fun u hu ↦ hmetric _ (hmap (Ioo_subset_Icc_self hu)) _) ha'
    simpa only [mem_ball,dist_zero_right,not_lt] using hnot

/-- Straight-segment calibration of a metric phase on a convex set. -/
theorem coordinateMetricPhase_increment_le_euclidean
    {D : Set E} (hD : Convex ℝ D) {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ x ∈ D, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hpos : ∀ x ∈ D, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ D, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ D, ⟪G x (T x),T x⟫_ℝ = 1)
    (hmetric : ∀ x ∈ D, ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    |φ y - φ x| ≤ M * ‖y-x‖ := by
  have hb (z : E) (hz : z ∈ D) : ‖fderiv ℝ φ z‖ ≤ M := by
    rw [(hφ z hz).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro v
    rw [Real.norm_eq_abs]
    have hv := metric_inner_abs_le (G z) (hpos z hz) (hsym z hz) (T z) v
    rw [hunit z hz,Real.sqrt_one,one_mul] at hv
    exact hv.trans (hmetric z hz v)
  exact (hD.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hφ z hz).differentiableAt) hb hx hy)

theorem coordinateMetricSpeed_smul (G : E → E →L[ℝ] E) (x v : E) (k : ℝ) :
    coordinateMetricSpeed G x (k • v) = |k| * coordinateMetricSpeed G x v := by
  unfold coordinateMetricSpeed
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq_eq_abs]

/-- A signed unit-speed ray produces an actual coordinate competitor on
the standard unit interval, also for reversed and coincident endpoints. -/
theorem exists_coordinateMetricRay_segment
    {G : E → E →L[ℝ] E} {U : Set E} {c V : ℝ → E} {I : Set ℝ}
    (hI : Convex ℝ I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hflow : ∀ t ∈ I, c t ∈ U ∧ HasDerivAt c (V t) t ∧
      DifferentiableAt ℝ V t ∧ ⟪G (c t) (V t),V t⟫_ℝ = 1) :
    ∃ γ v : ℝ → E,
      γ 0 = c a ∧ γ 1 = c b ∧ MapsTo γ (Icc 0 1) U ∧
      ContinuousOn γ (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
      (∀ s ∈ Icc 0 1, HasDerivAt γ (v s) s) ∧
      IntervalIntegrable (fun s ↦ coordinateMetricSpeed G (γ s) (v s)) volume 0 1 ∧
      (∫ s in (0:ℝ)..1, coordinateMetricSpeed G (γ s) (v s)) = |b-a| := by
  let α : ℝ → ℝ := fun s ↦ a + s*(b-a)
  let γ := c ∘ α
  let v : ℝ → E := fun s ↦ (b-a) • V (α s)
  have hm (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : α s ∈ I := by
    have he := hI ha hb (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel (1:ℝ) s)
    have heq : (1-s) • a + s • b = α s := by
      change (1-s)*a + s*b = a + s*(b-a)
      ring
    rwa [heq] at he
  have hα (s : ℝ) : HasDerivAt α (b-a) s := by
    change HasDerivAt (fun t ↦ a + t*(b-a)) (b-a) s
    simpa only [id_eq,one_mul] using (((hasDerivAt_id s).mul_const (b-a)).const_add a)
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt γ (v s) s :=
    (hflow _ (hm s hs)).2.1.scomp s (hα s)
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContinuousAt v s :=
    ((hflow _ (hm s hs)).2.2.1.continuousAt.comp (hα s).continuousAt).const_smul _
  refine ⟨γ,v,by simp [γ,α],by simp [γ,α],fun s hs ↦ (hflow _ (hm s hs)).1,
    fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt,
    fun s hs ↦ (hv s hs).continuousWithinAt,hd,?_⟩
  have hs : ∀ s ∈ uIcc (0:ℝ) 1, coordinateMetricSpeed G (γ s) (v s) = |b-a| := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    change coordinateMetricSpeed G (c (α s)) ((b-a) • V (α s)) = |b-a|
    rw [coordinateMetricSpeed_smul,coordinateMetricSpeed,(hflow _ (hm s hs)).2.2.2,
      Real.sqrt_one,mul_one]
  have hcont : ContinuousOn (fun s ↦ coordinateMetricSpeed G (γ s) (v s)) (uIcc 0 1) :=
    continuousOn_const.congr hs
  exact ⟨hcont.intervalIntegrable,by
    rw [intervalIntegral.integral_congr hs,intervalIntegral.integral_const]
    simp [smul_eq_mul]⟩

end Falconer
