import Falconer.MetricLogCollar
import Falconer.CoordinateMetricCalibration
import Falconer.SmoothPatchLogBounds
import Falconer.PlateRadialNormal

/-! The radial-normal estimate on the same paired Exp/Log chart. The
kernel-distance estimate uses the actual inverse derivative, not an
assumed singular-value estimate or a separately selected transverse plane. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem plate_reverse_unit_derivative (T : E →L[ℝ] E) (w z : E)
    (ρ : ℝ) (hrad : T w = z) :
    T ((-ρ⁻¹) • w) = (-ρ⁻¹) • z := by
  rw [map_smul,hrad]

/-- An explicit kernel witness is obtained by subtracting the inverse
image of the normal component. This also directly bounds distance on
a shifted pin without any singular-value hypothesis. -/
theorem plate_inverse_normal_shifted (H : Submodule ℝ E)
    (T D : E →L[ℝ] E) (hinv : T.comp D = ContinuousLinearMap.id ℝ E)
    (v w : E) {b c : ℝ}
    (hshift : ‖w-v‖ ≤ b) (hband : ‖Hᗮ.orthogonalProjection (T v)‖ ≤ c) :
    Metric.infDist w ((LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap) : Set E)
      ≤ b + ‖D‖*c := by
  let a := Hᗮ.orthogonalProjection (T v)
  let k := v - D (a:E)
  have hid : T (D (a:E)) = (a:E) := congrArg (fun A : E →L[ℝ] E => A (a:E)) hinv
  have hk : k ∈ LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap := by
    change Hᗮ.orthogonalProjection (T k) = 0
    rw [show T k = T v - (a:E) by rw [show k = v-D (a:E) from rfl,map_sub,hid],
        map_sub]
    have ha : Hᗮ.orthogonalProjection (a:E) = a := by simp
    rw [ha]
    exact sub_self _
  apply (Metric.infDist_le_dist_of_mem hk).trans
  rw [dist_eq_norm,show w-k = (w-v)+D (a:E) by dsimp [k]; abel]
  exact (norm_add_le _ _).trans (add_le_add hshift
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hband (norm_nonneg _))))

theorem plate_inverse_normal_residual_shifted (H : Submodule ℝ E)
    (T D : E →L[ℝ] E) (hinv : T.comp D = ContinuousLinearMap.id ℝ E)
    (v w : E) {b c : ℝ}
    (hshift : ‖w-v‖ ≤ b) (hband : ‖Hᗮ.orthogonalProjection (T v)‖ ≤ c) :
    ‖w - ((LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap).orthogonalProjection w : E)‖
      ≤ b + ‖D‖*c := by
  let a := Hᗮ.orthogonalProjection (T v)
  let k := v - D (a:E)
  have hid : T (D (a:E)) = (a:E) := congrArg (fun A : E →L[ℝ] E => A (a:E)) hinv
  have hk : k ∈ LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap := by
    change Hᗮ.orthogonalProjection (T k) = 0
    rw [show T k = T v - (a:E) by rw [show k = v-D (a:E) from rfl,map_sub,hid],
        map_sub]
    have ha : Hᗮ.orthogonalProjection (a:E) = a := by simp
    rw [ha]
    exact sub_self _
  have hnear : ‖w - ((LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap).orthogonalProjection w : E)‖ ≤ ‖w-k‖ := by
    rw [Submodule.orthogonalProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨k,hk⟩ : LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap)
  apply hnear.trans
  rw [show w-k = (w-v)+D (a:E) by dsimp [k]; abel]
  exact (norm_add_le _ _).trans (add_le_add hshift
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hband (norm_nonneg _))))

/-- Exact reverse-ray derivative plus inverse image of the projected
residual yields the separated radial normal estimate. -/
theorem plate_reverse_ray_shifted_normal (H : Submodule ℝ E)
    (T D : E →L[ℝ] E) (hinv : T.comp D = ContinuousLinearMap.id ℝ E)
    (vel z w : E) {ρ ρ₀ C r A M : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hrad : T vel = z) (hband : ‖Hᗮ.orthogonalProjection z‖ ≤ C*r)
    (hshift : ‖w-((-ρ⁻¹) • vel)‖ ≤ A*r) (hD : ‖D‖ ≤ M) :
    Metric.infDist w ((LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap) : Set E)
      ≤ (A + M*C/ρ₀)*r := by
  have h := plateRadialNormal_derivative_bound H T ((-ρ⁻¹) • vel) z
    hρ₀ hρ (plate_reverse_unit_derivative T vel z ρ hrad) hband
  have hc : 0 ≤ C*r/ρ₀ := (norm_nonneg _).trans h
  have hh := plate_inverse_normal_shifted H T D hinv _ w hshift h
  calc
    _ ≤ A*r+M*(C*r/ρ₀) := hh.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hD hc) _)
    _ = _ := by ring

/-- Apply the estimate to an actual shared smooth inverse collar. The
radius is arbitrary positive, permitting actual metric radius or
normalization by coordinate speed. -/
theorem plate_shared_reverse_ray_normal
    (Exp Log : E × E → E) (S T : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (x y : E) (hxy : (x,y) ∈ T) (H : Submodule ℝ E)
    (hγ : fderiv ℝ (fun q => Log (x,q)) y (Log (y,x)) = -Log (x,y))
    (w : E) {ρ ρ₀ C r A M : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hband : ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ C*r)
    (hshift : ‖w-ρ⁻¹ • Log (y,x)‖ ≤ A*r)
    (hD : ‖fderiv ℝ (fun v => Exp (x,v)) (Log (x,y))‖ ≤ M) :
    Metric.infDist w ((LinearMap.ker
      (Hᗮ.orthogonalProjection.comp (fderiv ℝ (fun q => Log (x,q)) y)).toLinearMap) : Set E)
      ≤ (A+M*C/ρ₀)*r := by
  obtain ⟨_,hi⟩ := metricLog_fiber_inverse Exp Log S T hS hT hExp hLog hright hleft x y hxy
  refine plate_reverse_ray_shifted_normal H _ _ hi (-Log (y,x)) (Log (x,y)) w
    hρ₀ hρ ?_ hband ?_ hD
  · rw [map_neg,hγ,neg_neg]
  · simpa only [smul_neg,neg_smul,neg_neg] using hshift

/-- Extract the exact derivative on the backwards Log vector from the
shared actual endpoint reversal and radial derivative identities. -/
theorem plate_shared_reverse_log_derivative
    (Log : E × E → E) (Ray : ℝ × (E × E) → E × E) (x y : E)
    (hrev : Log (y,x) = -(Ray (1,(x,Log (x,y)))).2)
    (hrad : fderiv ℝ (fun q => Log (x,q)) y (Ray (1,(x,Log (x,y)))).2 = Log (x,y)) :
    fderiv ℝ (fun q => Log (x,q)) y (Log (y,x)) = -Log (x,y) := by
  rw [hrev,map_neg,hrad]

/-- Uniform inverse derivative on a compact subcollar, from the
same actual smooth paired maps. No compact family of frames is needed. -/
theorem plate_shared_exp_derivative_bound
    (Exp Log : E × E → E) (S T K : Set (E × E))
    (hS : IsOpen S) (hExp : ContDiffOn ℝ ∞ Exp S)
    (hLog : ContinuousOn Log T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S) :
    ∃ M ≥ (0:ℝ), ∀ p ∈ K, ‖fderiv ℝ (fun v => Exp (p.1,v)) (Log p)‖ ≤ M := by
  let F : E × E → E × E := fun p => (p.1,Log p)
  have hF : ContinuousOn F K :=
    continuous_fst.continuousOn.prodMk (hLog.mono hKT)
  have he : ContinuousOn (fun p => (fderiv ℝ Exp (F p)).comp
       (ContinuousLinearMap.inr ℝ E E)) K :=
    ((hExp.continuousOn_fderiv_of_isOpen hS (by norm_num)).comp hF
      (fun p hp => hright p (hKT hp))).clm_comp continuous_const.continuousOn
  have hc : ContinuousOn (fun p : E × E =>
      fderiv ℝ (fun v => Exp (p.1,v)) (Log p)) K := by
    apply he.congr
    intro p hp
    exact (((hExp.contDiffAt (hS.mem_nhds (hright p (hKT hp)))).differentiableAt
      (by norm_num)).hasFDerivAt.comp (Log p)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 (Log p))).fderiv
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max 0 M,le_max_left _ _,fun p hp => (hM p hp).trans (le_max_right _ _)⟩

/-- Coordinate-unit normalization has the same lower radius as the
metric unit vector up to the metric comparison constant. -/
theorem plate_reverse_coordinate_radius_lower
    (G : E → E →L[ℝ] E) (x w : E) {ρ ρ₀ B : ℝ}
    (hρ₀ : 0 < ρ₀) (hB : 0 < B) (hr : ρ₀ ≤ ρ)
    (hunit : ⟪G x (ρ⁻¹ • w),ρ⁻¹ • w⟫_ℝ = 1)
    (hcmp : coordinateMetricSpeed G x w ≤ B*‖w‖) :
    ρ₀/B ≤ ‖w‖ := by
  have hρ : 0 < ρ := hρ₀.trans_le hr
  have hu : coordinateMetricSpeed G x (ρ⁻¹ • w) = 1 := by
    unfold coordinateMetricSpeed
    rw [hunit,Real.sqrt_one]
  rw [coordinateMetricSpeed_smul,abs_of_pos (inv_pos.mpr hρ)] at hu
  have he : coordinateMetricSpeed G x w = ρ := by
    calc
      _ = ρ*(ρ⁻¹ * coordinateMetricSpeed G x w) := by
        rw [← mul_assoc,mul_inv_cancel₀ hρ.ne',one_mul]
      _ = ρ := by rw [hu,mul_one]
  rw [he] at hcmp
  exact (div_le_iff₀ hB).mpr (by linarith)

/-- In the actual common Exp/Log/Ray collar, the coordinate normalized
backward Log direction obeys the radial-normal estimate with only the
metric comparison constant and inverse derivative bound. -/
theorem plate_shared_coordinate_unit_normal
    (G : E → E →L[ℝ] E)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (S T : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (x y : E) (hxy : (x,y) ∈ T) (H : Submodule ℝ E)
    (hrev : Log (y,x) = -(Ray (1,(x,Log (x,y)))).2)
    (hrad : fderiv ℝ (fun q => Log (x,q)) y (Ray (1,(x,Log (x,y)))).2 = Log (x,y))
    (v : E) {ρ₀ B C r A M : ℝ}
    (hρ₀ : 0 < ρ₀) (hB : 0 < B)
    (hr : ρ₀ ≤ coordinateMetricSpeed G x (Log (x,y)))
    (hunit : ⟪G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ •
      (Ray (1,(x,Log (x,y)))).2),
      ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • (Ray (1,(x,Log (x,y)))).2)⟫_ℝ = 1)
    (hcmp : coordinateMetricSpeed G y (Ray (1,(x,Log (x,y)))).2 ≤
      B*‖(Ray (1,(x,Log (x,y)))).2‖)
    (hband : ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ C*r)
    (hshift : ‖v-‖Log (y,x)‖⁻¹ • Log (y,x)‖ ≤ A*r)
    (hD : ‖fderiv ℝ (fun w => Exp (x,w)) (Log (x,y))‖ ≤ M) :
    Metric.infDist v ((LinearMap.ker
      (Hᗮ.orthogonalProjection.comp (fderiv ℝ (fun q => Log (x,q)) y)).toLinearMap) : Set E)
      ≤ (A+M*C/(ρ₀/B))*r := by
  have hlo := plate_reverse_coordinate_radius_lower G y _ hρ₀ hB hr hunit hcmp
  have hlo' : ρ₀/B ≤ ‖Log (y,x)‖ := by simpa only [hrev,norm_neg] using hlo
  exact plate_shared_reverse_ray_normal Exp Log S T hS hT hExp hLog hright hleft
    x y hxy H (plate_shared_reverse_log_derivative Log Ray x y hrev hrad) v
    (div_pos hρ₀ hB) hlo' hband hshift hD

/-- Quantitative coordinate normalization on a separated pair. The
triangle estimate is valid even if the line segment crosses zero. -/
theorem plate_coordinate_normalization_shift (u v : E) {δ : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ ‖u‖) (hv : δ ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2*‖u-v‖/δ := by
  have hu0 : 0 < ‖u‖ := hδ.trans_le hu
  have hv0 : 0 < ‖v‖ := hδ.trans_le hv
  rw [show ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖u‖⁻¹ • (u-v) + (‖u‖⁻¹-‖v‖⁻¹) • v by rw [smul_sub,sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hu0.le)]
  have hdiff : |‖u‖⁻¹-‖v‖⁻¹| * ‖v‖ = |‖v‖-‖u‖|/‖u‖ := by
    rw [show ‖u‖⁻¹-‖v‖⁻¹ = (‖v‖-‖u‖)/(‖u‖*‖v‖) by
      field_simp [hu0.ne',hv0.ne'],abs_div,abs_of_nonneg (mul_nonneg hu0.le hv0.le)]
    field_simp [hu0.ne',hv0.ne'] <;> ring
  rw [hdiff,inv_mul_eq_div]
  have hnorm : |‖v‖-‖u‖| ≤ ‖u-v‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  calc
    _ ≤ ‖u-v‖/‖u‖ + ‖u-v‖/‖u‖ := by
      gcongr
    _ = 2*‖u-v‖/‖u‖ := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hδ hu

/-! Actual orthogonal residual versions of the same estimates, useful
for subsequent cluster and transverse row steps. -/
theorem plate_reverse_ray_shifted_residual (H : Submodule ℝ E)
    (T D : E →L[ℝ] E) (hinv : T.comp D = ContinuousLinearMap.id ℝ E)
    (vel z w : E) {ρ ρ₀ C r A M : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hrad : T vel = z) (hband : ‖Hᗮ.orthogonalProjection z‖ ≤ C*r)
    (hshift : ‖w-((-ρ⁻¹) • vel)‖ ≤ A*r) (hD : ‖D‖ ≤ M) :
    ‖w - ((LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap).orthogonalProjection w : E)‖
      ≤ (A + M*C/ρ₀)*r := by
  have h := plateRadialNormal_derivative_bound H T ((-ρ⁻¹) • vel) z
    hρ₀ hρ (plate_reverse_unit_derivative T vel z ρ hrad) hband
  have hc : 0 ≤ C*r/ρ₀ := (norm_nonneg _).trans h
  have hh := plate_inverse_normal_residual_shifted H T D hinv _ w hshift h
  calc
    _ ≤ A*r+M*(C*r/ρ₀) := hh.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hD hc) _)
    _ = _ := by ring


theorem plate_shared_reverse_ray_residual
    (Exp Log : E × E → E) (S T : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (x y : E) (hxy : (x,y) ∈ T) (H : Submodule ℝ E)
    (hγ : fderiv ℝ (fun q => Log (x,q)) y (Log (y,x)) = -Log (x,y))
    (w : E) {ρ ρ₀ C r A M : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hband : ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ C*r)
    (hshift : ‖w-ρ⁻¹ • Log (y,x)‖ ≤ A*r)
    (hD : ‖fderiv ℝ (fun v => Exp (x,v)) (Log (x,y))‖ ≤ M) :
    ‖w - ((LinearMap.ker
      (Hᗮ.orthogonalProjection.comp (fderiv ℝ (fun q => Log (x,q)) y)).toLinearMap).orthogonalProjection w : E)‖
      ≤ (A+M*C/ρ₀)*r := by
  obtain ⟨_,hi⟩ := metricLog_fiber_inverse Exp Log S T hS hT hExp hLog hright hleft x y hxy
  refine plate_reverse_ray_shifted_residual H _ _ hi (-Log (y,x)) (Log (x,y)) w
    hρ₀ hρ ?_ hband ?_ hD
  · rw [map_neg,hγ,neg_neg]
  · simpa only [smul_neg,neg_smul,neg_neg] using hshift


theorem plate_shared_coordinate_unit_residual
    (G : E → E →L[ℝ] E)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (S T : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (x y : E) (hxy : (x,y) ∈ T) (H : Submodule ℝ E)
    (hrev : Log (y,x) = -(Ray (1,(x,Log (x,y)))).2)
    (hrad : fderiv ℝ (fun q => Log (x,q)) y (Ray (1,(x,Log (x,y)))).2 = Log (x,y))
    (v : E) {ρ₀ B C r A M : ℝ}
    (hρ₀ : 0 < ρ₀) (hB : 0 < B)
    (hr : ρ₀ ≤ coordinateMetricSpeed G x (Log (x,y)))
    (hunit : ⟪G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ •
      (Ray (1,(x,Log (x,y)))).2),
      ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • (Ray (1,(x,Log (x,y)))).2)⟫_ℝ = 1)
    (hcmp : coordinateMetricSpeed G y (Ray (1,(x,Log (x,y)))).2 ≤
      B*‖(Ray (1,(x,Log (x,y)))).2‖)
    (hband : ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ C*r)
    (hshift : ‖v-‖Log (y,x)‖⁻¹ • Log (y,x)‖ ≤ A*r)
    (hD : ‖fderiv ℝ (fun w => Exp (x,w)) (Log (x,y))‖ ≤ M) :
    ‖v - ((LinearMap.ker
      (Hᗮ.orthogonalProjection.comp (fderiv ℝ (fun q => Log (x,q)) y)).toLinearMap).orthogonalProjection v : E)‖
      ≤ (A+M*C/(ρ₀/B))*r := by
  have hlo := plate_reverse_coordinate_radius_lower G y _ hρ₀ hB hr hunit hcmp
  have hlo' : ρ₀/B ≤ ‖Log (y,x)‖ := by simpa only [hrev,norm_neg] using hlo
  exact plate_shared_reverse_ray_residual Exp Log S T hS hT hExp hLog hright hleft
    x y hxy H (plate_shared_reverse_log_derivative Log Ray x y hrev hrad) v
    (div_pos hρ₀ hB) hlo' hband hshift hD


/-- The same reversed coordinate direction on a compact separated
convex joint collar has one uniform Lipschitz constant, for movement
of the pin, source, or both. No globally smooth moving frame is used. -/
theorem plate_reverse_direction_joint_bound
    (Log : E × E → E) (U K : Set (E × E))
    (hU : IsOpen U) (hLog : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hConv : Convex ℝ K) (hKU : K ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ p ∈ K, ∀ q ∈ K,
      δ ≤ ‖Log p‖ → δ ≤ ‖Log q‖ →
      ‖‖Log p‖⁻¹ • Log p - ‖Log q‖⁻¹ • Log q‖ ≤ C * dist p q := by
  obtain ⟨C,hC,hLip⟩ := smoothPatch_joint_lipschitz_on Log hU hLog hK hConv hKU
  refine ⟨2*C/δ,by positivity,fun p hp q hq hpδ hqδ => ?_⟩
  have hb := hLip p hp q hq
  rw [dist_eq_norm] at hb
  calc
    _ ≤ 2*‖Log p-Log q‖/δ := plate_coordinate_normalization_shift _ _ hδ hpδ hqδ
    _ ≤ 2*(C*dist p q)/δ := by gcongr
    _ = _ := by ring

/-- Uniform actual reverse-row geometry, with constants fixed before
the choice of plate or points. The reference row is in the very same
compact log collar; its displacement is charged to the band scale. -/
theorem plate_shared_reverse_row_uniform
    (G : E → E →L[ℝ] E)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (S T K : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hK : IsCompact K) (hConv : Convex ℝ K) (hKU : K ⊆ T)
    {ρ₀ B C : ℝ} (hρ₀ : 0 < ρ₀) (hB : 0 < B) (hC : 0 ≤ C)
    (hrev : ∀ p ∈ K, Log (p.2,p.1) = -(Ray (1,(p.1,Log p))).2)
    (hrad : ∀ p ∈ K, fderiv ℝ (fun q => Log (p.1,q)) p.2 (Ray (1,(p.1,Log p))).2 = Log p)
    (hunit : ∀ p ∈ K,
      ρ₀ ≤ coordinateMetricSpeed G p.1 (Log p) →
      ⟪G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • (Ray (1,(p.1,Log p))).2),
        ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • (Ray (1,(p.1,Log p))).2)⟫_ℝ = 1)
    (hcmp : ∀ p ∈ K, coordinateMetricSpeed G p.2 (Ray (1,(p.1,Log p))).2 ≤
      B*‖(Ray (1,(p.1,Log p))).2‖) :
    ∃ L > (0:ℝ), ∀ x y x' y' : E, (x,y) ∈ K → (y,x) ∈ K → (y',x') ∈ K →
      ρ₀ ≤ coordinateMetricSpeed G x (Log (x,y)) →
      ρ₀/B ≤ ‖Log (y',x')‖ →
      ∀ H : Submodule ℝ E, ∀ r : ℝ,
      dist (y',x') (y,x) ≤ r → ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ C*r →
      let v := ‖Log (y',x')‖⁻¹ • Log (y',x')
      ‖v - ((LinearMap.ker
      (Hᗮ.orthogonalProjection.comp (fderiv ℝ (fun q => Log (x,q)) y)).toLinearMap).orthogonalProjection v : E)‖ ≤ L*r := by
  obtain ⟨M,hM,hMb⟩ := plate_shared_exp_derivative_bound Exp Log S T K hS hExp hLog.continuousOn
    hK hKU (fun p hp => (hright p hp).1)
  obtain ⟨A,hA,hAb⟩ := plate_reverse_direction_joint_bound Log T K hT hLog hK hConv hKU
    (div_pos hρ₀ hB)
  refine ⟨A+M*C/(ρ₀/B),by positivity,fun x y x' y' hxy hyx hyx' hr hr' H r hd hb => ?_⟩
  have hlo := plate_reverse_coordinate_radius_lower G y _ hρ₀ hB hr (hunit (x,y) hxy hr) (hcmp (x,y) hxy)
  have hlo' : ρ₀/B ≤ ‖Log (y,x)‖ := by simpa only [hrev (x,y) hxy,norm_neg] using hlo
  have hshift := (hAb (y',x') hyx' (y,x) hyx hr' hlo').trans (mul_le_mul_of_nonneg_left hd hA.le)
  exact plate_shared_coordinate_unit_residual G Exp Log Ray S T hS hT hExp hLog hright hleft
    x y (hKU hxy) H (hrev (x,y) hxy) (hrad (x,y) hxy) _ hρ₀ hB hr
    (hunit (x,y) hxy hr) (hcmp (x,y) hxy) hb hshift (hMb (x,y) hxy)

end
end Falconer
