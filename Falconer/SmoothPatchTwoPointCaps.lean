import Falconer.CoordinateMetricCalibration
import Falconer.RegularizedRadius
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Two-point antipodal-cap geometry for smooth patches. Only the
unnormalized logarithm is compared across its possible zero (the pin).
The same-ray and uniform Lipschitz premises are made explicit. -/
namespace Falconer

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

noncomputable def patchNormalize (p : H) : H := ‖p‖⁻¹ • p

/-- A vector close to a nonnegative multiple of a unit vector has its
direction close to that unit vector, even when the multiple is zero. -/
theorem patchNormalize_nonneg_ray (p w : H) (hp : p ≠ 0)
    (hw : ‖w‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖patchNormalize p - w‖ ≤ 2 * ‖p - t • w‖ / ‖p‖ := by
  have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have htw : ‖t • w‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hw, mul_one]
  have hdiff : |t - ‖p‖| ≤ ‖p - t • w‖ := by
    have h := abs_norm_sub_norm_le p (t • w)
    rw [htw, abs_sub_comm] at h
    exact h
  have haux : ‖p - ‖p‖ • w‖ ≤ 2 * ‖p - t • w‖ := by
    calc
      ‖p - ‖p‖ • w‖ = ‖(p - t • w) + (t - ‖p‖) • w‖ := by
        congr 1
        rw [sub_smul]
        abel
      _ ≤ ‖p - t • w‖ + ‖(t - ‖p‖) • w‖ := norm_add_le _ _
      _ = ‖p - t • w‖ + |t - ‖p‖| := by rw [norm_smul, Real.norm_eq_abs, hw, mul_one]
      _ ≤ _ := by linarith
  have heq : patchNormalize p - w = ‖p‖⁻¹ • (p - ‖p‖ • w) := by
    rw [patchNormalize, smul_sub, smul_smul, inv_mul_cancel₀ hnp.ne', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnp.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left haux (inv_nonneg.mpr hnp.le)

/-- Signed rays give two antipodal caps; the zero intermediate point is
covered by the nonnegative-ray case, without ever normalizing it. -/
theorem patchNormalize_signed_ray (p w : H) (hp : p ≠ 0)
    (hw : ‖w‖ = 1) (t : ℝ) :
    ‖patchNormalize p - w‖ ≤ 2 * ‖p - t • w‖ / ‖p‖ ∨
    ‖patchNormalize p - (-w)‖ ≤ 2 * ‖p - t • w‖ / ‖p‖ := by
  by_cases ht : 0 ≤ t
  · exact Or.inl (patchNormalize_nonneg_ray p w hp hw t ht)
  · right
    have h := patchNormalize_nonneg_ray p (-w) hp (by simpa using hw) (-t) (by linarith)
    simpa [neg_smul, smul_neg] using h

variable {X : Type*} [PseudoMetricSpace X]

/-- Quantitative geometric core of Eq. (1). The domain assumptions enter
through concrete endpoint and unnormalized-log inequalities, valid
uniformly even if the intermediate point coincides with the pin.
The two signs account for both possible orderings of the radial endpoints. -/
theorem smoothPatch_twoPoint_antipodal (x x' z : X)
    (p q w : H) (t r A B c : ℝ)
    (hx : 0 < dist x x') (hc : 0 < c)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ‖w‖ = 1) (hray : q = t • w)
    (hExp : dist z x' ≤ A * r)
    (hLog : ‖p - q‖ ≤ B * dist x' z)
    (hlower : c * dist x x' ≤ ‖p‖) :
    ‖patchNormalize p - w‖ ≤ (2 * B * A / c) * r / dist x x' ∨
    ‖patchNormalize p - (-w)‖ ≤ (2 * B * A / c) * r / dist x x' := by
  have hnp : 0 < ‖p‖ := (mul_pos hc hx).trans_le hlower
  have hpc : p ≠ 0 := norm_pos_iff.mp hnp
  have hpn : ‖p - t • w‖ ≤ B * (A * r) := by
    rw [← hray]
    apply hLog.trans
    apply mul_le_mul_of_nonneg_left _ hB
    rwa [dist_comm]
  have hbnd : 2 * ‖p - t • w‖ / ‖p‖ ≤ (2 * B * A / c) * r / dist x x' := by
    calc
      _ ≤ (2 * (B * (A * r))) / ‖p‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpn (by norm_num)) hnp.le
      _ ≤ (2 * (B * (A * r))) / (c * dist x x') :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hc hx) hlower
      _ = _ := by field_simp; ring
  rcases patchNormalize_signed_ray p w hpc hw t with h | h
  · exact Or.inl (h.trans hbnd)
  · exact Or.inr (h.trans hbnd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intermediate endpoint is built from the actual exponential at y
by moving to the radius of x'. The exponential at x only needs its
Lipschitz comparison to zero to bound the denominator below. This
formulation allows different tangent normed spaces at the two pins. -/
theorem smoothPatch_twoPoint_expLog (x x' : X) (expY : E → X) (expX : H → X)
    (logX : X → H) (u u' : E) (w : H)
    (b t r L M C R : ℝ) (hx : 0 < dist x x') (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hbR : b ≤ R) (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 < C)
    (hw : ‖w‖ = 1) (hdir : ‖u-u'‖ ≤ r)
    (hx' : expY (b • u') = x')
    (hx0 : expX 0 = x) (hinv : expX (logX x') = x')
    (hExpY : dist (expY (b • u)) (expY (b • u')) ≤ L * ‖b • u-b • u'‖)
    (hExpX : dist (expX (logX x')) (expX 0) ≤ C * ‖logX x'‖)
    (hLog : ‖logX x' - logX (expY (b • u))‖ ≤ M * dist x' (expY (b • u)))
    (hray : logX (expY (b • u)) = t • w) :
    ‖patchNormalize (logX x') - w‖ ≤ (2 * M * (L*R) / C⁻¹) * r / dist x x' ∨
    ‖patchNormalize (logX x') - (-w)‖ ≤ (2 * M * (L*R) / C⁻¹) * r / dist x x' := by
  have hR : 0 ≤ R := hb.trans hbR
  have hExp : dist (expY (b • u)) x' ≤ (L*R)*r := by
    rw [← hx']
    apply hExpY.trans
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    calc
      L*(b*‖u-u'‖) ≤ L*(b*r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir hb) hL
      _ ≤ L*(R*r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbR hr) hL
      _ = _ := by ring
  have hlower : C⁻¹ * dist x x' ≤ ‖logX x'‖ := by
    rw [hinv, hx0, dist_comm] at hExpX
    calc
      _ ≤ C⁻¹ * (C * ‖logX x'‖) := mul_le_mul_of_nonneg_left hExpX (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  exact smoothPatch_twoPoint_antipodal x x' (expY (b • u)) (logX x')
    (logX (expY (b • u))) w t r (L*R) M C⁻¹ hx (inv_pos.mpr hC)
    hr (mul_nonneg hL hR) hM hw hray hExp hLog hlower

/-- Changing tangent coordinates by a linear frame identifying the metric
speed with its Euclidean norm commutes with normalization. -/
theorem patchNormalize_frame (F : H →L[ℝ] E) (n : H → ℝ)
    (hn : ∀ v, ‖F v‖ = n v) (p : H) :
    patchNormalize (F p) = F ((n p)⁻¹ • p) := by
  rw [patchNormalize, hn, map_smul]

/-- Transfer the unnormalized logarithm estimate through a metric frame.
The two-sided speed bounds suffice for uniform constants in the
coordinate norm; only the pointwise frame identity is used, so no
continuously chosen frames are required. -/
theorem smoothPatch_twoPoint_metricFrame (x x' z : X)
    (F : H →L[ℝ] E) (n : H → ℝ)
    (p q w : H) (t r A B c m M : ℝ)
    (hx : 0 < dist x x') (hc : 0 < c) (hm : 0 < m)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hframe : ∀ v, ‖F v‖ = n v)
    (hlo : ∀ v, m * ‖v‖ ≤ n v) (hhi : ∀ v, n v ≤ M * ‖v‖)
    (hw : n w = 1) (hray : q = t • w)
    (hExp : dist z x' ≤ A * r)
    (hLog : ‖p - q‖ ≤ B * dist x' z)
    (hlower : c * dist x x' ≤ ‖p‖) :
    ‖(n p)⁻¹ • p - w‖ ≤ (2 * (M*B) * A / (m*c) / m) * r / dist x x' ∨
    ‖(n p)⁻¹ • p - (-w)‖ ≤ (2 * (M*B) * A / (m*c) / m) * r / dist x x' := by
  have hLog' : ‖F p - F q‖ ≤ M*B*dist x' z := by
    rw [← map_sub, hframe]
    exact (hhi _).trans (by calc
      _ ≤ M * (B * dist x' z) := mul_le_mul_of_nonneg_left hLog hM
      _ = _ := by ring)
  have hlow' : (m*c) * dist x x' ≤ ‖F p‖ := by
    rw [hframe, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlower hm.le).trans (hlo p)
  have hray' : F q = t • F w := by rw [hray, map_smul]
  have hunit : ‖F w‖ = 1 := (hframe w).trans hw
  have h := smoothPatch_twoPoint_antipodal x x' z (F p) (F q) (F w)
    t r A (M*B) (m*c) hx (mul_pos hm hc) hr hA (mul_nonneg hM hB)
    hunit hray' hExp hLog' hlow'
  rw [patchNormalize_frame F n hframe] at h
  rcases h with h | h
  · left
    rw [← map_sub, hframe] at h
    have h' := (hlo ((n p)⁻¹ • p - w)).trans h
    calc
      _ ≤ ((2*(M*B)*A/(m*c))*r/dist x x') / m := (le_div_iff₀ hm).mpr (by simpa [mul_comm] using h')
      _ = _ := by ring
  · right
    rw [← map_neg, ← map_sub, hframe] at h
    have h' := (hlo ((n p)⁻¹ • p - (-w))).trans h
    calc
      _ ≤ ((2*(M*B)*A/(m*c))*r/dist x x') / m := (le_div_iff₀ hm).mpr (by simpa [mul_comm] using h')
      _ = _ := by ring

open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Actual metric speed is Lipschitz in the vector, without selecting
any orthonormal frame. The speed triangle follows from the audited
metric Cauchy–Schwarz lemma. -/
theorem patchMetricSpeed_add (G : V → V →L[ℝ] V) (x : V)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (v w : V) : coordinateMetricSpeed G x (v+w) ≤
        coordinateMetricSpeed G x v + coordinateMetricSpeed G x w := by
  unfold coordinateMetricSpeed
  have hv := metric_inner_nonneg (G x) hp v
  have hw := metric_inner_nonneg (G x) hp w
  have hsum := metric_inner_nonneg (G x) hp (v+w)
  have hcross := (le_abs_self _).trans (metric_inner_abs_le (G x) hp hsym v w)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt hsum, add_sq, Real.sq_sqrt hv, Real.sq_sqrt hw]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym w v]
  linarith

theorem patchMetricSpeed_smul (G : V → V →L[ℝ] V) (x : V)
    (_hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) (t : ℝ) (v : V) :
    coordinateMetricSpeed G x (t • v) = |t| * coordinateMetricSpeed G x v := by
  unfold coordinateMetricSpeed
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem patchMetricSpeed_diff (G : V → V →L[ℝ] V) (x : V)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (v w : V) : |coordinateMetricSpeed G x v - coordinateMetricSpeed G x w| ≤
        coordinateMetricSpeed G x (v-w) := by
  have h₁ := patchMetricSpeed_add G x hp hsym (v-w) w
  rw [sub_add_cancel] at h₁
  have h₂ := patchMetricSpeed_add G x hp hsym (w-v) v
  rw [sub_add_cancel, ← neg_sub, ← neg_one_smul ℝ (v-w), patchMetricSpeed_smul G x hp] at h₂
  norm_num at h₂
  rw [abs_le]
  constructor <;> linarith

/-- Direct metric normalization in the coordinate norm, including a zero
intermediate ray log. Only actual speed comparison and positivity are
needed. -/
theorem patchMetricNormalize_nonneg_ray (G : V → V →L[ℝ] V) (x : V)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    (hhi : ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (p w : V) (hp' : p ≠ 0) (hw : coordinateMetricSpeed G x w = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖(coordinateMetricSpeed G x p)⁻¹ • p-w‖ ≤
        (1+M/m)*‖p-t • w‖ / coordinateMetricSpeed G x p := by
  let n := coordinateMetricSpeed G x
  have hnp : 0 < n p := (mul_pos hm (norm_pos_iff.mpr hp')).trans_le (hlo p)
  have hnw : ‖w‖ ≤ 1/m := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm]
    exact (hlo w).trans_eq hw
  have hdiff := patchMetricSpeed_diff G x hp hsym p (t • w)
  rw [patchMetricSpeed_smul G x hp, hw, mul_one, abs_of_nonneg ht, abs_sub_comm] at hdiff
  have hdiff' : |t-n p| ≤ M*‖p-t • w‖ := hdiff.trans (hhi _)
  have heq : (n p)⁻¹ • p-w = (n p)⁻¹ • (p - n p • w) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hnp.ne', one_smul]
  have haux : ‖p - n p • w‖ ≤ (1+M/m)*‖p-t • w‖ := by
    calc
      _ = ‖(p-t • w) + (t-n p) • w‖ := by congr 1; rw [sub_smul]; abel
      _ ≤ ‖p-t • w‖ + ‖(t-n p) • w‖ := norm_add_le _ _
      _ = ‖p-t • w‖ + |t-n p| *‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖p-t • w‖ + (M*‖p-t • w‖)*(1/m) :=
        add_le_add_left (mul_le_mul hdiff' hnw (norm_nonneg _) (by positivity)) _
      _ = _ := by ring
  change ‖(n p)⁻¹ • p-w‖ ≤ (1+M/m)*‖p-t • w‖ / n p
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnp.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left haux (inv_nonneg.mpr hnp.le)

/-- Both radial orderings, including coincident intermediate endpoint,
are handled directly in the original coordinate norm. -/
theorem patchMetricNormalize_signed_ray (G : V → V →L[ℝ] V) (x : V)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    (hhi : ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (p w : V) (hp' : p ≠ 0) (hw : coordinateMetricSpeed G x w = 1)
    (t : ℝ) :
    ‖(coordinateMetricSpeed G x p)⁻¹ • p-w‖ ≤
        (1+M/m)*‖p-t • w‖ / coordinateMetricSpeed G x p ∨
    ‖(coordinateMetricSpeed G x p)⁻¹ • p-(-w)‖ ≤
        (1+M/m)*‖p-t • w‖ / coordinateMetricSpeed G x p := by
  by_cases ht : 0 ≤ t
  · exact Or.inl (patchMetricNormalize_nonneg_ray G x hp hsym m M hm hM hlo hhi p w hp' hw t ht)
  · right
    have hw' : coordinateMetricSpeed G x (-w) = 1 := by
      rw [← neg_one_smul ℝ w, patchMetricSpeed_smul G x hp, hw]
      norm_num
    have h := patchMetricNormalize_nonneg_ray G x hp hsym m M hm hM hlo hhi p (-w) hp' hw' (-t) (by linarith)
    simpa [neg_smul, smul_neg] using h

/-- Pointwise actual coordinate metric version of the two-point core.
No chosen frame, and no differentiability of the normalized log at
the pin, are used. -/
theorem smoothPatch_twoPoint_metric (G : V → V →L[ℝ] V) (x x' z : V)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    (hhi : ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (p q w : V) (t r A B c : ℝ)
    (hx : 0 < dist x x') (hc : 0 < c)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : coordinateMetricSpeed G x w = 1) (hray : q = t • w)
    (hExp : dist z x' ≤ A*r) (hLog : ‖p-q‖ ≤ B*dist x' z)
    (hlower : c*dist x x' ≤ ‖p‖) :
    ‖(coordinateMetricSpeed G x p)⁻¹ • p-w‖ ≤
        ((1+M/m)*B*A/(m*c))*r/dist x x' ∨
    ‖(coordinateMetricSpeed G x p)⁻¹ • p-(-w)‖ ≤
        ((1+M/m)*B*A/(m*c))*r/dist x x' := by
  have hnp : 0 < ‖p‖ := (mul_pos hc hx).trans_le hlower
  have hp' := norm_pos_iff.mp hnp
  have hnlo : (m*c)*dist x x' ≤ coordinateMetricSpeed G x p := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlower hm.le).trans (hlo p)
  have hpn : ‖p-t • w‖ ≤ B*(A*r) := by
    rw [← hray]
    apply hLog.trans
    apply mul_le_mul_of_nonneg_left _ hB
    rwa [dist_comm]
  have hcoeff : 0 ≤ 1+M/m := by positivity
  have hbound : (1+M/m)*‖p-t • w‖/coordinateMetricSpeed G x p ≤
      ((1+M/m)*B*A/(m*c))*r/dist x x' := by
    calc
      _ ≤ ((1+M/m)*(B*(A*r)))/coordinateMetricSpeed G x p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpn hcoeff) (by unfold coordinateMetricSpeed; positivity)
      _ ≤ ((1+M/m)*(B*(A*r)))/((m*c)*dist x x') :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hm hc) hx) hnlo
      _ = _ := by field_simp; ring
  rcases patchMetricNormalize_signed_ray G x hp hsym m M hm hM hlo hhi p w hp' hw t with h | h
  · exact Or.inl (h.trans hbound)
  · exact Or.inr (h.trans hbound)

/-- Same-collar metric exp/log cap estimate with actual endpoint
comparisons. The remaining signed ray identity is explicit. -/
theorem smoothPatch_twoPoint_metric_expLog (G : V → V →L[ℝ] V)
    (x x' y : V) (Exp Log : V × V → V)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    (hhi : ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (r L B C R t : ℝ) (hx : 0 < dist x x') (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 < C)
    (_ha : 0 < coordinateMetricSpeed G y (Log (y,x)))
    (hb : 0 < coordinateMetricSpeed G y (Log (y,x')))
    (hbR : coordinateMetricSpeed G y (Log (y,x')) ≤ R)
    (hd : 0 < coordinateMetricSpeed G x (Log (x,y)))
    (hy' : Exp (y,Log (y,x')) = x')
    (hx0 : Exp (x,0) = x) (hix' : Exp (x,Log (x,x')) = x')
    (hExpX : dist (Exp (x,Log (x,x'))) (Exp (x,0)) ≤ C*‖Log (x,x')‖)
    :
    let a := coordinateMetricSpeed G y (Log (y,x))
    let b := coordinateMetricSpeed G y (Log (y,x'))
    let u := a⁻¹ • Log (y,x)
    let u' := b⁻¹ • Log (y,x')
    let w := (coordinateMetricSpeed G x (Log (x,y)))⁻¹ • Log (x,y)
    let z := Exp (y,b • u)
    ‖u-u'‖ ≤ r →
    dist z (Exp (y,b • u')) ≤ L*‖b • u-b • u'‖ →
    ‖Log (x,x')-Log (x,z)‖ ≤ B*dist x' z →
    Log (x,z) = t • w →
    ‖(coordinateMetricSpeed G x (Log (x,x')))⁻¹ • Log (x,x')-w‖ ≤
        ((1+M/m)*B*(L*R)/(m*C⁻¹))*r/dist x x' ∨
    ‖(coordinateMetricSpeed G x (Log (x,x')))⁻¹ • Log (x,x')-(-w)‖ ≤
        ((1+M/m)*B*(L*R)/(m*C⁻¹))*r/dist x x' := by
  dsimp only
  let a := coordinateMetricSpeed G y (Log (y,x))
  let b := coordinateMetricSpeed G y (Log (y,x'))
  let u := a⁻¹ • Log (y,x)
  let u' := b⁻¹ • Log (y,x')
  let w := (coordinateMetricSpeed G x (Log (x,y)))⁻¹ • Log (x,y)
  let z := Exp (y,b • u)
  intro hdir hEY hLog hray
  change ‖u-u'‖ ≤ r at hdir
  change dist z (Exp (y,b • u')) ≤ L*‖b • u-b • u'‖ at hEY
  change ‖Log (x,x')-Log (x,z)‖ ≤ B*dist x' z at hLog
  change Log (x,z) = t • w at hray
  have hbu' : b • u' = Log (y,x') := by
    dsimp only [u']
    rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
  have hR : 0 ≤ R := hb.le.trans hbR
  have hExp : dist z x' ≤ (L*R)*r := by
    rw [← hy', ← hbu']
    apply hEY.trans
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb.le]
    calc
      _ ≤ L*(b*r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir hb.le) hL
      _ ≤ L*(R*r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbR hr) hL
      _ = _ := by ring
  have hlow : C⁻¹ * dist x x' ≤ ‖Log (x,x')‖ := by
    rw [hix',hx0,dist_comm x' x] at hExpX
    calc
      _ ≤ C⁻¹ * (C*‖Log (x,x')‖) := mul_le_mul_of_nonneg_left hExpX (by positivity)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
  have hw : coordinateMetricSpeed G x w = 1 := by
    dsimp only [w]
    rw [patchMetricSpeed_smul G x hp, abs_of_nonneg (inv_nonneg.mpr hd.le),inv_mul_cancel₀ hd.ne']
  exact smoothPatch_twoPoint_metric G x x' z hp hsym m M hm hM hlo hhi
    (Log (x,x')) (Log (x,z)) w t r (L*R) B C⁻¹ hx (inv_pos.mpr hC) hr
    (mul_nonneg hL hR) hB hw hray hExp hLog hlow

end Falconer
