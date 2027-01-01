import Falconer.RemoteAngularBox
import Mathlib.Topology.MetricSpace.Thickening

/-! Scalar-coordinate integration by parts for the adjoint kernel of a
charged smooth patch. The selected coordinate and sign are fixed before
integration; the remaining coordinates are transverse parameters. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval
namespace Falconer

/-- Combine the bounded-frequency estimate with inverse-frequency
decay, also at zero frequency and coincident input points. -/
theorem patchKernel_decay_join {x U V z : ℝ} (hz : 0 ≤ z)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hx : x ≤ U)
    (J : ℕ) (hd : 0 < z → x ≤ V / z^J) :
    x ≤ 2^J * max U V / (1+z)^J := by
  have hp : 0 < (1+z)^J := pow_pos (by linarith) _
  apply (le_div_iff₀ hp).mpr
  by_cases hs : z ≤ 1
  · calc
      x * (1+z)^J ≤ U * (1+z)^J := mul_le_mul_of_nonneg_right hx hp.le
      _ ≤ U * 2^J := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) _) hU
      _ ≤ 2^J * max U V := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have hz' : 0 < z := by linarith
    have hzp : 0 < z^J := pow_pos hz' _
    have hx' := (le_div_iff₀ hzp).mp (hd hz')
    calc
      x * (1+z)^J ≤ (V/z^J) * (1+z)^J := mul_le_mul_of_nonneg_right (hd hz') hp.le
      _ ≤ (V/z^J) * (2*z)^J := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) _) (div_nonneg hV hzp.le)
      _ = 2^J * V := by rw [mul_pow]; field_simp; ring
      _ ≤ 2^J * max U V := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- A normalized signed slope is obtained directly from the unnormalized
phase derivative. Only the phase difference jets need the input gap
factor. Smoothness is supplied by a global extension of the one-coordinate
phase, so no differentiability at a box boundary is inferred from a
closed-set derivative. -/
theorem patchKernel_normalized_slope {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    {τ c sign : ℝ} (hτ : 0 < τ) (hs : sign = 1 ∨ sign = -1)
    (a b : ℝ) (Q : ℕ → ℝ) (J : ℕ)
    (hfloor : ∀ x ∈ [[a,b]], c * τ ≤ sign * deriv P x)
    (hjet : ∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J →
      ‖iteratedFDeriv ℝ i (deriv P) x‖ ≤ τ * Q i) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt P (τ * (sign * q x)) x) ∧
      (∀ x ∈ [[a,b]], c ≤ q x) ∧
      ∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J →
        ‖iteratedFDeriv ℝ i q x‖ ≤ Q i := by
  let q : ℝ → ℝ := fun x => (sign / τ) * deriv P x
  have hsign : sign * sign = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsignabs : |sign| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hd := (contDiff_infty_iff_deriv.mp hP).2
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul hd
  refine ⟨q,hq,?_,?_,?_⟩
  · intro x hx
    have he : τ * (sign * q x) = deriv P x := by
      dsimp [q]
      field_simp
      linear_combination (deriv P x) * hsign
    rw [he]
    exact ((contDiff_infty_iff_deriv.mp hP).1 x).hasDerivAt
  · intro x hx
    change c ≤ sign/τ * deriv P x
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hτ).mpr (hfloor x hx)
  · intro x hx i hip hiJ
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv i (fun t => sign/τ * deriv P t) x‖ ≤ _
    rw [iteratedDeriv_const_mul (hd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    rw [norm_mul, Real.norm_eq_abs (sign/τ), abs_div, hsignabs, abs_of_pos hτ, one_div,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc
      _ ≤ τ⁻¹ * (τ * Q i) := mul_le_mul_of_nonneg_left (hjet x hx i hip hiJ) (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]

/-- The full product box estimate from one selected scalar direction.
The transverse volume and the slice length are explicit. The slope
may be negative, provided the sign is fixed across the entire box.
For zero or small product of frequency and gap use only the zeroth
amplitude bound. -/
theorem patchKernel_product_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {c : ℝ} (hc : 0 < c) (A Q : ℕ → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {a b r τ sign : ℝ}, a ≤ b → 0 ≤ τ →
      (sign = 1 ∨ sign = -1) →
      ∀ (P : X → ℝ → ℝ) (f : X → ℝ → ℂ),
        IntegrableOn
          (fun p : X × ℝ => Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2)
          (s ×ˢ Ioc a b) (μ.prod volume) →
        (∀ᵐ z ∂(μ.restrict s),
          ContDiff ℝ ∞ (P z) ∧ ContDiff ℝ ∞ (f z) ∧
          f z =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧ f z =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
          (∀ x ∈ [[a,b]], c * τ ≤ sign * deriv (P z) x) ∧
          (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i (f z) x‖ ≤ A i) ∧
          (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J →
            ‖iteratedFDeriv ℝ i (deriv (P z)) x‖ ≤ τ * Q i)) →
        ‖∫ p in s ×ˢ Ioc a b,
            Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2 ∂(μ.prod volume)‖ ≤
          μ.real s * (|b-a| * C) / (1+|r| * τ)^J := by
  obtain ⟨B,hB,H⟩ := rejectedAngularBox_decay μ hs hc A Q hA hQ J
  refine ⟨2^J * max (A 0) B, by positivity,?_⟩
  intro a b r τ sign hab hτ hsign P f hint hall
  let K := ‖∫ p in s ×ˢ Ioc a b,
            Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2 ∂(μ.prod volume)‖
  let D := μ.real s * |b-a|
  have hD : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have htriv : K ≤ D * A 0 := by
    dsimp [K,D]
    rw [mul_assoc]
    apply norm_setIntegral_prod_le_of_uniform_section_bound hs hint
    filter_upwards [hall] with z hz
    rw [← intervalIntegral.integral_of_le hab]
    rw [mul_comm |b-a|]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul, mul_right_comm (r : ℂ) Complex.I (P z x : ℂ), ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa only [iteratedDeriv_zero] using hz.2.2.2.2.2.1 x (uIoc_subset_uIcc hx) 0 (Nat.zero_le _)
  have hdec : 0 < |r| * τ → K ≤ (D * B) / (|r| * τ)^J := by
    intro hz
    have hr : r ≠ 0 := by intro he; simp [he] at hz
    have ht : 0 < τ := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg r) hn)) hz
    let q (z : X) (x : ℝ) := sign/τ * deriv (P z) x
    let G (z : X) (x : ℝ) := sign * P z x
    have hsign0 : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
    have habs : |sign*r| = |r| := by rcases hsign with rfl | rfl <;> simp
    have heq : (fun p : X × ℝ =>
        Complex.exp ((((sign*r : ℝ) : ℂ)*Complex.I) * (G p.1 p.2 : ℂ)) * f p.1 p.2) =
        (fun p : X × ℝ => Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2) := by
      funext p
      rw [show G p.1 p.2 = sign * P p.1 p.2 by rfl, remote_signed_phase_mul _ _ _ hsign]
    have hh := H (W := 1) hab (mul_ne_zero hsign0 hr) ht zero_le_one G q f (by rw [heq]; exact hint) ?_
    · dsimp [K,D]
      rw [heq,habs] at hh
      simpa only [one_div,inv_pow,div_eq_mul_inv,one_pow,one_mul,mul_one,mul_assoc] using hh
    · filter_upwards [hall] with z hz
      rcases hz with ⟨hP,hf,ha,hb,hfloor,hfa,hjet⟩
      have hd := (contDiff_infty_iff_deriv.mp hP).2
      have hq : ContDiff ℝ ∞ (q z) := contDiff_const.mul hd
      refine ⟨continuousOn_const.mul hP.continuous.continuousOn,hq,hf,?_,?_,ha,hb,?_,?_⟩
      · intro x hx
        have h := (((contDiff_infty_iff_deriv.mp hP).1 x).hasDerivAt).const_mul sign
        convert h using 1
        dsimp [q]
        field_simp
      · intro x hx
        change c ≤ sign/τ * deriv (P z) x
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ ht).mpr (hfloor x hx)
      · simpa only [one_pow,mul_one] using hfa
      · intro x hx i hi hiJ
        rw [one_pow,mul_one,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        change ‖iteratedDeriv i (fun t => sign/τ * deriv (P z) t) x‖ ≤ _
        rw [iteratedDeriv_const_mul (hd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        have hag : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
        rw [norm_mul,Real.norm_eq_abs (sign/τ),abs_div,hag,abs_of_pos ht,one_div,
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        calc
          _ ≤ τ⁻¹ * (τ * Q i) := mul_le_mul_of_nonneg_left (hjet x hx i hi hiJ) (by positivity)
          _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  have hj := patchKernel_decay_join (mul_nonneg (abs_nonneg r) hτ)
    (mul_nonneg hD (hA 0)) (mul_nonneg hD hB) htriv J hdec
  rw [← mul_max_of_nonneg _ _ hD] at hj
  dsimp [K,D] at hj
  convert hj using 1 <;> ring

/-- A scalar phase smooth on an open neighborhood of a compact interval
can be replaced by a globally smooth one without changing any of its
germs on the interval. This justifies the global smoothness input to
the IBP lemma on a local phase chart. -/
theorem patchKernel_interval_smooth_extension {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) {U : Set ℝ} (hU : IsOpen U)
    (hsub : Icc a b ⊆ U) (P : ℝ → F) (hP : ContDiffOn ℝ ∞ P U) :
    ∃ G : ℝ → F, ContDiff ℝ ∞ G ∧ ∀ x ∈ Icc a b, G =ᶠ[𝓝 x] P := by
  obtain ⟨δ,hδ,hthick⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open hU hsub
  let p := (a+b)/2
  let R := (b-a)/2
  let χ : ContDiffBump p := ⟨R+δ/4,R+δ/2,by dsimp [R]; linarith,by linarith⟩
  have hball : Metric.closedBall p (R+δ/2) ⊆ U := by
    intro x hx
    apply hthick
    rw [Metric.mem_thickening_iff]
    have hb := Metric.mem_closedBall.mp hx
    rw [Real.dist_eq, abs_le] at hb
    by_cases hxa : x < a
    · refine ⟨a,⟨le_rfl,hab⟩,?_⟩
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hxa)]
      dsimp [R,p] at hb
      linarith [hb.1]
    by_cases hxb : b < x
    · refine ⟨b,⟨hab,le_rfl⟩,?_⟩
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hxb)]
      dsimp [R,p] at hb
      linarith [hb.2]
    exact ⟨x,⟨le_of_not_gt hxa,le_of_not_gt hxb⟩,by simpa⟩
  let G (x : ℝ) := χ x • P x
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases hx : x ∈ U
    · exact χ.contDiffAt.smul (hP.contDiffAt (hU.mem_nhds hx))
    · have hx' : R+δ/2 < dist x p := lt_of_not_ge (fun h => hx (hball (Metric.mem_closedBall.mpr h)))
      have he : ∀ᶠ z in 𝓝 x, R+δ/2 < dist z p :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx'
      exact (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
        (he.mono fun z hz => by simp [G,χ.zero_of_le_dist hz.le])
  · intro x hx
    have hχx : x ∈ Metric.ball p χ.rIn := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      change -(R+δ/4) < x-p ∧ x-p < R+δ/4
      dsimp [p,R]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact (χ.eventuallyEq_one_of_mem_ball hχx).mono fun z hz => by
      change χ z = 1 at hz
      simp [G,hz]

end Falconer
