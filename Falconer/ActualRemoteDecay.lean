import Falconer.RemoteAngularBox
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Uniform remote decay across the collision scale. The finite box is fixed,
and no inverse of the signed distance parameter is used in the low-frequency
branch. -/

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff Interval BigOperators

namespace Falconer

/-- Direct box bound, including zero oscillation, without a derivative
hypothesis. The longitudinal length and transverse volume are paid once. -/
theorem remoteAngularBox_trivial {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {a b r M : ℝ} (hab : a ≤ b)
    (P : X → ℝ → ℝ) (f : X → ℝ → ℂ)
    (hi : IntegrableOn
      (fun p : X × ℝ => Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2)
      (s ×ˢ Ioc a b) (μ.prod volume))
    (hall : ∀ᵐ z ∂(μ.restrict s), ∀ x ∈ [[a,b]], ‖f z x‖ ≤ M) :
    ‖∫ p in s ×ˢ Ioc a b,
        Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2 ∂(μ.prod volume)‖ ≤
      μ.real s * (|b-a| * M) := by
  apply norm_setIntegral_prod_le_of_uniform_section_bound hs hi
  filter_upwards [hall] with z hz
  rw [← intervalIntegral.integral_of_le hab]
  rw [mul_comm |b-a| M]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [norm_mul, mul_assoc, mul_comm Complex.I, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hz x (by
    rw [uIcc_of_le hab]
    rw [uIoc_of_le hab] at hx
    exact ⟨hx.1.le,hx.2⟩)

/-- The actual signed physical frequency is the product of the radial
frequency and signed chord length. The estimate is uniform for both signs
and includes a collision (zero chord length). -/
theorem remoteAngularBox_uniform_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {c : ℝ} (hc : 0 < c) (A Q : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b r d W sign : ℝ}, a ≤ b → 1 ≤ W →
      (sign = 1 ∨ sign = -1) →
      ∀ (P q : X → ℝ → ℝ) (f : X → ℝ → ℂ),
        IntegrableOn
          (fun p : X × ℝ => Complex.exp ((((r*d : ℝ) : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2)
          (s ×ˢ Ioc a b) (μ.prod volume) →
        (∀ᵐ z ∂(μ.restrict s),
          ContinuousOn (P z) [[a,b]] ∧ ContDiff ℝ ∞ (q z) ∧ ContDiff ℝ ∞ (f z) ∧
          (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (P z) (sign * q z x) x) ∧
          (∀ x ∈ [[a,b]], c ≤ q z x) ∧ f z =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧
          f z =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
          (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i (f z) x‖ ≤ A i * W^i) ∧
          (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J → ‖iteratedFDeriv ℝ i (q z) x‖ ≤ Q i)) →
        ‖∫ p in s ×ˢ Ioc a b,
            Complex.exp ((((r*d : ℝ) : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2 ∂(μ.prod volume)‖ ≤
          μ.real s * (|b-a| * C * (W / (W + |r| * |d|))^J) := by
  obtain ⟨C,hC,hbox⟩ := remoteAngularBox_decay μ hs hc A Q hA hQ J
  let B : ℝ := max (A 0) C
  have hB : 0 ≤ B := (hA 0).trans (le_max_left _ _)
  refine ⟨B * 2^J, by positivity, ?_⟩
  intro a b r d W sign hab hW hsign P q f hi hall
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hfreq : 0 ≤ |r*d| := abs_nonneg _
  have hden : 0 < W+|r*d| := by positivity
  rw [← abs_mul]
  by_cases hf : |r*d| ≤ W
  · have low := remoteAngularBox_trivial μ hs hab P f hi (M := A 0) (by
      filter_upwards [hall] with z hz x hx
      simpa using hz.2.2.2.2.2.2.2.1 x hx 0 (Nat.zero_le J))
    apply low.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_assoc |b-a| (B * 2^J)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hq : (1:ℝ) ≤ 2 * (W / (W+|r*d|)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]
      linarith
    have hp' : (1:ℝ) ≤ (2 * (W / (W+|r*d|)))^J := by
      simpa only [one_pow] using pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num) hq J
    calc A 0 ≤ B := le_max_left _ _
      _ ≤ B * (2 * (W / (W+|r*d|)))^J := by exact le_mul_of_one_le_right hB hp'
      _ = B * 2^J * (W / (W+|r*d|))^J := by rw [mul_pow,mul_assoc]
  · have hfp : 0 < |r*d| := hWp.trans (lt_of_not_ge hf)
    have hr0 : r*d ≠ 0 := abs_pos.mp hfp
    have high := hbox hab hr0 hW hsign P q f hi hall
    apply high.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hratio : W / |r*d| ≤ 2 * (W / (W+|r*d|)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hfp hden]
      nlinarith [mul_nonneg hWp.le (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hf)))]
    have hp := pow_le_pow_left₀ (div_nonneg hWp.le hfp.le) hratio J
    calc C * (W / |r*d|)^J ≤ B * (2 * (W / (W+|r*d|)))^J :=
          mul_le_mul (le_max_right _ _) hp (by positivity) hB
      _ = B * 2^J * (W / (W+|r*d|))^J := by rw [mul_pow,mul_assoc]

/-- Strictly interior support in the longitudinal coordinate supplies both
endpoint neighborhoods, even if the amplitude touches an inner covering face. -/
theorem remote_slice_endpoint_strips {f : ℝ → ℂ} {a b ε : ℝ}
    (hε : 0 < ε) (hs : Function.support f ⊆ Icc (a+ε) (b-ε)) :
    f =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧ f =ᶠ[𝓝 b] (0 : ℝ → ℂ) := by
  constructor
  · filter_upwards [Iio_mem_nhds (lt_add_of_pos_right a hε)] with x hx
    change f x = 0
    by_contra hn
    exact (not_le_of_gt hx) (hs hn).1
  · filter_upwards [Ioi_mem_nhds (sub_lt_self b hε)] with x hx
    change f x = 0
    by_contra hn
    exact (not_le_of_gt hx) (hs hn).2

/-- Summation of fixed boxes preserves the same frequency budget. The
constant is the sum of their individual volume-weighted constants, including
the empty cover. -/
theorem remote_box_sum_decay {ι : Type*} (s : Finset ι)
    (I : ι → ℂ) (C : ι → ℝ) (D : ℝ)
    (h : ∀ i ∈ s, ‖I i‖ ≤ C i * D) :
    ‖∑ i ∈ s, I i‖ ≤ (∑ i ∈ s, C i) * D := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

/-- A normalized slice derivative that is smooth on a collar of the full
large box can be extended to a globally smooth function without modifying
any of its jets on the box. The cutoff is independent of the transverse
parameter. -/
theorem remote_slice_extend_collar {m R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q (ball m R)) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧
      ∀ x ∈ closedBall m r, Q =ᶠ[𝓝 x] q := by
  let χ : ContDiffBump m := ⟨(2*r+R)/3,(r+2*R)/3,by linarith,by linarith⟩
  let Q (x : ℝ) := χ x * q x
  refine ⟨Q,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases hx : x ∈ ball m R
    · exact χ.contDiffAt.mul ((hq x hx).contDiffAt (isOpen_ball.mem_nhds hx))
    · have hdist : χ.rOut < dist x m := by
        have h1 : R ≤ dist x m := le_of_not_gt (fun h => hx h)
        change (r+2*R)/3 < dist x m
        linarith
      have he : ∀ᶠ y in 𝓝 x, χ.rOut < dist y m :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hdist
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (he.mono fun y hy => by simp [Q,χ.zero_of_le_dist hy.le])
  · intro x hx
    have hinner : x ∈ ball m χ.rIn := by
      have := mem_closedBall.mp hx
      change dist x m < (2*r+R)/3
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hinner] with y hy
    change χ y = 1 at hy
    simp [Q,hy]

/-- A line through the small angular cutoff has endpoint strips on the
larger fixed interval of radius r/2. The transverse and first-axis lengths
need not be multiplied or convolved. -/
theorem remote_slice_small_ball_strips {V : Type*} [NormedAddCommGroup V]
    {f : ℝ → ℂ} (line : ℝ → V) {r : ℝ} (hr : 0 < r)
    (hline : ∀ t, |t| ≤ ‖line t‖)
    (hs : ∀ t, f t ≠ 0 → ‖line t‖ ≤ r/3) :
    f =ᶠ[𝓝 (-r/2)] (0 : ℝ → ℂ) ∧ f =ᶠ[𝓝 (r/2)] (0 : ℝ → ℂ) := by
  apply remote_slice_endpoint_strips (ε := r/6) (by positivity)
  intro t ht
  have hab := abs_le.mp ((hline t).trans (hs t ht))
  exact ⟨by linarith [hab.1],by linarith [hab.2]⟩

end Falconer
