import Falconer.RejectedAngularSlice

/-! On a fixed remote angular box the coordinate derivative may have
either fixed sign. Its smooth jet bounds are at scale one; the amplitude
alone contributes the large derivative scale. -/

open Filter Set MeasureTheory
open scoped Topology ContDiff Interval

namespace Falconer

theorem remote_signed_phase_mul (r t sign : ℝ) (hs : sign = 1 ∨ sign = -1) :
    (((sign * r : ℝ) : ℂ) * Complex.I) * ((sign * t : ℝ) : ℂ) =
      ((r : ℂ) * Complex.I) * (t : ℂ) := by
  rcases hs with rfl | rfl <;> simp [Complex.ofReal_mul]

theorem remoteAngularBox_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {c : ℝ} (hc : 0 < c) (A Q : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b r W sign : ℝ}, a ≤ b → r ≠ 0 → 1 ≤ W →
      (sign = 1 ∨ sign = -1) →
      ∀ (P q : X → ℝ → ℝ) (f : X → ℝ → ℂ),
        IntegrableOn
          (fun p : X × ℝ => Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2)
          (s ×ˢ Ioc a b) (μ.prod volume) →
        (∀ᵐ z ∂(μ.restrict s),
          ContinuousOn (P z) [[a,b]] ∧ ContDiff ℝ ∞ (q z) ∧ ContDiff ℝ ∞ (f z) ∧
          (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (P z) (sign * q z x) x) ∧
          (∀ x ∈ [[a,b]], c ≤ q z x) ∧ f z =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧
          f z =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
          (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i (f z) x‖ ≤ A i * W^i) ∧
          (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J → ‖iteratedFDeriv ℝ i (q z) x‖ ≤ Q i)) →
        ‖∫ p in s ×ˢ Ioc a b,
            Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2 ∂(μ.prod volume)‖ ≤
          μ.real s * (|b-a| * C * (W / |r|)^J) := by
  obtain ⟨C, hC, hbox⟩ := rejectedAngularBox_decay μ hs hc A Q hA hQ J
  refine ⟨C, hC, ?_⟩
  intro a b r W sign hab hr hW hsign P q f hi hall
  have hsign0 : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  have habs : |sign * r| = |r| := by rcases hsign with rfl | rfl <;> simp
  let G (x : X) (t : ℝ) := sign * P x t
  have heq : (fun p : X × ℝ =>
      Complex.exp ((((sign * r : ℝ) : ℂ) * Complex.I) * (G p.1 p.2 : ℂ)) * f p.1 p.2) =
      (fun p : X × ℝ => Complex.exp (((r : ℂ) * Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2) := by
    funext p
    change Complex.exp (_ * ((sign * P p.1 p.2 : ℝ) : ℂ)) * _ = _
    rw [remote_signed_phase_mul _ _ _ hsign]
  have h := hbox (τ := 1) (W := W) hab (mul_ne_zero hsign0 hr) zero_lt_one
    (zero_le_one.trans hW) G q f (by rw [heq]; exact hi) ?_
  · simpa only [heq, habs, mul_one] using h
  · filter_upwards [hall] with z hz
    rcases hz with ⟨hP,hq,hf,hd,hpos,ha,hb,haJ,hqJ⟩
    refine ⟨continuousOn_const.mul hP,hq,hf,?_,hpos,ha,hb,haJ,?_⟩
    · intro x hx
      have hh := (hd x hx).const_mul sign
      rcases hsign with hsign | hsign <;> simpa [G, hsign] using hh
    · intro x hx i hip hiJ
      exact (hqJ x hx i hip hiJ).trans
        (le_mul_of_one_le_right (hQ i) (one_le_pow₀ hW))

end Falconer
