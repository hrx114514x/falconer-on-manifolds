import Falconer.IBPAmplitudeJets
import Falconer.ReciprocalIBPJets
import Falconer.NonstationaryBoxes

open Filter Set MeasureTheory
open scoped Topology ContDiff Interval

namespace Falconer

/-- Conditional discarded angular slice estimate. The hypotheses are finite
normalized phase jet budgets and endpoint localization, and the conclusion
has the prescribed order of decay in W/(|r| τ). -/
theorem rejectedAngularSlice_decay {c : ℝ} (hc : 0 < c)
    (A Q : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b r τ W : ℝ}, r ≠ 0 → 0 < τ → 0 ≤ W →
      ∀ {P q : ℝ → ℝ} {f : ℝ → ℂ},
        ContinuousOn P [[a,b]] → ContDiff ℝ ∞ q → ContDiff ℝ ∞ f →
        (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt P (τ*q x) x) →
        (∀ x ∈ [[a,b]], c ≤ q x) →
        f =ᶠ[𝓝 a] (0 : ℝ → ℂ) → f =ᶠ[𝓝 b] (0 : ℝ → ℂ) →
        (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i f x‖ ≤ A i * W^i) →
        (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J → ‖iteratedFDeriv ℝ i q x‖ ≤ Q i * W^i) →
        ‖∫ x in a..b, Complex.exp (((r : ℂ)*Complex.I) * (P x : ℂ)) * f x‖ ≤
          |b-a| * C * (W / (|r| * τ))^J := by
  obtain ⟨B,hB,hrec⟩ := exists_scaled_reciprocal_extension c hc Q hQ
  refine ⟨ibpJetBudget A B J 0, ibpJetBudget_nonneg hA hB J 0, ?_⟩
  intro a b r τ W hr hτ hW P q f hP hq hf hd hqpos ha hb hbA hbQ
  obtain ⟨u,hu,hub⟩ := hrec q W hW hq
  let h : ℝ → ℂ := Complex.ofRealLI ∘ u
  let φ (x : ℝ) := τ⁻¹ * P x
  have hh : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp hu
  have hφ : ContinuousOn φ [[a,b]] := continuousOn_const.mul hP
  have hφd (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) : HasDerivAt φ (q x) x := by
    have hd' := (hd x hx).const_mul τ⁻¹
    simpa only [φ, ← mul_assoc, inv_mul_cancel₀ hτ.ne',one_mul] using hd'
  have hi (x : ℝ) (hx : x ∈ [[a,b]]) : (q x : ℂ) * h x = 1 := by
    have hne : q x ≠ 0 := (hc.trans_le (hqpos x hx)).ne'
    change (q x : ℂ) * (u x : ℂ) = 1
    rw [(hub x (hqpos x hx)).1, ← Complex.ofReal_mul, mul_inv_cancel₀ hne,Complex.ofReal_one]
  have hj (x : ℝ) (hx : x ∈ [[a,b]]) (i : ℕ) (hi : i ≤ J) :
      ‖iteratedDeriv i h x‖ ≤ B i * W^i := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hu.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    exact (hub x (hqpos x hx)).2 i (fun k hk hki => hbQ x hx k hk (hki.trans hi))
  have hbound := phase_integral_decay_of_ibp_jets (mul_ne_zero hr hτ.ne') hW
    hφ hq.continuous.continuousOn hφd hh hf hi ha hb hA hB J hbA hj
  have e (x : ℝ) : ((((r*τ : ℝ) : ℂ)*Complex.I) * (φ x : ℂ)) =
      ((r : ℂ)*Complex.I) * (P x : ℂ) := by
    simp only [φ,Complex.ofReal_mul,Complex.ofReal_inv]
    have hz : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    field_simp
    ring
  simpa only [e,abs_mul,abs_of_pos hτ] using hbound


/-- Conditional rejected angular box bound: apply the one-coordinate
estimate before taking absolute values in the transverse variables. -/
theorem rejectedAngularBox_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {c : ℝ} (hc : 0 < c) (A Q : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b r τ W : ℝ}, a ≤ b → r ≠ 0 → 0 < τ → 0 ≤ W →
      ∀ (P q : X → ℝ → ℝ) (f : X → ℝ → ℂ),
        IntegrableOn
          (fun p : X × ℝ => Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2)
          (s ×ˢ Ioc a b) (μ.prod volume) →
        (∀ᵐ z ∂(μ.restrict s),
          ContinuousOn (P z) [[a,b]] ∧ ContDiff ℝ ∞ (q z) ∧ ContDiff ℝ ∞ (f z) ∧
          (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (P z) (τ*q z x) x) ∧
          (∀ x ∈ [[a,b]], c ≤ q z x) ∧ f z =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧
          f z =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
          (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i (f z) x‖ ≤ A i * W^i) ∧
          (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J → ‖iteratedFDeriv ℝ i (q z) x‖ ≤ Q i * W^i)) →
        ‖∫ p in s ×ˢ Ioc a b,
            Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2 ∂(μ.prod volume)‖ ≤
          μ.real s * (|b-a| * C * (W / (|r| * τ))^J) := by
  obtain ⟨C,hC,hCb⟩ := rejectedAngularSlice_decay hc A Q hA hQ J
  refine ⟨C,hC,?_⟩
  intro a b r τ W hab hr hτ hW P q f hi hall
  apply norm_setIntegral_prod_le_of_uniform_section_bound hs hi
  filter_upwards [hall] with z hz
  rcases hz with ⟨hP,hq,hf,hd,hpos,ha,hb,haJ,hqJ⟩
  rw [← intervalIntegral.integral_of_le hab]
  exact hCb hr hτ hW hP hq hf hd hpos ha hb haJ hqJ

end Falconer
