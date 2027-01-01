import Falconer.ActualGraphRejectionIntegral
import Falconer.ActualPhysicalFrequency

/-! The scalar kernel of the far transition uses the original signed
geodesic lengths. A fixed smooth radial cutoff multiplied by any
fixed inverse stationary power is globally smooth after localization;
two radial integrations give a summable collision kernel without
assuming a density for either distance law. -/
open MeasureTheory Set Filter
open scoped ContDiff Interval Topology
namespace Falconer
noncomputable section

def farRadialAmplitude (s : ℝ) (t : ℝ) : ℂ :=
  (graphShellBump t : ℂ) * ((t^(-s) : ℝ) : ℂ)

theorem graphShellBump_zero_germ {t : ℝ}
    (ht : t ∉ tsupport (graphShellBump : ℝ → ℝ)) :
    (fun x : ℝ => (graphShellBump x:ℂ)) =ᶠ[𝓝 t] (0:ℝ→ℂ) := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ht] with x hx
  have hz : graphShellBump x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  simp [hz]

theorem contDiff_farRadialAmplitude (s : ℝ) :
    ContDiff ℝ ∞ (farRadialAmplitude s) := by
  have hpos : ContDiffOn ℝ ∞ (farRadialAmplitude s) (Ioi 0) := by
    exact (Complex.ofRealCLM.contDiff.comp graphShellBump.contDiff).contDiffOn.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_id.rpow_const_of_ne (fun t ht => (show 0 < t from ht).ne')))
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases h : 0 < t
  · exact hpos.contDiffAt (isOpen_Ioi.mem_nhds h)
  · have ht : t ∉ tsupport (graphShellBump : ℝ → ℝ) := fun hS =>
      h (lt_trans (by norm_num) (graphShellBump_properties.2.2.2 hS).1)
    have he : farRadialAmplitude s =ᶠ[𝓝 t] (0:ℝ→ℂ) := by
      filter_upwards [graphShellBump_zero_germ ht] with x hx
      simp only [Pi.zero_apply] at hx
      simp [farRadialAmplitude,hx]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem farRadialAmplitude_zero_germ (s t : ℝ)
    (ht : t = 1/4 ∨ t = 4) :
    farRadialAmplitude s =ᶠ[𝓝 t] (0:ℝ→ℂ) := by
  have hn : t ∉ tsupport (graphShellBump : ℝ → ℝ) := by
    intro hh
    have H := graphShellBump_properties.2.2.2 hh
    rcases ht with rfl | rfl
    · exact lt_irrefl _ H.1
    · exact lt_irrefl _ H.2
  filter_upwards [graphShellBump_zero_germ hn] with x hx
  simp only [Pi.zero_apply] at hx
  simp [farRadialAmplitude,hx]

theorem iteratedDeriv_farRadialAmplitude_zero (s t : ℝ)
    (ht : t = 1/4 ∨ t = 4) (j : ℕ) :
    iteratedDeriv j (farRadialAmplitude s) t = 0 := by
  rw [(farRadialAmplitude_zero_germ s t ht).iteratedDeriv_eq]
  have H (n : ℕ) : iteratedDeriv n (0:ℝ→ℂ) = 0 := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext (fun x => deriv_const x 0)
  rw [H]
  rfl

/-- Arbitrary fixed-order radial linear-phase decay, and a trivial bound
at zero frequency, on the same compact amplitude. -/
theorem farRadialKernel_order (s : ℝ) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ ξ : ℝ,
      ‖∫ t in (1/4:ℝ)..4, Complex.exp (((ξ:ℂ)*Complex.I)*(t:ℂ)) * farRadialAmplitude s t‖ ≤
        C*(1+|ξ|)^(- (J:ℤ)) := by
  let g := fun n => iteratedDeriv n (farRadialAmplitude s)
  let D₀ := ∫ t in (1/4:ℝ)..4, ‖g 0 t‖
  let D := ∫ t in (1/4:ℝ)..4, ‖g J t‖
  let C := (2:ℝ)^J * max D₀ D
  have hD₀ : 0 ≤ D₀ := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro ξ
  have hf := contDiff_farRadialAmplitude s
  have hc (n : ℕ) : ContinuousOn (g n) [[(1/4:ℝ),4]] :=
    (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).continuousOn
  have hd (n : ℕ) (x : ℝ) (_ : x ∈ Ioo (min (1/4:ℝ) 4) (max (1/4:ℝ) 4)) :
      HasDerivAt (g n) (g (n+1) x) x := by
    dsimp [g]
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast (show (n:ℕ∞) < ⊤ from ENat.coe_lt_top n))) x).hasDerivAt
  have hz (n : ℕ) : g n (1/4) = 0 ∧ g n 4 = 0 :=
    ⟨iteratedDeriv_farRadialAmplitude_zero _ _ (Or.inl rfl) n,
      iteratedDeriv_farRadialAmplitude_zero _ _ (Or.inr rfl) n⟩
  have htriv : ‖∫ t in (1/4:ℝ)..4, Complex.exp (((ξ:ℂ)*Complex.I)*(t:ℂ))*farRadialAmplitude s t‖ ≤ D₀ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [norm_mul,mul_right_comm (ξ:ℂ) Complex.I (t:ℂ),← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    simp [g,iteratedDeriv_zero]
  have hp : 0 < 1+|ξ| := by positivity
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  by_cases hsmall : |ξ| ≤ 1
  · have hpow : (1+|ξ|)^J ≤ (2:ℝ)^J :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ D₀*(2:ℝ)^J := mul_le_mul htriv hpow (by positivity) hD₀
      _ ≤ C := by dsimp [C]; rw [mul_comm D₀]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have hlarge : 1 < |ξ| := lt_of_not_ge hsmall
    have hξ : ξ ≠ 0 := abs_pos.mp (zero_lt_one.trans hlarge)
    have H := radial_integral_decay (by norm_num : (1/4:ℝ) ≤ 4) hξ g hc hd hz J
    have H' : ‖∫ t in (1/4:ℝ)..4, Complex.exp (((ξ:ℂ)*Complex.I)*(t:ℂ))*farRadialAmplitude s t‖ ≤ D/|ξ|^J := by
      simpa [g,D,iteratedDeriv_zero] using H
    have hpow : (1+|ξ|)^J ≤ (2*|ξ|)^J :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (D/|ξ|^J)*(2*|ξ|)^J := mul_le_mul H' hpow (by positivity) (by positivity)
      _ = D*(2:ℝ)^J := by rw [mul_pow]; field_simp [hξ,abs_ne_zero.mpr hξ] <;> ring
      _ ≤ C := by dsimp [C]; rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- With equal-sign or opposite-sign stationary modes, the same
inverse-square kernel is controlled by the difference of the true
positive distance values. Opposite signs are the delicate case. -/
theorem abs_stationary_pair_ge_gap {d₁ d₂ s₁ s₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    |d₁-d₂| ≤ |s₁*d₁+s₂*d₂| := by
  rcases hs₁ with rfl|rfl <;> rcases hs₂ with rfl|rfl
  · rw [one_mul,one_mul,abs_of_nonneg (add_nonneg hd₁ hd₂)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp [sub_eq_add_neg]
  · rw [neg_one_mul,one_mul,show -d₁+d₂ = -(d₁-d₂) by ring,abs_neg]
  · rw [neg_one_mul,neg_one_mul,show -d₁ + -d₂ = -(d₁+d₂) by ring,abs_neg,abs_of_nonneg (add_nonneg hd₁ hd₂)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Unbalanced far pairs: stationary value of the larger displacement
cannot be cancelled by the smaller unexpanded phase, by calibration.
This proves the frequency gap used before arbitrary-order radial IBP. -/
theorem abs_unbalanced_stationary_ge_half {D d p sign : ℝ}
    (hD : 0 < D) (hd : 2*d ≤ D) (hp : |p| ≤ d)
    (hs : sign = 1 ∨ sign = -1) :
    D/2 ≤ |sign*D+p| := by
  have ht := abs_le.mp hp
  rcases hs with rfl|rfl
  · rw [one_mul]
    exact (show D/2 ≤ D+p by linarith).trans (le_abs_self _)
  · rw [neg_one_mul]
    exact (show D/2 ≤ -(-D+p) by linarith).trans (neg_le_abs _)

/-- Two comparable genuine positive distances in the dyadic coarse
band contribute only the stated stationary prefactor. The constants
are independent of the dyadic depths. -/
theorem far_stationary_prefactor_bound {V P c D₁ D₂ : ℝ}
    (hV : 0 < V) (hP : 0 < P) (hc : 0 < c)
    (hD₁ : c/P ≤ D₁) (hD₂ : c/P ≤ D₂) (n : ℕ) :
    (V*D₁)^(-(n:ℝ)/2)*(V*D₂)^(-(n:ℝ)/2) ≤
      c^(-(n:ℝ))*(V/P)^(-(n:ℝ)) := by
  have hpos : 0 < c/P := div_pos hc hP
  have h₁ : V*(c/P) ≤ V*D₁ := mul_le_mul_of_nonneg_left hD₁ hV.le
  have h₂ : V*(c/P) ≤ V*D₂ := mul_le_mul_of_nonneg_left hD₂ hV.le
  have hs : -(n:ℝ)/2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁' := Real.rpow_le_rpow_of_nonpos (mul_pos hV hpos) h₁ hs
  have h₂' := Real.rpow_le_rpow_of_nonpos (mul_pos hV hpos) h₂ hs
  calc
    _ ≤ (V*(c/P))^(-(n:ℝ)/2)*(V*(c/P))^(-(n:ℝ)/2) :=
      mul_le_mul h₁' h₂' (Real.rpow_nonneg (by linarith [mul_pos hV hpos]) _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (mul_pos hV hpos)]
      rw [show -(n:ℝ)/2+ -(n:ℝ)/2 = -(n:ℝ) by ring]
      rw [show V*(c/P) = c*(V/P) by ring, Real.mul_rpow hc.le (div_nonneg hV.le hP.le)]

end
end Falconer
