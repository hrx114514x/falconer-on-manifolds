import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Explicit one-scale slack for the Ren adapter. These lemmas do not
assert the straight-tube incidence theorem. Work with R = δ⁻¹. -/
namespace Falconer
noncomputable section
open Filter

/-- Rounding a sample size costs only a fixed factor. -/
theorem ren_ceil_bounds {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2*x := by
  refine ⟨Nat.le_ceil x, ?_⟩
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

/-- At all admissible radii the expected-scale normalization is at least
one, even for a plate exponent smaller than the sample exponent. -/
theorem ren_sample_radius {R a b r : ℝ} (hR : 1 ≤ R)
    (hb : 0 ≤ b) (hba : b ≤ a) (hr : R⁻¹ ≤ r) :
    1 ≤ (⌈R^a⌉₊ : ℝ) * r^b := by
  have hR0 : 0 < R := by linarith
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR0
  have hrr : R⁻¹ ^ b ≤ r^b := Real.rpow_le_rpow hRinv.le hr hb
  have hpow : R^b ≤ (⌈R^a⌉₊ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hR hba).trans (Nat.le_ceil _)
  have hprod : R^b * (R⁻¹)^b = 1 := by
    rw [Real.inv_rpow hR0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR0 b).ne']
  rw [← hprod]
  exact mul_le_mul hpow hrr (Real.rpow_nonneg hRinv.le _) (Nat.cast_nonneg _)

/-- Exact ceiling threshold. The lower bound makes the factorial
moment argument valid with one fixed integer J at every radius. -/
theorem ren_sampling_threshold {R u n r b : ℝ} {J : ℕ}
    (hR : 1 ≤ R) (hu : 0 ≤ u) (hnr : 1 ≤ n*r^b)
    (hJ : (2 : ℝ)*J ≤ R^(4*u)) :
    let T := ⌈R^(4*u)*n*r^b⌉₊
    2*J ≤ T ∧
      R^(4*u)*n*r^b ≤ (T:ℝ) ∧ (T:ℝ) ≤ 2*R^(4*u)*n*r^b := by
  dsimp
  have hp : 1 ≤ R^(4*u) := Real.one_le_rpow hR (by positivity)
  have hq : R^(4*u) ≤ R^(4*u)*n*r^b := by
    rw [mul_assoc]
    nlinarith
  obtain ⟨hl, hh⟩ := ren_ceil_bounds (hp.trans hq)
  refine ⟨?_, hl, by linarith only [hh]⟩
  exact_mod_cast hJ.trans (hq.trans hl)

/-- The moment bound's ratio has the stated power loss uniformly in
r. No dependence on n or the radius survives. -/
theorem ren_sampling_ratio {R u C n r b p T : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hnr : 0 < n*r^b)
    (hp : p ≤ C*R^(2*u)*r^b) (hn : 0 ≤ n)
    (hT : R^(4*u)*n*r^b ≤ T) :
    2*n*p/T ≤ 2*C*R^(-2*u) := by
  have hpow : 0 < R^(4*u) := Real.rpow_pos_of_pos hR _
  have hT0 : 0 < T := (mul_pos hpow hnr).trans_le (by simpa [mul_assoc] using hT)
  apply (div_le_iff₀ hT0).mpr
  calc
    2*n*p ≤ 2*n*(C*R^(2*u)*r^b) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (2*C*R^(-2*u))*(R^(4*u)*n*r^b) := by
      have he : R^(-2*u)*R^(4*u) = R^(2*u) := by
        rw [← Real.rpow_add hR]
        congr 1 <;> ring
      calc
        _ = 2*C*(R^(2*u))*n*r^b := by ring
        _ = 2*C*(R^(-2*u)*R^(4*u))*n*r^b := by rw [he]
        _ = _ := by ring
    _ ≤ (2*C*R^(-2*u))*T := mul_le_mul_of_nonneg_left hT (by positivity)

/-- A single fixed integer moment suffices for the whole polynomial
net, with room to absorb constants. -/
theorem ren_choose_moment {u D : ℝ} (hu : 0 < u) :
    ∃ J : ℕ, 0 < J ∧ D+2*u < u*J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 ((D+2*u)/u))
  have hp : (0:ℝ) < J := (le_max_left _ _).trans_lt hJ
  refine ⟨J, by exact_mod_cast hp, ?_⟩
  have h := (le_max_right 0 ((D+2*u)/u)).trans_lt hJ
  simpa [mul_comm] using (div_lt_iff₀ hu).mp h

/-- The fixed moment gives a failure probability smaller than R^-u/4
after summing over at most Cnet R^D tests, for all large R. -/
theorem ren_fixed_moment_slack {u D C Cnet : ℝ} {J : ℕ}
    (hu : 0 < u) (hC : 0 ≤ C) (hCn : 0 ≤ Cnet)
    (hJ : D+2*u < u*J) :
    ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ (2:ℝ)*J ≤ R^(4*u) ∧
      (Cnet*R^D)*(2*C*R^(-2*u))^J < R^(-u)/4 := by
  have he : 0 < u*J-D-u := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < 4*u by positivity)).eventually_ge_atTop (2*(J:ℝ)),
    (tendsto_rpow_atTop hu).eventually_ge_atTop (2*C),
    (tendsto_rpow_atTop he).eventually_gt_atTop (4*Cnet)] with R hR ht hc hsmall
  refine ⟨hR,ht,?_⟩
  have hR0 : 0 < R := by linarith
  have hratio : 2*C*R^(-2*u) ≤ R^(-u) := by
    calc
      _ ≤ R^u*R^(-2*u) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = R^(-u) := by rw [← Real.rpow_add hR0]; congr 1 <;> ring
  have hmul : (Cnet*R^D)*(2*C*R^(-2*u))^J ≤ Cnet*R^(D-u*J) := by
    calc
      _ ≤ (Cnet*R^D)*(R^(-u))^J :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
      _ = Cnet*R^(D-u*J) := by rw [← Real.rpow_mul_natCast hR0.le, mul_assoc, ← Real.rpow_add hR0]; congr 2 <;> ring
  refine hmul.trans_lt ?_
  have hh := mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hR0 (D-u*J))
  have hpow : R^(u*J-D-u)*R^(D-u*J) = R^(-u) := by
    rw [← Real.rpow_add hR0]; congr 1 <;> ring
  rw [hpow] at hh
  linarith only [hh, show 4*Cnet*R^(D-u*J) = 4*(Cnet*R^(D-u*J)) by ring]

end
end Falconer
