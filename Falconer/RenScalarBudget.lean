import Mathlib.Tactic

/-! Explicit polynomial budget for bounded-depth arithmetic closure. -/
namespace Falconer
noncomputable section

def renScalarFactor (d : ℕ) : ℝ :=
  2 + ((2:ℝ)^d * (3:ℝ)^d * (d+1:ℝ)^d)^5 *
    (3:ℝ)^d * (21:ℝ)^d * (d+1:ℝ)^d

def renScalarNext (d : ℕ) (K : ℝ) : ℝ :=
  renScalarFactor d * K^(8+d)

def renScalarWidth (K : ℝ) : ℕ := ⌈2*K+4⌉₊

theorem renScalarWidth_lower {K : ℝ} : 2*K+4 ≤ (renScalarWidth K : ℝ) :=
  Nat.le_ceil _

theorem renScalarWidth_upper {K : ℝ} (hK : 1 ≤ K) :
    2*(renScalarWidth K : ℝ)+7 ≤ 21*K := by
  unfold renScalarWidth
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*K+4 by linarith)]

theorem renScalarFactor_ge_two (d : ℕ) : 2 ≤ renScalarFactor d := by
  unfold renScalarFactor
  have h : 0 ≤ ((2:ℝ)^d * (3:ℝ)^d * (d+1:ℝ)^d)^5 * (3:ℝ)^d * (21:ℝ)^d * (d+1:ℝ)^d := by positivity
  linarith

theorem renScalarNext_ge_square {d : ℕ} {K : ℝ} (hK : 1 ≤ K) :
    K^2 ≤ renScalarNext d K := by
  have hp : K^2 ≤ K^(8+d) := pow_le_pow_right₀ hK (by omega)
  have hpos : 0 ≤ K^(8+d) := by positivity
  unfold renScalarNext
  calc
    _ ≤ K^(8+d) := hp
    _ = 1*K^(8+d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [renScalarFactor_ge_two d]) hpos

theorem renScalarNext_ge_double {d : ℕ} {K : ℝ} (hK : 1 ≤ K) :
    2*K ≤ renScalarNext d K := by
  have hp : K ≤ K^(8+d) := by
    simpa using (pow_le_pow_right₀ hK (by omega : 1 ≤ 8+d))
  unfold renScalarNext
  calc
    _ ≤ 2*K^(8+d) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (renScalarFactor_ge_two d) (by positivity)

theorem renScalarNext_mono_self {d : ℕ} {K : ℝ} (hK : 1 ≤ K) :
    K ≤ renScalarNext d K :=
  (by linarith : K ≤ 2*K).trans (renScalarNext_ge_double hK)

theorem renScalarNext_card_bound {d : ℕ} {K n T : ℝ} (hK : 1 ≤ K)
    (hn : 0 ≤ n) (hT : 0 ≤ T) (hcard : T ≤ K^3) :
    T * ((2:ℝ)^d*(3:ℝ)^d*(d+1:ℝ)^d*K)^5 *
      ((3:ℝ)^d*(2*(renScalarWidth K:ℝ)+7)^d*(d+1:ℝ)^d) * n
      ≤ renScalarNext d K * n := by
  let D := (2:ℝ)^d*(3:ℝ)^d*(d+1:ℝ)^d
  have hK0 : 0 ≤ K := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hW : 0 ≤ 2*(renScalarWidth K:ℝ)+7 := by positivity
  have hpow := pow_le_pow_left₀ hW (renScalarWidth_upper hK) d
  change T * (D*K)^5 * ((3:ℝ)^d*(2*(renScalarWidth K:ℝ)+7)^d*(d+1:ℝ)^d) * n ≤ _
  calc
    _ ≤ K^3 * (D*K)^5 * ((3:ℝ)^d*(21*K)^d*(d+1:ℝ)^d) * n := by
      gcongr
    _ = (D^5*(3:ℝ)^d*(21:ℝ)^d*(d+1:ℝ)^d)*K^(8+d)*n := by
      rw [mul_pow D K, mul_pow (21:ℝ) K, pow_add]
      ring
    _ ≤ renScalarNext d K * n := by
      unfold renScalarNext renScalarFactor
      change _ ≤ (2+D^5*(3:ℝ)^d*(21:ℝ)^d*(d+1:ℝ)^d)*K^(8+d)*n
      gcongr
      linarith

theorem renScalarBudget_product {K U V : ℝ} (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : U ≤ K) (hv : V ≤ K) :
    U*V ≤ K^3 := by
  calc
    _ ≤ K*K := mul_le_mul hu hv hV (by linarith)
    _ = K^2 := by ring
    _ ≤ K^3 := pow_le_pow_right₀ hK (by norm_num)

theorem renScalarBudget_triple {K U V : ℝ} (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : U ≤ K) (hv : V ≤ K) :
    V*(U*U) ≤ K^3 := by
  calc
    _ ≤ K*(K*K) := by gcongr
    _ = _ := by ring

def renScalarIterBudget (d : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => K
  | n+1 => renScalarNext d (renScalarIterBudget d K n)

theorem renScalarIterBudget_ge_one {d : ℕ} {K : ℝ} (hK : 1 ≤ K) (j : ℕ) :
    1 ≤ renScalarIterBudget d K j := by
  induction j with
  | zero => exact hK
  | succ j ih =>
    exact ih.trans (renScalarNext_mono_self ih)

theorem renScalarIterBudget_step_ge {d : ℕ} {K : ℝ} (hK : 1 ≤ K) (j : ℕ) :
    renScalarIterBudget d K j ≤ renScalarIterBudget d K (j+1) :=
  renScalarNext_mono_self (renScalarIterBudget_ge_one hK j)

/-- Explicit finite-depth polynomial growth, with the coefficient
depending only on the fixed dimension and arithmetic depth. -/
def renScalarIterFactor (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => renScalarFactor d * (renScalarIterFactor d j)^(8+d)

theorem renScalarIterBudget_formula (d j : ℕ) (K : ℝ) :
    renScalarIterBudget d K j = renScalarIterFactor d j * K^((8+d)^j) := by
  induction j with
  | zero => simp [renScalarIterBudget,renScalarIterFactor]
  | succ j ih =>
    simp only [renScalarIterBudget, renScalarIterFactor,renScalarNext,ih,mul_pow, ←pow_mul]
    rw [pow_succ]
    ring

end
end Falconer
