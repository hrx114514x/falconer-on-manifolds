import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Rounding continuous radial contact endpoints to dyadic mesh depths

The profile estimates here retain the explicit per-mesh exponent losses.
They are independent of the straight-tube incidence statement.
-/
namespace Falconer

noncomputable section

/-- Integer depth from the continuous normalized depth. -/
def radialContactDepth (N : ℕ) (u : ℝ) : ℕ := ⌊(N : ℝ) * u⌋₊

/-- Corresponding normalized mesh depth. -/
def radialContactMesh (N : ℕ) (u : ℝ) : ℝ :=
  (radialContactDepth N u : ℝ) / N

theorem radialContactDepth_le {N : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    radialContactDepth N u ≤ N := by
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hu)
  have hb : (N : ℝ) * u ≤ N := by simpa using mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg (α := ℝ) N)
  exact_mod_cast h.trans hb

theorem radialContactMesh_bounds {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ radialContactMesh N u ∧ radialContactMesh N u ≤ u ∧
    u - 1 / (N : ℝ) < radialContactMesh N u := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Nat.floor_le (mul_nonneg hn.le hu)
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * u)
  unfold radialContactMesh radialContactDepth
  refine ⟨by positivity, (div_le_iff₀ hn).2 (by simpa [mul_comm] using h1), ?_⟩
  apply (lt_div_iff₀ hn).2
  rw [sub_mul, div_mul_cancel₀ _ hn.ne']
  nlinarith

theorem radialContactMesh_one {N : ℕ} (hN : 0 < N) :
    radialContactMesh N 1 = 1 := by
  simp [radialContactMesh, radialContactDepth, show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']

theorem radialContactMesh_margins {N : ℕ} (hN : 0 < N)
    {A B h a : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : a ≤ A) (hBA : h ≤ B - A) (hBA' : B - A ≤ a / 2)
    (hAB : a / 2 ≤ 2 * A - B) (hB : 3 * a / 2 ≤ 1 - B) :
    let A' := radialContactMesh N A
    let B' := radialContactMesh N B
    a - 1 / (N : ℝ) < A' ∧
    h - 1 / (N : ℝ) < B' - A' ∧
    B' - A' < a / 2 + 1 / (N : ℝ) ∧
    a / 2 - 2 / (N : ℝ) < 2 * A' - B' ∧
    3 * a / 2 ≤ 1 - B' := by
  obtain ⟨_, ha1, ha2⟩ := radialContactMesh_bounds hN hA0
  obtain ⟨_, hb1, hb2⟩ := radialContactMesh_bounds hN hB0
  have htwo : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · have hmargin : a / 2 - 2 / (N : ℝ) ≤ 2 * A - B - 2 / (N : ℝ) := by linarith only [hAB]
    exact hmargin.trans_lt (by linarith)
  · linarith

theorem radialContactDepth_strict {N : ℕ} (hN : 0 < N) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : 1 / (N : ℝ) ≤ B - A) :
    radialContactDepth N A < radialContactDepth N B := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨_, h1, _⟩ := radialContactMesh_bounds hN hA
  obtain ⟨_, _, h2⟩ := radialContactMesh_bounds hN hB
  have h : radialContactMesh N A < radialContactMesh N B := by linarith
  unfold radialContactMesh at h
  exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h

/-- Profile values change by at most the slope bound times one mesh width. -/
theorem radialContactMesh_profile {N : ℕ} (hN : 0 < N) {u d : ℝ}
    (hu : 0 ≤ u) (hd : 0 ≤ d) {m : ℝ → ℝ}
    (hmono : Monotone m)
    (hslope : ∀ x y : ℝ, x ≤ y → m y - m x ≤ d * (y - x)) :
    0 ≤ m u - m (radialContactMesh N u) ∧
    m u - m (radialContactMesh N u) ≤ d / (N : ℝ) := by
  obtain ⟨_, h1, h2⟩ := radialContactMesh_bounds hN hu
  have h3 := hslope _ _ h1
  have h4 := mul_le_mul_of_nonneg_left (show u - radialContactMesh N u ≤ 1 / (N : ℝ) by linarith) hd
  exact ⟨sub_nonneg.mpr (hmono h1), by linarith [show d * (1 / (N : ℝ)) = d / (N : ℝ) by ring]⟩

/-- Rounded forward contacts lose at most one mesh error. -/
theorem radialContactMesh_forward {N : ℕ} (hN : 0 < N) {m : ℝ → ℝ}
    {A q w : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hmono : Monotone m)
    (hcontact : ∀ x, A ≤ x → x ≤ 1 → m x - m A ≥ q * (x - A))
    (hw : radialContactMesh N A ≤ w) (hw1 : w ≤ 1) :
    q * (w - radialContactMesh N A) - q / (N : ℝ) ≤
      m w - m (radialContactMesh N A) := by
  obtain ⟨_, h1, h2⟩ := radialContactMesh_bounds hN hA
  have h3 := mul_le_mul_of_nonneg_left (show A - radialContactMesh N A ≤ 1 / (N : ℝ) by linarith) hq
  have h4 : q * (1 / (N : ℝ)) = q / (N : ℝ) := by ring
  by_cases h : A ≤ w
  · have hc := hcontact w h hw1
    have hm := hmono h1
    nlinarith
  · have hm := hmono hw
    have h5 := mul_le_mul_of_nonneg_left (show w - radialContactMesh N A ≤ A - radialContactMesh N A by linarith) hq
    linarith

/-- The contact slope transfers to two integer mesh depths, with a single
loss of q in dyadic exponent units (not q per traversed level). -/
theorem radialContactDepth_forward {N : ℕ} (hN : 0 < N)
    {m : ℝ → ℝ} {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hmono : Monotone m)
    (hcontact : ∀ x, A ≤ x → x ≤ 1 → m x - m A ≥ q * (x - A))
    {k : ℕ} (hk0 : radialContactDepth N A ≤ k) (hk1 : k ≤ N) :
    q * ((k : ℝ) - (radialContactDepth N A : ℝ)) - q ≤
      (N : ℝ) * (m ((k : ℝ) / N) - m (radialContactMesh N A)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hkw : radialContactMesh N A ≤ (k : ℝ) / N :=
    (div_le_div_iff_of_pos_right hn).mpr (by exact_mod_cast hk0)
  have hk' : (k : ℝ) / N ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using (show (k : ℝ) ≤ N by exact_mod_cast hk1))
  have h := radialContactMesh_forward hN hA hq hmono hcontact hkw hk'
  have hh := mul_le_mul_of_nonneg_left h hn.le
  unfold radialContactMesh at hh
  have heq : (N : ℝ) *
      (q * ((k : ℝ) / N - (radialContactDepth N A : ℝ) / N) - q / N) =
      q * ((k : ℝ) - (radialContactDepth N A : ℝ)) - q := by
    field_simp
  rw [heq] at hh
  exact hh

/-- Numerical Taylor error ratio from rounded depths. It is small by the
strict margin, with the floor losses explicitly bounded. -/
theorem radialContactMesh_Taylor_ratio {N : ℕ}
    {A B margin : ℝ} (hB : 0 ≤ B)
    (hm : margin ≤ 2 * A - B) :
    (2 : ℝ) ^ ((radialContactDepth N B : ℝ) - 2 * radialContactDepth N A) ≤
      (2 : ℝ) ^ (2 - (N : ℝ) * margin) := by
  have ha1 := Nat.lt_floor_add_one ((N : ℝ) * A)
  have hb1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hB)
  have hh := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) N)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold radialContactDepth
  nlinarith

/-- The rescaled dyadic target radius is the ratio of original mesh radii. -/
theorem radialContactDepth_rescale (j k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (j : ℝ) =
      (2 : ℝ) ^ ((j : ℝ) - k) := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

end
end Falconer
