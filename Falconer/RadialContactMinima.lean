import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Continuous selection of the two radial contact scales. The input is the
original ancestry envelope, not an analytic regular-label profile. -/
namespace Falconer
open Set

noncomputable section

def radialContactA (s t d : ℝ) : ℝ := (s-t)/(4*d)

def radialContactH (s t q d : ℝ) : ℝ :=
  radialContactA s t d * (t-q)/(2*d)

/-- A pair of contact points with quantitative gaps, selected using only a
continuous nondecreasing profile whose upper slope is at most the dimension.
The error in the global lower envelope may be as large as one quarter of the
gap between the Frostman slope and the first contact slope. -/
theorem radial_contact_minima
    {s t q d err : ℝ} (hq : 0 ≤ q) (hqt : q < t) (hts : t < s)
    (hsd : s ≤ d) (herr : err ≤ (s-t)/4)
    (m : ℝ → ℝ) (hc : Continuous m) (hm0 : m 0 = 0)
    (hmono : ∀ ⦃u v : ℝ⦄, u ∈ Icc 0 1 → v ∈ Icc 0 1 →
        u ≤ v → m u ≤ m v)
    (hupper : ∀ ⦃u v : ℝ⦄, u ∈ Icc 0 1 → v ∈ Icc 0 1 →
        u ≤ v → m v - m u ≤ d*(v-u))
    (hlower : ∀ u ∈ Icc (0:ℝ) 1, s*u-err ≤ m u) :
    let a := radialContactA s t d
    let h := radialContactH s t q d
    ∃ A B : ℝ, a ≤ A ∧ 2*a ≤ 1-A ∧
      h ≤ B-A ∧ B-A ≤ a/2 ∧ a/2 ≤ 2*A-B ∧
      3*a/2 ≤ 1-B ∧
      (∀ u ∈ Icc A 1, t*(u-A) ≤ m u-m A) ∧
      (∀ u ∈ Icc B 1, q*(u-B) ≤ m u-m B) ∧
      (∀ u ∈ Icc (0:ℝ) A, q*u-err ≤ m u) := by
  let a := radialContactA s t d
  let h := radialContactH s t q d
  change ∃ A B : ℝ, a ≤ A ∧ 2*a ≤ 1-A ∧
      h ≤ B-A ∧ B-A ≤ a/2 ∧ a/2 ≤ 2*A-B ∧
      3*a/2 ≤ 1-B ∧
      (∀ u ∈ Icc A 1, t*(u-A) ≤ m u-m A) ∧
      (∀ u ∈ Icc B 1, q*(u-B) ≤ m u-m B) ∧
      (∀ u ∈ Icc (0:ℝ) A, q*u-err ≤ m u)
  have ht : 0 < t := lt_of_le_of_lt hq hqt
  have hd : 0 < d := by linarith
  have ha : 0 < a := by
    dsimp [a, radialContactA]
    exact div_pos (sub_pos.mpr hts) (mul_pos (by norm_num) hd)
  have haeq : a*(4*d) = s-t := by
    dsimp [a, radialContactA]
    exact div_mul_cancel₀ _ (by positivity)
  have ha1 : a ≤ 1/4 := by
    change (s-t)/(4*d) ≤ 1/4
    apply (div_le_iff₀ (show 0 < 4*d by positivity)).2
    linarith
  have hh : 0 < h := by
    change 0 < a*(t-q)/(2*d)
    exact div_pos (mul_pos ha (sub_pos.mpr hqt)) (mul_pos (by norm_num) hd)
  have hheq : h*(2*d) = a*(t-q) := by
    change a*(t-q)/(2*d)*(2*d) = a*(t-q)
    exact div_mul_cancel₀ _ (by positivity)
  have hhbound : h ≤ a/2 := by
    change a*(t-q)/(2*d) ≤ a/2
    apply (div_le_iff₀ (show 0 < 2*d by positivity)).2
    have hp := mul_le_mul_of_nonneg_left (show t-q ≤ d by linarith) ha.le
    linarith
  let f := fun u : ℝ => m u-t*u
  have hf : Continuous f := hc.sub (continuous_const.mul continuous_id)
  have han : a ∈ Icc (0:ℝ) 1 := ⟨ha.le, by linarith⟩
  have haI : a ∈ Icc a 1 := ⟨le_rfl, han.2⟩
  obtain ⟨A,hAI,hAmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,haI⟩ hf.continuousOn
  have hA0 : A ∈ Icc (0:ℝ) 1 := ⟨ha.le.trans hAI.1,hAI.2⟩
  have hone : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hzero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have hma := hupper hzero han ha.le
  rw [hm0] at hma
  have hAf : f A ≤ d*a := by
    have hx : f A ≤ f a := (isMinOn_iff.mp hAmin) a haI
    dsimp [f] at hx ⊢
    nlinarith [mul_nonneg ht.le ha.le]
  have hf1 : 3*d*a ≤ f 1 := by
    have hx := hlower 1 hone
    dsimp [f]
    nlinarith
  have hfGap : f 1 - f A ≤ d*(1-A) := by
    have hx := hupper hA0 hone hAI.2
    dsimp [f]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hAI.2)]
  have hAmargin : 2*a ≤ 1-A := by
    apply le_of_not_gt
    intro hx
    have hxp := mul_lt_mul_of_pos_right hx hd
    nlinarith
  have hAslope : ∀ u ∈ Icc A 1, t*(u-A) ≤ m u-m A := by
    intro u hu
    have hu' : u ∈ Icc a 1 := ⟨hAI.1.trans hu.1,hu.2⟩
    have hx : f A ≤ f u := (isMinOn_iff.mp hAmin) u hu'
    dsimp [f] at hx
    linarith
  let g := fun u : ℝ => m u-q*u
  have hg : Continuous g := hc.sub (continuous_const.mul continuous_id)
  have hAhI : A+h ∈ Icc (A+h) 1 := ⟨le_rfl,by linarith⟩
  have hAh0 : A+h ∈ Icc (0:ℝ) 1 := ⟨by linarith [hA0.1],hAhI.2⟩
  obtain ⟨B,hBI,hBmin⟩ := isCompact_Icc.exists_isMinOn ⟨A+h,hAhI⟩ hg.continuousOn
  have hBge : h ≤ B-A := by linarith [hBI.1]
  have hBslope' := hAslope B ⟨by linarith, hBI.2⟩
  have hBg : g B ≤ g (A+h) := (isMinOn_iff.mp hBmin) (A+h) hAhI
  have hAh := hupper hA0 hAh0 (by linarith)
  have hBupper : (t-q)*(B-A) ≤ d*h := by
    dsimp [g] at hBg
    nlinarith [mul_nonneg hq hh.le]
  have hBA : B-A ≤ a/2 := by
    apply le_of_not_gt
    intro hx
    have hp := mul_lt_mul_of_pos_left hx (sub_pos.mpr hqt)
    nlinarith
  have hBslope : ∀ u ∈ Icc B 1, q*(u-B) ≤ m u-m B := by
    intro u hu
    have hu' : u ∈ Icc (A+h) 1 := ⟨hBI.1.trans hu.1,hu.2⟩
    have hx : g B ≤ g u := (isMinOn_iff.mp hBmin) u hu'
    dsimp [g] at hx
    linarith
  refine ⟨A,B,hAI.1,hAmargin,hBge,hBA,?_,?_,hAslope,hBslope,?_⟩
  · linarith [hAI.1]
  · linarith
  · intro u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hAI.2⟩
    have hx := hlower u hu'
    have hp := mul_le_mul_of_nonneg_right (show q ≤ s by linarith) hu.1
    linarith

/-- Rounding both endpoints to a grid of mesh at most eps preserves the
three needed margins up to the indicated additive losses. -/
theorem radial_contact_rounded_margins {a h A B A' B' e : ℝ}
    (hA : a ≤ A) (hA1 : 2*a ≤ 1-A) (hBA : h ≤ B-A)
    (hBA' : B-A ≤ a/2) (h2 : a/2 ≤ 2*A-B)
    (hB1 : 3*a/2 ≤ 1-B)
    (heA : |A'-A| ≤ e) (heB : |B'-B| ≤ e) :
    a-e ≤ A' ∧ 2*a-e ≤ 1-A' ∧ h-2*e ≤ B'-A' ∧
    B'-A' ≤ a/2+2*e ∧ a/2-3*e ≤ 2*A'-B' ∧
    3*a/2-e ≤ 1-B' := by
  rcases abs_le.mp heA with ⟨ha0,ha1⟩
  rcases abs_le.mp heB with ⟨hb0,hb1⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- If a contact scale is rounded, the same supporting slope holds on the
rounded interval with one upper-slope mesh error (no loss per tested point). -/
theorem radial_contact_rounded_slope {A A' k d e : ℝ}
    (m : ℝ → ℝ) (hA : A ∈ Icc (0:ℝ) 1) (hA' : A' ∈ Icc (0:ℝ) 1)
    (hk : 0 ≤ k) (hkd : k ≤ d) (he : |A'-A| ≤ e)
    (hmono : ∀ ⦃u v : ℝ⦄, u ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 →
        u ≤ v → m u ≤ m v)
    (hupper : ∀ ⦃u v : ℝ⦄, u ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 →
        u ≤ v → m v-m u ≤ d*(v-u))
    (hcontact : ∀ u ∈ Icc A 1, k*(u-A) ≤ m u-m A)
    (u : ℝ) (hu : u ∈ Icc A' 1) :
    k*(u-A')-d*e ≤ m u-m A' := by
  rcases abs_le.mp he with ⟨he0,he1⟩
  have he' : 0 ≤ e := by linarith
  have hd : 0 ≤ d := hk.trans hkd
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hA'.1.trans hu.1,hu.2⟩
  by_cases hAu : A ≤ u
  · have hc := hcontact u ⟨hAu,hu.2⟩
    by_cases hAA' : A ≤ A'
    · have h := hupper hA hA' hAA'
      have h' := mul_le_mul_of_nonneg_left he1 hd
      nlinarith [mul_nonneg hk (sub_nonneg.mpr hAA')]
    · have hA'A : A' ≤ A := le_of_not_ge hAA'
      have h := hmono hA' hA hA'A
      have h' := mul_le_mul_of_nonneg_left (show A-A' ≤ e by linarith) hk
      have h'' := mul_le_mul_of_nonneg_right hkd he'
      nlinarith
  · have h := hmono hA' hu' hu.1
    have hx : u-A' ≤ e := by linarith
    have h' := mul_le_mul_of_nonneg_left hx hk
    have h'' := mul_le_mul_of_nonneg_right hkd he'
    linarith

end
end Falconer
