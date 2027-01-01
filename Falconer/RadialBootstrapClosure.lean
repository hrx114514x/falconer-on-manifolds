import Falconer.RadialAllScale
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Closing the available-exponent set. The sole gain input is an explicit
one-scale improvement for the original-law relation, with uniform constants.
The argument does not assume any Ren incidence estimate internally. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {X P : Type*} [MeasurableSpace X]

def radialDepthRadius (N : ℕ) : ℝ := (2:ℝ)^(-(N:ℝ))

def radialCapEstimate (F : Set X → P → ℝ → ℝ≥0∞)
    (G : Set X) (q e : ℝ) (N : ℕ) : Prop :=
  ∀ p r, radialDepthRadius N ≤ r → r ≤ 1 →
    F G p r ≤ ENNReal.ofReal ((2:ℝ)^(e*N)*r^q)

def radialAvailable (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞)
    (Γ : Set X) (q : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (C ρ : ℝ≥0∞) (N₀ : ℕ),
    C < ⊤ ∧ ρ < 1 ∧ ∀ N ≥ N₀, ∃ G : Set X,
      MeasurableSet G ∧ G ⊆ Γ ∧ μ (Γ \ G) ≤ C*ρ^N ∧
      radialCapEstimate F G q e N

/-- This input is precisely the one-scale gain on the original relation.
A plate hypothesis, when needed, is part of proving this input (and is
hereditary under thinning the original relation). -/
def radialOneScaleGain (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞)
    (Γ : Set X) (q b ε : ℝ) : Prop :=
  ∃ (C ρ : ℝ≥0∞) (N₀ : ℕ), C < ⊤ ∧ ρ < 1 ∧
    ∀ N ≥ N₀, ∀ G ⊆ Γ, MeasurableSet G →
      radialCapEstimate F G q ε N →
      ∃ B : Set X, MeasurableSet B ∧ μ B ≤ C*ρ^N ∧
        ∀ p, F (G \ B) p (radialDepthRadius N) ≤
          ENNReal.ofReal ((radialDepthRadius N)^(q+b))

theorem radialDepthRadius_anti : Antitone radialDepthRadius := by
  intro i j hij
  unfold radialDepthRadius
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (by exact_mod_cast hij)

theorem radialDepthRadius_pos (N : ℕ) : 0 < radialDepthRadius N := by
  unfold radialDepthRadius
  positivity

theorem radialDepthRadius_le_one (N : ℕ) : radialDepthRadius N ≤ 1 := by
  simpa [radialDepthRadius] using
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -(N:ℝ) ≤ 0 by exact neg_nonpos.mpr (Nat.cast_nonneg _)))

theorem radialCapEstimate_restrict_depth
    (F : Set X → P → ℝ → ℝ≥0∞) (G : Set X)
    {q e ε : ℝ} {M N : ℕ} (hMN : M ≤ N) (he : e*N ≤ ε*M)
    (h : radialCapEstimate F G q e N) : radialCapEstimate F G q ε M := by
  intro p r hr hr1
  exact (h p r ((radialDepthRadius_anti hMN).trans hr) hr1).trans
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
        (Real.rpow_nonneg ((radialDepthRadius_pos M).le.trans hr) _)))

theorem radialAvailable_near (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞)
    (Γ : Set X) (q : ℝ)
    (h : ∀ e > (0:ℝ), ∃ p : ℝ, p ≤ q ∧ q-p ≤ e/2 ∧ radialAvailable μ F Γ p) :
    radialAvailable μ F Γ q := by
  intro e he
  obtain ⟨p,hpq,hgap,hp⟩ := h e he
  obtain ⟨C,ρ,N₀,hC,hρ,ha⟩ := hp (e/2) (by positivity)
  refine ⟨C,ρ,N₀,hC,hρ,?_⟩
  intro N hN
  obtain ⟨G,hG,hsub,hloss,hcap⟩ := ha N hN
  refine ⟨G,hG,hsub,hloss,?_⟩
  intro pin r hr hr1
  exact (hcap pin r hr hr1).trans
    (ENNReal.ofReal_le_ofReal (radial_exponent_closure N hr hpq (by linarith)))

theorem radial_pow_ceil_budget (ρ : ℝ≥0∞) (hρ : ρ < 1) {a : ℝ}
    (ha : 0 < a) (N : ℕ) :
    ρ^⌈a*(N:ℝ)⌉₊ ≤ (ρ^a)^N := by
  by_cases hz : ρ = 0
  · subst ρ
    cases N with
    | zero => simp
    | succ n =>
      have hpos : 0 < a*((n+1:ℕ):ℝ) := by positivity
      have hn : 0 < ⌈a*((n+1:ℕ):ℝ)⌉₊ := Nat.ceil_pos.mpr hpos
      rw [zero_pow hn.ne', ENNReal.zero_rpow_of_pos ha, zero_pow (Nat.succ_ne_zero n)]
  · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (ρ^a), ← ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow_of_exponent_ge hρ.le (Nat.le_ceil _)

theorem radial_pow_rate_lt_one (ρ : ℝ≥0∞) (hρ : ρ < 1) {a : ℝ} (ha : 0 < a) :
    ρ^a < 1 := by
  by_cases h : ρ = 0
  · simp [h,ENNReal.zero_rpow_of_pos ha]
  exact ENNReal.rpow_lt_one hρ ha

/-- Actual all-radius gain on a single retained relation, not separate
normalized laws at each scale. The interval of tested scales is explicit. -/
theorem radial_all_radius_relation
    (F : Set X → P → ℝ → ℝ≥0∞) (G : Set X)
    (hbound : ∀ p r, F G p r ≤ 1)
    (hmono : ∀ p, Monotone (F G p))
    {m n : ℕ} (hmn : m ≤ n)
    {q e₁ e₂ : ℝ} (hq : 0 ≤ q) (hlarge : q*m ≤ e₂*n)
    (hslack : e₁*n+q ≤ e₂*n)
    (hcap : ∀ k ∈ Finset.Icc m n, ∀ p : P,
      F G p (radialDepthRadius k) ≤
        ENNReal.ofReal ((2:ℝ)^(e₁*n)*(radialDepthRadius k)^q)) :
    radialCapEstimate F G q e₂ n := by
  intro p r hr hr1
  by_cases h : radialDepthRadius m ≤ r
  · exact (hbound p r).trans
      (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (radial_large_radius_slack n m hq h hlarge))
  · obtain ⟨k,hk,hlo,hhi⟩ := radial_find_enlarged_depth hmn hr (lt_of_not_ge h).le
    exact ((hmono p hlo).trans (hcap k hk p)).trans
      (ENNReal.ofReal_le_ofReal
        (radial_dyadic_enlargement n ((radialDepthRadius_pos n).trans_le hr) hq hhi
          (radialDepthRadius_pos k).le hslack))

/-- A genuine one-scale gain yields an available exponent. The same
initial good set is tested at every depth from ceil(aN) to N. No
multiplication of conditional probabilities or reweighting takes place. -/
theorem radialAvailable_step
    (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞) (Γ : Set X)
    (hrel : ∀ p r, Monotone (fun G : Set X => F G p r))
    (hbound : ∀ G p r, F G p r ≤ 1)
    (hmono : ∀ G p, Monotone (F G p))
    {q b ε p : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (hε : 0 < ε)
    (hqp : q ≤ p) (hp : p ≤ q+b)
    (havailable : radialAvailable μ F Γ q)
    (hgain : radialOneScaleGain μ F Γ q b ε) :
    radialAvailable μ F Γ p := by
  classical
  intro e he
  let a := min (1/2:ℝ) (e/(8*(p+1)))
  have hp0 : 0 ≤ p := hq.trans hqp
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hap : a*p ≤ e/8 := by
    have ha := min_le_right (1/2:ℝ) (e/(8*(p+1)))
    have hh := (le_div_iff₀ (show 0 < 8*(p+1) by positivity)).mp ha
    nlinarith [mul_nonneg ha0.le hp0]
  obtain ⟨C,ρ,N₀,hC,hρ,hG⟩ := havailable (a*ε/2) (by positivity)
  obtain ⟨K,σ,M₀,hK,hσ,hB⟩ := hgain
  let rate := max ρ (σ^a)
  let C' := C+K*(1-σ)⁻¹
  have hrate : rate < 1 := max_lt hρ (radial_pow_rate_lt_one σ hσ ha0)
  have hC' : C' < ⊤ := ENNReal.add_lt_top.mpr
    ⟨hC,ENNReal.mul_lt_top hK (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hσ))⟩
  obtain ⟨L,hL⟩ := exists_nat_gt (max ((M₀:ℝ)/a) (4*p/e))
  refine ⟨C',rate,max N₀ L,hC',hrate,?_⟩
  intro N hN
  have hNN := (le_max_left N₀ L).trans hN
  have hLN := (le_max_right N₀ L).trans hN
  have hLN' : (L:ℝ) ≤ N := by exact_mod_cast hLN
  have hM₀ : (M₀:ℝ) ≤ a*N := by
    have hh := (le_max_left ((M₀:ℝ)/a) (4*p/e)).trans (hL.le.trans hLN')
    exact (div_le_iff₀ ha0).mp hh |>.trans_eq (mul_comm _ _)
  have hpN : p ≤ e*N/4 := by
    have hh := (le_max_right ((M₀:ℝ)/a) (4*p/e)).trans (hL.le.trans hLN')
    have h' := (div_le_iff₀ he).mp hh
    nlinarith
  let m := ⌈a*(N:ℝ)⌉₊
  have hmN : m ≤ N := by
    apply Nat.ceil_le.mpr
    exact (mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
  have ham : a*(N:ℝ) ≤ m := Nat.le_ceil _
  have hmM : M₀ ≤ m := by exact_mod_cast hM₀.trans ham
  have hmb : (m:ℝ) ≤ a*N+1 := by
    exact (Nat.ceil_lt_add_one (mul_nonneg ha0.le (Nat.cast_nonneg _))).le
  have hlarge : p*m ≤ e*N := by
    have h₁ := mul_le_mul_of_nonneg_left hmb hp0
    have h₂ := mul_le_mul_of_nonneg_right hap (Nat.cast_nonneg (α:=ℝ) N)
    nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) N)]
  have hslack : (0:ℝ)*N+p ≤ e*N := by
    nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) N)]
  obtain ⟨G,hGm,hGsub,hGl,hGc⟩ := hG N hNN
  have ht : ∀ j : ℕ, ∃ B : Set X, MeasurableSet B ∧
      (j ∈ Finset.Icc m N → μ B ≤ K*σ^j ∧
        ∀ pin, F (G \ B) pin (radialDepthRadius j) ≤
          ENNReal.ofReal ((radialDepthRadius j)^(q+b))) := by
    intro j
    by_cases hj : j ∈ Finset.Icc m N
    · have hjm := (Finset.mem_Icc.mp hj).1
      have hjN := (Finset.mem_Icc.mp hj).2
      have hAj : a*(N:ℝ) ≤ j := ham.trans (by exact_mod_cast hjm)
      have hbudget : (a*ε/2)*(N:ℝ) ≤ ε*j := by
        have := mul_le_mul_of_nonneg_left hAj hε.le
        nlinarith [mul_nonneg (mul_nonneg ha0.le hε.le) (Nat.cast_nonneg (α:=ℝ) N)]
      obtain ⟨B,hBm,hBl,hBc⟩ := hB j (hmM.trans hjm) G hGsub hGm
        (radialCapEstimate_restrict_depth F G hjN hbudget hGc)
      exact ⟨B,hBm,fun _ => ⟨hBl,hBc⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun h => False.elim (hj h)⟩
  choose B hBm hBlc using ht
  let H := radialAllScaleGood G B m N
  have hH : H ⊆ G := radialAllScaleGood_subset G B m N
  have hHm := radialAllScaleGood_measurable hGm B m N hBm
  have hcut := radialAllScaleGood_loss μ G B m N K σ (fun j hj => (hBlc j hj).1)
  have hdecomp : Γ \ H ⊆ (Γ \ G) ∪ (G \ H) := by
    intro x hx
    by_cases hg : x ∈ G
    · exact Or.inr ⟨hg,hx.2⟩
    · exact Or.inl ⟨hx.1,hg⟩
  have hloss : μ (Γ \ H) ≤ C'*rate^N := by
    calc
      _ ≤ μ (Γ \ G)+μ (G \ H) := (measure_mono hdecomp).trans (measure_union_le _ _)
      _ ≤ C*ρ^N+K*σ^m*(1-σ)⁻¹ := add_le_add hGl hcut
      _ = C*ρ^N+(K*(1-σ)⁻¹)*σ^m := by ring
      _ ≤ C*rate^N+(K*(1-σ)⁻¹)*rate^N := by
        apply add_le_add
        · exact mul_le_mul_left' (pow_le_pow_left' (le_max_left ρ (σ^a)) N) C
        · exact mul_le_mul_left'
            ((radial_pow_ceil_budget σ hσ ha0 N).trans
              (pow_le_pow_left' (le_max_right ρ (σ^a)) N)) _
      _ = _ := by rw [← add_mul]
  refine ⟨H,hHm,hH.trans hGsub,hloss,?_⟩
  apply radial_all_radius_relation F H (hbound H) (hmono H) hmN hp0 hlarge hslack
  intro j hj pin
  have hsub := radialAllScaleGood_avoids G B m N j hj
  have hcap := ((hrel pin (radialDepthRadius j)) hsub).trans ((hBlc j hj).2 pin)
  simp only [zero_mul,Real.rpow_zero,one_mul]
  exact hcap.trans (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge (radialDepthRadius_pos j) (radialDepthRadius_le_one j) hp))

/-- Closedness from the left and strict one-step improvement imply the
claimed endpoint exponent. The one-scale gain remains an explicit input. -/
theorem radialAvailable_endpoint
    (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞) (Γ : Set X)
    (hrel : ∀ p r, Monotone (fun G : Set X => F G p r))
    (hbound : ∀ G p r, F G p r ≤ 1)
    (hmono : ∀ G p, Monotone (F G p))
    {s₀ τ : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hstart : radialAvailable μ F Γ s₀)
    (hgain : ∀ q, s₀ ≤ q → q < τ → ∃ b > 0, ∃ ε > 0,
      radialOneScaleGain μ F Γ q b ε) :
    radialAvailable μ F Γ τ := by
  let A := {q : ℝ | s₀ ≤ q ∧ q ≤ τ ∧ radialAvailable μ F Γ q}
  have hne : A.Nonempty := ⟨s₀,le_rfl,hsτ,hstart⟩
  have hbdd : BddAbove A := ⟨τ,fun _ h => h.2.1⟩
  let z := sSup A
  have hsz : s₀ ≤ z := le_csSup hbdd (show s₀ ∈ A from ⟨le_rfl,hsτ,hstart⟩)
  have hzτ : z ≤ τ := csSup_le hne (fun _ h => h.2.1)
  have hz : radialAvailable μ F Γ z := by
    apply radialAvailable_near
    intro e he
    obtain ⟨q,hq,hq'⟩ := exists_lt_of_lt_csSup hne (show z-e/2 < sSup A by dsimp [z]; linarith)
    exact ⟨q,le_csSup hbdd hq,by linarith,hq.2.2⟩
  by_cases heq : z = τ
  · simpa [heq] using hz
  have hzlt : z < τ := lt_of_le_of_ne hzτ heq
  obtain ⟨b,hb,ε,hε,hg⟩ := hgain z hsz hzlt
  let p := min τ (z+b)
  have hzp : z < p := lt_min hzlt (by linarith)
  have hpa := radialAvailable_step μ F Γ hrel hbound hmono
    (hs₀.trans hsz) hb hε hzp.le (min_le_right _ _) hz hg
  have hpA : p ∈ A := ⟨hsz.trans hzp.le,min_le_left _ _,hpa⟩
  exact False.elim (not_lt_of_ge (le_csSup hbdd hpA) hzp)

end
end Falconer
