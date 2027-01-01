import Falconer.RadialBootstrapClosure

/-! Finite-resolution bootstrap on a decreasing family of actual coarse
relations. At depth N the same relation is tested at every earlier depth
j, since Γ_N ⊆ Γ_j. A fixed limiting relation is not substituted for the
finite-rectangle approximation needed in the analytic transfer. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {X P : Type*} [MeasurableSpace X]

def radialAvailableFamily (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞)
    (Γ : ℕ → Set X) (q : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (C ρ : ℝ≥0∞) (N₀ : ℕ),
    C < ⊤ ∧ ρ < 1 ∧ ∀ N ≥ N₀, ∃ G : Set X,
      MeasurableSet G ∧ G ⊆ Γ N ∧ μ (Γ N \ G) ≤ C*ρ^N ∧
      radialCapEstimate F G q e N

/-- This input is precisely the one-scale gain on the original relation.
A plate hypothesis, when needed, is part of proving this input (and is
hereditary under thinning the original relation). -/
def radialOneScaleFamilyGain (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞)
    (Γ : ℕ → Set X) (q b ε : ℝ) : Prop :=
  ∃ (C ρ : ℝ≥0∞) (N₀ : ℕ), C < ⊤ ∧ ρ < 1 ∧
    ∀ N ≥ N₀, ∀ G ⊆ Γ N, MeasurableSet G →
      radialCapEstimate F G q ε N →
      ∃ B : Set X, MeasurableSet B ∧ μ B ≤ C*ρ^N ∧
        ∀ p, F (G \ B) p (radialDepthRadius N) ≤
          ENNReal.ofReal ((radialDepthRadius N)^(q+b))


theorem radialAvailableFamily_near (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞)
    (Γ : ℕ → Set X) (q : ℝ)
    (h : ∀ e > (0:ℝ), ∃ p : ℝ, p ≤ q ∧ q-p ≤ e/2 ∧ radialAvailableFamily μ F Γ p) :
    radialAvailableFamily μ F Γ q := by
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


theorem radialAvailableFamily_step
    (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞) (Γ : ℕ → Set X)
    (hΓanti : Antitone Γ)
    (hrel : ∀ p r, Monotone (fun G : Set X => F G p r))
    (hbound : ∀ G p r, F G p r ≤ 1)
    (hmono : ∀ G p, Monotone (F G p))
    {q b ε p : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (hε : 0 < ε)
    (hqp : q ≤ p) (hp : p ≤ q+b)
    (havailable : radialAvailableFamily μ F Γ q)
    (hgain : radialOneScaleFamilyGain μ F Γ q b ε) :
    radialAvailableFamily μ F Γ p := by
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
      obtain ⟨B,hBm,hBl,hBc⟩ := hB j (hmM.trans hjm) G (hGsub.trans (hΓanti hjN)) hGm
        (radialCapEstimate_restrict_depth F G hjN hbudget hGc)
      exact ⟨B,hBm,fun _ => ⟨hBl,hBc⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun h => False.elim (hj h)⟩
  choose B hBm hBlc using ht
  let H := radialAllScaleGood G B m N
  have hH : H ⊆ G := radialAllScaleGood_subset G B m N
  have hHm := radialAllScaleGood_measurable hGm B m N hBm
  have hcut := radialAllScaleGood_loss μ G B m N K σ (fun j hj => (hBlc j hj).1)
  have hdecomp : Γ N \ H ⊆ (Γ N \ G) ∪ (G \ H) := by
    intro x hx
    by_cases hg : x ∈ G
    · exact Or.inr ⟨hg,hx.2⟩
    · exact Or.inl ⟨hx.1,hg⟩
  have hloss : μ (Γ N \ H) ≤ C'*rate^N := by
    calc
      _ ≤ μ (Γ N \ G)+μ (G \ H) := (measure_mono hdecomp).trans (measure_union_le _ _)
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


theorem radialAvailableFamily_endpoint
    (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞) (Γ : ℕ → Set X)
    (hΓanti : Antitone Γ)
    (hrel : ∀ p r, Monotone (fun G : Set X => F G p r))
    (hbound : ∀ G p r, F G p r ≤ 1)
    (hmono : ∀ G p, Monotone (F G p))
    {s₀ τ : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hstart : radialAvailableFamily μ F Γ s₀)
    (hgain : ∀ q, s₀ ≤ q → q < τ → ∃ b > 0, ∃ ε > 0,
      radialOneScaleFamilyGain μ F Γ q b ε) :
    radialAvailableFamily μ F Γ τ := by
  let A := {q : ℝ | s₀ ≤ q ∧ q ≤ τ ∧ radialAvailableFamily μ F Γ q}
  have hne : A.Nonempty := ⟨s₀,le_rfl,hsτ,hstart⟩
  have hbdd : BddAbove A := ⟨τ,fun _ h => h.2.1⟩
  let z := sSup A
  have hsz : s₀ ≤ z := le_csSup hbdd (show s₀ ∈ A from ⟨le_rfl,hsτ,hstart⟩)
  have hzτ : z ≤ τ := csSup_le hne (fun _ h => h.2.1)
  have hz : radialAvailableFamily μ F Γ z := by
    apply radialAvailableFamily_near
    intro e he
    obtain ⟨q,hq,hq'⟩ := exists_lt_of_lt_csSup hne (show z-e/2 < sSup A by dsimp [z]; linarith)
    exact ⟨q,le_csSup hbdd hq,by linarith,hq.2.2⟩
  by_cases heq : z = τ
  · simpa [heq] using hz
  have hzlt : z < τ := lt_of_le_of_ne hzτ heq
  obtain ⟨b,hb,ε,hε,hg⟩ := hgain z hsz hzlt
  let p := min τ (z+b)
  have hzp : z < p := lt_min hzlt (by linarith)
  have hpa := radialAvailableFamily_step μ F Γ hΓanti hrel hbound hmono
    (hs₀.trans hsz) hb hε hzp.le (min_le_right _ _) hz hg
  have hpA : p ∈ A := ⟨hsz.trans hzp.le,min_le_left _ _,hpa⟩
  exact False.elim (not_lt_of_ge (le_csSup hbdd hpA) hzp)


end
end Falconer
