import Falconer.RemoteAngularBox
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The graph rejection estimate uses a signed coordinate chosen at the
cell centers. It is kept fixed throughout the entire box. In particular,
only positive-order derivative bounds enter for the slope divided by τ. -/

open Filter Set MeasureTheory
open scoped Topology ContDiff Interval

namespace Falconer

/-- A fixed coordinate keeps its sign under the sum of the center and cap
perturbations, with half the original threshold left as a margin. -/
theorem graph_signed_slope_floor {g₀ g₁ g sign c τ E₁ E₂ : ℝ}
    (h₁ : |g₁ - g₀| ≤ E₁) (h₂ : |g - g₁| ≤ E₂)
    (hs : sign = 1 ∨ sign = -1)
    (hcenter : 2 * c * τ ≤ sign * g₀) (hbudget : E₁ + E₂ ≤ c * τ) :
    c * τ ≤ sign * g := by
  have h := (abs_add (g - g₁) (g₁ - g₀)).trans (add_le_add h₂ h₁)
  rw [sub_add_sub_cancel] at h
  rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] at * <;>
    linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- Allow either orientation on a rejected angular box. The unnormalized
signed slope has a floor cτ and its positive-order jets have budget τQᵢWⁱ.
Neither the signed slope nor the normalized slope needs an upper bound. -/
theorem signedGraphBox_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {c : ℝ} (hc : 0 < c) (A Q : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b r τ W sign : ℝ}, a ≤ b → r ≠ 0 → 0 < τ → 0 ≤ W →
      (sign = 1 ∨ sign = -1) →
      ∀ (P g : X → ℝ → ℝ) (f : X → ℝ → ℂ),
        IntegrableOn
          (fun p : X × ℝ => Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2)
          (s ×ˢ Ioc a b) (μ.prod volume) →
        (∀ᵐ z ∂(μ.restrict s),
          ContinuousOn (P z) [[a,b]] ∧ ContDiff ℝ ∞ (g z) ∧ ContDiff ℝ ∞ (f z) ∧
          (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (P z) (sign * g z x) x) ∧
          (∀ x ∈ [[a,b]], c * τ ≤ g z x) ∧ f z =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧
          f z =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
          (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i (f z) x‖ ≤ A i * W^i) ∧
          (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J →
            ‖iteratedFDeriv ℝ i (g z) x‖ ≤ τ * (Q i * W^i))) →
        ‖∫ p in s ×ˢ Ioc a b,
            Complex.exp (((r : ℂ)*Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2 ∂(μ.prod volume)‖ ≤
          μ.real s * (|b-a| * C * (W / (|r| * τ))^J) := by
  obtain ⟨C, hC, hbox⟩ := rejectedAngularBox_decay μ hs hc A Q hA hQ J
  refine ⟨C, hC, ?_⟩
  intro a b r τ W sign hab hr hτ hW hsign P g f hi hall
  have hsquare : sign * sign = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hsign0 : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  have habs : |sign * r| = |r| := by rcases hsign with rfl | rfl <;> simp
  let G (z : X) (t : ℝ) := sign * P z t
  let q (z : X) (t : ℝ) := τ⁻¹ • g z t
  have heq : (fun p : X × ℝ =>
      Complex.exp ((((sign * r : ℝ) : ℂ) * Complex.I) * (G p.1 p.2 : ℂ)) * f p.1 p.2) =
      (fun p : X × ℝ =>
      Complex.exp (((r : ℂ) * Complex.I) * (P p.1 p.2 : ℂ)) * f p.1 p.2) := by
    funext p
    change Complex.exp (_ * ((sign * P p.1 p.2 : ℝ) : ℂ)) * _ = _
    rw [remote_signed_phase_mul _ _ _ hsign]
  have h := hbox (τ := τ) (W := W) hab (mul_ne_zero hsign0 hr) hτ hW
    G q f (by rw [heq]; exact hi) ?_
  · simpa only [heq, habs] using h
  · filter_upwards [hall] with z hz
    rcases hz with ⟨hP,hg,hf,hd,hpos,ha,hb,haJ,hqJ⟩
    refine ⟨continuousOn_const.mul hP, hg.const_smul τ⁻¹,hf,?_,?_,ha,hb,haJ,?_⟩
    · intro x hx
      have hh := (hd x hx).const_mul sign
      simpa [G, q, smul_eq_mul, ← mul_assoc, hsquare, hτ.ne'] using hh
    · intro x hx
      change c ≤ τ⁻¹ * g z x
      rw [inv_mul_eq_div, le_div_iff₀ hτ]
      exact hpos x hx
    · intro x hx i hip hiJ
      change ‖iteratedFDeriv ℝ i (τ⁻¹ • g z) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      calc
        _ ≤ ‖τ⁻¹‖ * ‖iteratedFDeriv ℝ i (g z) x‖ := norm_smul_le _ _
        _ ≤ τ⁻¹ * (τ * (Q i * W^i)) := by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
          exact mul_le_mul_of_nonneg_left (hqJ x hx i hip hiJ) (inv_nonneg.mpr hτ.le)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]


/-- A failed center covector norm test selects one signed orthonormal
coordinate. The finite dimensional factor here uses the weaker cardinality
bound, which suffices since the dimension is fixed. -/
theorem exists_graph_signed_axis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L : E →L[ℝ] ℝ) {τ : ℝ} (hτ : 0 < τ) (hfail : τ < ‖L‖) :
    ∃ i sign : _, (sign = (1 : ℝ) ∨ sign = -1) ∧
      τ / ((Fintype.card ι : ℝ) + 1) < sign * L (b i) := by
  classical
  let d : ℝ := (Fintype.card ι : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < τ / d := div_pos hτ hd
  suffices h : ∃ i, τ / d < |L (b i)| by
    obtain ⟨i, hi⟩ := h
    by_cases hs : 0 ≤ L (b i)
    · exact ⟨i, 1, Or.inl rfl, by simpa [abs_of_nonneg hs] using hi⟩
    · exact ⟨i, -1, Or.inr rfl, by simpa [abs_of_neg (lt_of_not_ge hs)] using hi⟩
  by_contra! hn
  apply not_lt_of_ge _ hfail
  apply L.opNorm_le_bound hτ.le
  intro x
  have hx (i : ι) : |b.repr x i| ≤ ‖x‖ := by
    rw [b.repr_apply_apply]
    simpa [b.orthonormal.norm_eq_one i] using abs_real_inner_le_norm (b i) x
  have hsum : L x = ∑ i, b.repr x i * L (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp [map_sum, smul_eq_mul]
  rw [Real.norm_eq_abs, hsum]
  calc
    |∑ i, b.repr x i * L (b i)| ≤ ∑ i, |b.repr x i * L (b i)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (Finset.univ : Finset ι) (fun i => b.repr x i * L (b i)))
    _ ≤ ∑ _i : ι, ‖x‖ * (τ / d) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hn i) (abs_nonneg _) (norm_nonneg _)
    _ ≤ τ * ‖x‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hb : (Fintype.card ι : ℝ) ≤ d := by dsimp [d]; linarith
      calc
        (Fintype.card ι : ℝ) * (‖x‖ * (τ / d)) ≤ d * (‖x‖ * (τ / d)) :=
          mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg _) ht.le)
        _ = τ * ‖x‖ := by field_simp; ring


/-- Above order zero the linear same-parent factor fits the power budget
at every order, with only one factor of the chosen large scale. -/
theorem graph_positive_jet_budget {M H d τ W : ℝ} {j : ℕ}
    (hM : M ≤ H * d) (hH : 0 ≤ H) (hτ : 0 < τ)
    (hW : 1 ≤ W) (hd : d / τ ≤ W) (hj : 0 < j) :
    M ≤ τ * (H * W^j) := by
  have hd' := (div_le_iff₀ hτ).mp hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hw' : W ≤ W^(k+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans hW) (one_le_pow₀ hW)
  calc
    M ≤ H * d := hM
    _ ≤ H * (W * τ) := mul_le_mul_of_nonneg_left hd' hH
    _ ≤ H * (W^(k+1) * τ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' hτ.le) hH
    _ = τ * (H * W^(k+1)) := by ring

end Falconer
