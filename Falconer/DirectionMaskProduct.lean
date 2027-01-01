import Mathlib.Analysis.Calculus.ContDiff.Bounds

open scoped ContDiff BigOperators Topology
open Set Filter
namespace Falconer

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq I]

/-- Finite mask products pay the sum of derivative scales rather than an
exponential in the number of factors. Factors may have independently
normalized amplitude constants. -/
theorem maskProduct_sumScale (s : Finset I) (f : I → E → ℝ)
    (A D : I → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (hA : ∀ i ∈ s, 0 ≤ A i) (hD : ∀ i ∈ s, 0 ≤ D i)
    (x : E) (n : ℕ)
    (hjet : ∀ i ∈ s, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ A i * D i ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ i ∈ s, f i y) x‖ ≤
      (∏ i ∈ s, A i) * (∑ i ∈ s, D i)^n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
      cases n with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ n => simp [iteratedFDeriv_succ_const]
  | @insert a s ha ih =>
      have ha' : a ∈ insert a s := Finset.mem_insert_self _ _
      have Hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have HA : ∀ i ∈ s, 0 ≤ A i := fun i hi => hA i (Finset.mem_insert_of_mem hi)
      have HD : ∀ i ∈ s, 0 ≤ D i := fun i hi => hD i (Finset.mem_insert_of_mem hi)
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      refine (norm_iteratedFDeriv_mul_le (hf a ha') (contDiff_prod Hf) x
        (n := n) (WithTop.coe_le_coe.mpr le_top)).trans ?_
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
      have h₁ := hjet a ha' j hj'
      have h₂ := ih Hf HA HD (n-j) (fun i hi k hk =>
        hjet i (Finset.mem_insert_of_mem hi) k (hk.trans (Nat.sub_le _ _)))
      calc
        _ ≤ (n.choose j : ℝ) * (A a * D a ^ j) *
            ((∏ i ∈ s, A i) * (∑ i ∈ s, D i)^(n-j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) h₂
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA a ha') (pow_nonneg (hD a ha') _)))
        _ = _ := by ring

/-- Absorb the fixed-order constants only when a derivative is taken.
Order-zero mask values cost at most one. -/
theorem maskJet_absorbPositiveOrder (C W : ℝ) (hC : 1 ≤ C) (hW : 0 ≤ W)
    (u : ℝ) (j : ℕ) (h0 : j = 0 → u ≤ 1)
    (hpos : 0 < j → u ≤ C * W^j) :
    u ≤ (C*W)^j := by
  by_cases h : j = 0
  · simpa [h] using h0 h
  · rw [mul_pow]
    exact (hpos (Nat.pos_of_ne_zero h)).trans
      (mul_le_mul_of_nonneg_right (show C ≤ C^j by
        simpa only [pow_one] using pow_le_pow_right₀ hC (Nat.pos_of_ne_zero h)) (pow_nonneg hW _))

/-- A polynomial count of masks is enough: at fixed derivative order the
count enters only as the corresponding power. -/
theorem maskProduct_polynomialCount (s : Finset I) (f : I → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    {C W : ℝ} (hC : 1 ≤ C) (hW : 0 ≤ W) (x : E) (n : ℕ)
    (h0 : ∀ i ∈ s, ‖f i x‖ ≤ 1)
    (hpos : ∀ i ∈ s, ∀ j ≤ n, 0 < j →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * W^j) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ i ∈ s, f i y) x‖ ≤
      ((s.card : ℝ) * C * W)^n := by
  have H := maskProduct_sumScale s f (fun _ => 1) (fun _ => C*W)
    hf (by simp) (fun _ _ => mul_nonneg (zero_le_one.trans hC) hW) x n
    (fun i hi j hj => by
      rw [one_mul]
      apply maskJet_absorbPositiveOrder C W hC hW _ j
      · intro h; subst j; simpa only [norm_iteratedFDeriv_zero] using h0 i hi
      · exact hpos i hi j hj)
  simpa only [Finset.prod_const_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc] using H

/-- A finite mask product vanishes to all derivative orders off any of
its closed factor supports. This does not require smoothness of the
support set or of the factor away from the point. -/
theorem maskProduct_jet_zero_of_outside (s : Finset I) (f : I → E → ℝ)
    (a : I) (ha : a ∈ s) {K : Set E} (hK : IsClosed K)
    (hsupp : ∀ y ∉ K, f a y = 0) (x : E) (hx : x ∉ K) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => ∏ i ∈ s, f i y) x = 0 := by
  have he : (fun y => ∏ i ∈ s, f i y) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact Finset.prod_eq_zero ha (hsupp y hy)
  have he' : (fun y => ∏ i ∈ s, f i y) =ᶠ[𝓝[univ] x] (fun _ => (0:ℝ)) := by
    simpa only [nhdsWithin_univ] using he
  rw [← iteratedFDerivWithin_univ, he'.iteratedFDerivWithin_eq (he.self_of_nhds) n,
    iteratedFDerivWithin_univ, iteratedFDeriv_zero_fun, Pi.zero_apply]

/-- A fixed set of previously differentiated and normalized factors
costs only its own cardinality in the amplitude. All further
differentiations pay at most the total derivative order. -/
theorem maskProduct_preDifferentiated (s t : Finset I) (f : I → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    {C W : ℝ} (hC : 1 ≤ C) (hW : 0 ≤ W) (x : E) (n : ℕ)
    (ht : t ⊆ s)
    (hclean : ∀ i ∈ s, i ∉ t → ‖f i x‖ ≤ 1)
    (hdirty : ∀ i ∈ t, ‖f i x‖ ≤ C)
    (hpos : ∀ i ∈ s, ∀ j ≤ n, 0 < j →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * W^j) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ i ∈ s, f i y) x‖ ≤
      C^t.card * ((s.card : ℝ) * C * W)^n := by
  let A := fun i : I => if i ∈ t then C else 1
  have hA (i : I) : 1 ≤ A i := by
    by_cases hi : i ∈ t <;> simp [A,hi,hC]
  have H := maskProduct_sumScale s f A (fun _ => C*W) hf
    (fun i _ => zero_le_one.trans (hA i))
    (fun _ _ => mul_nonneg (zero_le_one.trans hC) hW) x n
    (fun i hi j hj => by
      by_cases hz : j = 0
      · subst j; rw [pow_zero, mul_one,norm_iteratedFDeriv_zero]
        by_cases hit : i ∈ t
        · simpa [A, hit] using hdirty i hit
        · simpa [A, hit] using hclean i hi hit
      · have h := maskJet_absorbPositiveOrder C W hC hW
            ‖iteratedFDeriv ℝ j (f i) x‖ j (fun h => (hz h).elim)
            (hpos i hi j hj)
        exact h.trans (le_mul_of_one_le_left (pow_nonneg (mul_nonneg
          (zero_le_one.trans hC) hW) _) (hA i)))
  have hs : s.filter (· ∈ t) = t := by
    ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨ht h,h⟩⟩
  have hprod : ∏ i ∈ s, A i = C^t.card := by
    rw [show (∏ i ∈ s, A i) = ∏ i ∈ s.filter (· ∈ t), C by
      rw [Finset.prod_filter], hs, Finset.prod_const]
  rw [hprod] at H
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using H

/-- Frozen angular directional derivatives in an affine chart. -/
noncomputable def maskDerivativeWord : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v::w, f => fun x => fderiv ℝ (maskDerivativeWord w f) x v

theorem maskDerivativeWord_smooth (w : List E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (maskDerivativeWord w f) := by
  induction w with
  | nil => exact hf
  | cons v w ih =>
      exact ((contDiff_infty_iff_fderiv.mp ih).2.clm_apply contDiff_const)

theorem maskDerivativeWord_jet (w : List E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hw : ∀ v ∈ w, ‖v‖ ≤ 1)
    (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (maskDerivativeWord w f) x‖ ≤
      ‖iteratedFDeriv ℝ (n+w.length) f x‖ := by
  induction w generalizing n with
  | nil => simp [maskDerivativeWord]
  | cons v w ih =>
      have H : ContDiff ℝ ∞ (maskDerivativeWord w f) :=
        maskDerivativeWord_smooth w f hf
      change ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ (maskDerivativeWord w f) y v) x‖ ≤ _
      refine (norm_iteratedFDeriv_clm_apply_const
        (contDiff_infty_iff_fderiv.mp H).2.contDiffAt
        (WithTop.coe_le_coe.mpr le_top)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      calc
        _ ≤ 1 * ‖iteratedFDeriv ℝ (n+1) (maskDerivativeWord w f) x‖ :=
          mul_le_mul_of_nonneg_right (hw v (by simp)) (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul, List.length_cons]
          have he : n+1+w.length = n+(w.length+1) := by omega
          rw [← he]
          exact ih (fun u hu => hw u (by simp [hu])) (n+1)

/-- Dividing by just the scale of an already applied word preserves the
fixed-order jet constants, with no reciprocal amplitude factor. -/
theorem normalizedMaskWord_jet (w : List E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hw : ∀ v ∈ w, ‖v‖ ≤ 1)
    (x : E) (n : ℕ) {C D : ℝ} (hD : 0 < D)
    (hjet : ‖iteratedFDeriv ℝ (n+w.length) f x‖ ≤ C * D^(n+w.length)) :
    ‖iteratedFDeriv ℝ n (fun y => (D^w.length)⁻¹ • maskDerivativeWord w f y) x‖ ≤
      C * D^n := by
  rw [iteratedFDeriv_const_smul_apply' ((maskDerivativeWord_smooth w f hf).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top))]
  refine (norm_smul_le ((D^w.length)⁻¹) (iteratedFDeriv ℝ n (maskDerivativeWord w f) x)).trans ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hD.le _))]
  refine (mul_le_mul_of_nonneg_left ((maskDerivativeWord_jet w f hf hw x n).trans hjet)
    (inv_nonneg.mpr (pow_nonneg hD.le _))).trans_eq ?_
  rw [pow_add]
  have hp : D ^ w.length ≠ 0 := pow_ne_zero _ hD.ne'
  field_simp
  ring

end Falconer
