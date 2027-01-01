import Falconer.Descent

/-! Numerical accounting for a finite paid descent path. Distinguish
low-frequency steps (only the common subpower loss) from costly steps;
the terminal cost and normalized arbitrary-order remainder are kept
separate. This is not the assertion that all six transitions exist. -/
open scoped BigOperators
namespace Falconer
noncomputable section

/-- Pay one actual transition in base R rather than logarithmic units. -/
theorem compensate_paid_rpow_transition
    {R parent child parentA childA parentV childV cost loss err : ℝ}
    (hR : 1 ≤ R) (hchild : 0 ≤ child)
    (htransition : parent ≤ R^(-2*(childA-parentA)+cost+loss)*child+err)
    (hpay : cost ≤ childV-parentV) :
    R^(parentV-2*parentA)*parent ≤
    R^loss*(R^(childV-2*childA)*child)+R^(parentV-2*parentA)*err := by
  have hRp : 0 < R := by linarith
  calc
    _ ≤ R^(parentV-2*parentA)*(R^(-2*(childA-parentA)+cost+loss)*child+err) :=
      mul_le_mul_of_nonneg_left htransition (by positivity)
    _ = R^(parentV-2*childA+cost+loss)*child + R^(parentV-2*parentA)*err := by
      rw [mul_add,← mul_assoc,← Real.rpow_add hRp]
      congr 2
      ring
    _ ≤ R^(loss+(childV-2*childA))*child + R^(parentV-2*parentA)*err := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hchild
    _ = _ := by rw [Real.rpow_add hRp,mul_assoc]

/-- A finite nonuniform sequence of loss exponents telescopes into
the sum of the actual losses; the accumulated uniform error is
bounded by the same product. -/
theorem iterate_paid_rpow_losses
    (F loss : ℕ → ℝ) {R err : ℝ} (hR : 1 ≤ R) (herr : 0 ≤ err)
    (hloss : ∀ j, 0 ≤ loss j)
    (hstep : ∀ j, F j ≤ R^(loss j)*F (j+1)+err) (n : ℕ) :
    F 0 ≤ R^(∑ j ∈ Finset.range n, loss j)*(F n+(n:ℝ)*err) := by
  have hRp : 0 < R := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    let L := ∑ j ∈ Finset.range n, loss j
    have hmul : 1 ≤ R^(loss n) := Real.one_le_rpow hR (hloss n)
    have hne : 0 ≤ (n:ℝ)*err+err := by positivity
    have he' : err+(n:ℝ)*err ≤ R^(loss n)*(((n:ℝ)+1)*err) := by
      calc
        _ = ((n:ℝ)+1)*err := by ring
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hmul
    refine ih.trans ?_
    change R^L*(F n+(n:ℝ)*err) ≤ _
    calc
      _ ≤ R^L*(R^(loss n)*F (n+1)+err+(n:ℝ)*err) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (hstep n) _) (by positivity)
      _ ≤ R^L*(R^(loss n)*F (n+1)+R^(loss n)*(((n:ℝ)+1)*err)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = _ := by
        rw [Finset.sum_range_succ,Real.rpow_add hRp]
        push_cast
        ring

/-- The expensive loss is charged only to non-low steps. The common
subpower loss is charged to all steps; no per-low sigma loss is
introduced. -/
theorem descent_sum_loss_count (low : ℕ → Prop) [DecidablePred low]
    (loss : ℕ → ℝ) (n : ℕ) {common expensive : ℝ}
    (hc : 0 ≤ common) (he : 0 ≤ expensive)
    (hlo : ∀ j < n, low j → loss j ≤ common)
    (hhi : ∀ j < n, ¬low j → loss j ≤ common+expensive) :
    (∑ j ∈ Finset.range n, loss j) ≤
      (n:ℝ)*common + (((Finset.range n).filter (fun j => ¬low j)).card:ℝ)*expensive := by
  have H : (∑ j ∈ Finset.range n, loss j) ≤ ∑ j ∈ Finset.range n,
      (common + (if low j then 0 else expensive)) := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : low j
    · simpa [h] using hlo j (Finset.mem_range.mp hj) h
    · simpa [h] using hhi j (Finset.mem_range.mp hj) h
  refine H.trans_eq ?_
  rw [Finset.sum_add_distrib]
  have heq : (∑ j ∈ Finset.range n, if low j then 0 else expensive) =
      ∑ j ∈ (Finset.range n).filter (fun j => ¬low j), expensive := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : low j <;> simp [h]
  rw [heq]
  simp [nsmul_eq_mul]

/-- A finite descent path with the actual two different loss budgets.
The count of non-low transitions is a separate combinatorial premise;
this conclusion does not replace it with the full depth N. -/
theorem descent_terminal_bound
    (F loss : ℕ → ℝ) (low : ℕ → Prop) [DecidablePred low]
    (n maxNonLow : ℕ) {R common expensive terminal err : ℝ}
    (hR : 1 ≤ R) (herr : 0 ≤ err) (hc : 0 ≤ common) (he : 0 ≤ expensive)
    (hloss : ∀ j, 0 ≤ loss j)
    (hlo : ∀ j < n, low j → loss j ≤ common)
    (hhi : ∀ j < n, ¬low j → loss j ≤ common+expensive)
    (hcount : ((Finset.range n).filter (fun j => ¬low j)).card ≤ maxNonLow)
    (hstep : ∀ j, F j ≤ R^(loss j)*F (j+1)+err)
    (hFn : 0 ≤ F n) (hterminal : F n ≤ terminal) :
    F 0 ≤ R^((n:ℝ)*common+(maxNonLow:ℝ)*expensive)*(terminal+(n:ℝ)*err) := by
  have H := iterate_paid_rpow_losses F loss hR herr hloss hstep n
  have hL := descent_sum_loss_count low loss n hc he hlo hhi
  have hL' : ∑ j ∈ Finset.range n, loss j ≤ (n:ℝ)*common+(maxNonLow:ℝ)*expensive := by
    refine hL.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) he) _)
  exact H.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hR hL')
    (add_le_add_right hterminal _) (by positivity) (by positivity))

/-- The exact far-step normalization, preserving the original
geodesic distances. The scalar factor equals the manuscript's
2^d(v-a) 2^{-(d-1)(v-b)} 2^{-(v-b)} R^{-2I(a,b)}. -/
theorem far_transition_normalization {R : ℝ} (hR : 0 < R)
    (d v a b I A loss : ℝ)
    (hA : A = I-d*(b-a)/2) :
    R^(d*(v-a)) * R^(-(d-1)*(v-b)) * R^(-(v-b)) *
      R^(-4*I+2*I+loss) = R^(-2*A+loss) := by
  rw [← Real.rpow_add hR,← Real.rpow_add hR,← Real.rpow_add hR]
  congr 1
  rw [hA]
  ring

/-- Pair the two profile-based angular estimates after taking their
geometric mean. Exactly the two A_c terms cancel, leaving the
minimum of the two endpoint costs and the two interval potentials. -/
theorem outer_profile_recombination {R A₁ A₂ V₁ V₂ k l₀ l₁ l₂ : ℝ}
    (hR : 0 < R) :
    R^(-A₁-A₂+k+l₀) * Real.sqrt
      (R^(2*A₁-V₁+l₁)*R^(2*A₂-V₂+l₂)) =
      R^(k-(V₁+V₂)/2+l₀+(l₁+l₂)/2) := by
  rw [← Real.rpow_add hR,Real.sqrt_eq_rpow,← Real.rpow_mul hR.le,← Real.rpow_add hR]
  congr 1
  ring

theorem outer_profile_beta_gain {R A₁ A₂ V₁ V₂ k l₀ l₁ l₂ β e : ℝ}
    (hR : 1 ≤ R) (hV₁ : 2*β-e ≤ V₁) (hV₂ : 2*β-e ≤ V₂)
    (hk : k ≤ β+e) :
    R^(-A₁-A₂+k+l₀) * Real.sqrt
      (R^(2*A₁-V₁+l₁)*R^(2*A₂-V₂+l₂)) ≤
      R^(-β+2*e+l₀+(l₁+l₂)/2) := by
  rw [outer_profile_recombination (by linarith : 0 < R)]
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)

end
end Falconer
