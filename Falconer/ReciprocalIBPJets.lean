import Falconer.NormalizedCapJets

open Set Metric Filter
open scoped ContDiff Topology

namespace Falconer

/-- A smooth reciprocal that agrees with the true reciprocal locally across
the entire positive half-line above the lower cutoff. -/
theorem exists_smooth_reciprocal_halfline (c : ℝ) (hc : 0 < c) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ u, c ≤ u → g =ᶠ[𝓝 u] fun v => v⁻¹ := by
  let b : ContDiffBump (0 : ℝ) := ⟨c/4,c/2,by linarith,by linarith⟩
  let g (v : ℝ) := (1-b v) * v⁻¹
  have hz : g =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)] with v hv
    change b v = 1 at hv
    simp [g,hv]
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq hz
    · exact (contDiffAt_const.sub b.contDiff.contDiffAt).mul (contDiffAt_id.inv hx)
  · intro u hu
    filter_upwards [lt_mem_nhds (show c/2 < u by linarith)] with v hv
    have hdist : b.rOut ≤ dist v 0 := by
      rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < v)]
      change c/2 ≤ v
      linarith
    simp [g,b.zero_of_le_dist hdist]

/-- Positive-order phase jets suffice; this estimate does not require an
upper bound for the phase derivative itself. -/
theorem scaled_reciprocal_jet_bound (c : ℝ) (hc : 0 < c)
    (B : ℕ → ℝ) (_hB : ∀ i, 0 ≤ B i) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (q : ℝ → ℝ) (W : ℝ), 0 ≤ W → ∀ x : ℝ,
      ContDiff ℝ ∞ q → c ≤ q x →
      (∀ i, 0 < i → i ≤ n → ‖iteratedFDeriv ℝ i q x‖ ≤ B i * W^i) →
      ‖iteratedFDeriv ℝ n (fun y => (q y)⁻¹) x‖ ≤ C * W^n := by
  let Dbudget (i : ℕ) := max 1 (c⁻¹ * B i)
  obtain ⟨C,hC,hC'⟩ :=
    scaled_quotient_jet_bound (E := ℝ) 1 le_rfl (fun _ => c⁻¹) Dbudget
      (fun _ => inv_nonneg.mpr hc.le) (fun _ => zero_le_one.trans (le_max_left _ _)) n
  refine ⟨C,hC,?_⟩
  intro q W hW x hq hx hjet
  have hp : 0 < q x := hc.trans_le hx
  have hi : (q x)⁻¹ ≤ c⁻¹ := (inv_le_inv₀ hp hc).mpr hx
  let L : ℝ →L[ℝ] ℝ := (q x)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let D := L ∘ q
  have hD : ContDiff ℝ ∞ D := L.contDiff.comp hq
  have hDx : D x = 1 := by
    change (q x)⁻¹ * q x = 1
    exact inv_mul_cancel₀ hp.ne'
  have hL : ‖L‖ ≤ c⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
    intro y
    change |(q x)⁻¹ * y| ≤ c⁻¹ * |y|
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have hDjet (i : ℕ) (hin : i ≤ n) : ‖iteratedFDeriv ℝ i D x‖ ≤ Dbudget i * W^i := by
    cases i with
    | zero => rw [pow_zero,mul_one,norm_iteratedFDeriv_zero,hDx,norm_one]; exact le_max_left _ _
    | succ i =>
      change ‖iteratedFDeriv ℝ (i+1) (L ∘ q) x‖ ≤ _
      rw [L.iteratedFDeriv_comp_left hq.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
      calc
        _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (i+1) q x‖ := L.norm_compContinuousMultilinearMap_le _
        _ ≤ c⁻¹ * (B (i+1) * W^(i+1)) :=
          mul_le_mul hL (hjet _ (Nat.succ_pos _) hin) (norm_nonneg _) (inv_nonneg.mpr hc.le)
        _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hW _)
  have hconst (i : ℕ) (_ : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun _ : ℝ => (q x)⁻¹) x‖ ≤ c⁻¹ * W^i := by
    cases i with
    | zero => simpa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] using hi
    | succ i => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity
  have H := hC' (fun _ => (q x)⁻¹) D W hW x contDiff_const hD
    (by simp [hDx]) hconst hDjet
  have he : (fun y => (q x)⁻¹ / D y) = fun y => (q y)⁻¹ := by
    funext y
    change (q x)⁻¹ / ((q x)⁻¹ * q y) = (q y)⁻¹
    rw [div_mul_eq_div_div,div_self (inv_ne_zero hp.ne'),one_div]
  rwa [he] at H

theorem exists_scaled_reciprocal_extension (c : ℝ) (hc : 0 < c)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (q : ℝ → ℝ) (W : ℝ), 0 ≤ W → ContDiff ℝ ∞ q →
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, c ≤ q x →
        f x = (q x)⁻¹ ∧ ∀ n,
          (∀ i, 0 < i → i ≤ n → ‖iteratedFDeriv ℝ i q x‖ ≤ B i * W^i) →
          ‖iteratedFDeriv ℝ n f x‖ ≤ C n * W^n := by
  choose C hC hCb using scaled_reciprocal_jet_bound c hc B hB
  obtain ⟨g,hg,hgb⟩ := exists_smooth_reciprocal_halfline c hc
  refine ⟨C,hC,fun q W hW hq => ⟨g ∘ q,hg.comp hq,?_⟩⟩
  intro x hx
  have he : g ∘ q =ᶠ[𝓝 x] fun y => (q y)⁻¹ :=
    (hgb _ hx).comp_tendsto hq.continuous.continuousAt
  have hv : x ∈ {y | (g ∘ q) y = (q y)⁻¹} := mem_of_mem_nhds he
  refine ⟨hv,fun n hn => ?_⟩
  have he' := (show g ∘ q =ᶠ[𝓝[univ] x] fun y => (q y)⁻¹ from
     by simpa only [nhdsWithin_univ] using he).iteratedFDerivWithin (𝕜 := ℝ) n
  have heq := he'.self_of_nhdsWithin (mem_univ x)
  simp only [iteratedFDerivWithin_univ] at heq
  rw [heq]
  exact hCb n q W hW x hq hx hn

end Falconer
