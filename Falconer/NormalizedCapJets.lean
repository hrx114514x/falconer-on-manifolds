import Falconer.CapDenominatorJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Set Metric Filter
open scoped ContDiff Topology BigOperators

namespace Falconer

/-- A smooth version of reciprocal on a neighborhood of the fixed positive range. -/
theorem exists_smooth_reciprocal_cutoff {M : ℝ} (hM : 1 ≤ M) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ u ∈ Icc 1 M, g =ᶠ[𝓝 u] fun v => v⁻¹ := by
  let b : ContDiffBump M := ⟨M-3/4, M-1/2, by linarith, by linarith⟩
  let g (v : ℝ) := v⁻¹ * b v
  have hz : ∀ᶠ v : ℝ in 𝓝 0, g v = 0 := by
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with v hv
    have hdist : b.rOut ≤ dist v M := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith : v - M ≤ 0)]
      change M - 1/2 ≤ -(v - M)
      linarith
    simp [g, b.zero_of_le_dist hdist]
  refine ⟨g, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.mul_left, ?_⟩
  · intro v
    by_cases h : v = 0
    · subst v
      exact contDiffAt_const.congr_of_eventuallyEq hz
    · exact (contDiffAt_id.inv h).mul b.contDiff.contDiffAt
  · intro u hu
    have hb : u ∈ ball M b.rIn := by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
      change -(u - M) < M - 3/4
      linarith [hu.1]
    filter_upwards [b.eventuallyEq_one_of_mem_ball hb] with v hv
    simp [g,hv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem compact_scalar_jet_bound {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (j : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ u, ‖iteratedFDeriv ℝ j g u‖ ≤ A := by
  have hc : Continuous (fun u => ‖iteratedFDeriv ℝ j g u‖) :=
    (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  have hk : IsCompact (tsupport (iteratedFDeriv ℝ j g)) := hs.iteratedFDeriv j
  obtain ⟨M,hM⟩ := hk.bddAbove_image hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ tsupport (iteratedFDeriv ℝ j g)
  · exact (hM (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_nmem_tsupport hu, norm_zero]
    exact le_max_right _ _

/-- Uniform jet bounds for a quotient on a fixed positive range of its denominator.
The numerator and denominator may vary with the scale, but the range and jet budgets do not. -/
theorem scaled_quotient_jet_bound (M : ℝ) (hM : 1 ≤ M)
    (A B : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (b D : E → ℝ) (t : ℝ) (_ht : 0 ≤ t) (x : E),
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ D → D x ∈ Icc 1 M →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i b x‖ ≤ A i * t ^ i) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i D x‖ ≤ B i * t ^ i) →
      ‖iteratedFDeriv ℝ n (fun y => b y / D y) x‖ ≤ C * t ^ n := by
  obtain ⟨g, hg, hs, hrec⟩ := exists_smooth_reciprocal_cutoff hM
  choose K hK hKb using compact_scalar_jet_bound hg hs
  let k := ∑ i ∈ Finset.range (n+1), K i
  let d := 1 + ∑ i ∈ Finset.range (n+1), B i
  let R (j : ℕ) : ℝ := (j.factorial : ℝ) * k * d ^ j
  have hk : 0 ≤ k := Finset.sum_nonneg fun i _ => hK i
  have hd : 1 ≤ d := by dsimp [d]; linarith [Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ => hB i)]
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hR (j : ℕ) : 0 ≤ R j := by dsimp [R]; positivity
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A i * R (n-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hR _)), ?_⟩
  intro b D t _ht x hb hD hx hbj hDj
  have hDg : ContDiff ℝ ∞ (g ∘ D) := hg.comp hD
  have hj (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (g ∘ D) x‖ ≤ R j * t ^ j := by
    have h := norm_iteratedFDeriv_comp_le hg hD (n := j) (WithTop.coe_le_coe.mpr le_top) x (C := k) (D := d*t)
      (fun i hi => (hKb i (D x)).trans (Finset.single_le_sum
        (f := K) (fun l _ => hK l) (Finset.mem_range.mpr (by omega))))
      (fun i hi hij => (hDj i (hij.trans hj)).trans (by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg _ht _)
        have hs' : B i ≤ ∑ l ∈ Finset.range (n+1), B l :=
          Finset.single_le_sum (f := B) (fun l _ => hB l) (Finset.mem_range.mpr (by omega))
        exact (show B i ≤ d by dsimp [d]; linarith).trans (le_self_pow₀ hd (by omega))))
    simpa only [R, mul_pow, mul_assoc] using h
  have he : (fun y => b y / D y) =ᶠ[𝓝 x] fun y => b y * (g ∘ D) y := by
    filter_upwards [(hrec _ hx).comp_tendsto hD.continuous.continuousAt] with y hy
    change g (D y) = (D y)⁻¹ at hy
    rw [div_eq_mul_inv, Function.comp_apply, hy]
  have he' := (show (fun y => b y / D y) =ᶠ[𝓝[univ] x]
      fun y => b y * (g ∘ D) y from by simpa only [nhdsWithin_univ] using he)
    |>.iteratedFDerivWithin (𝕜 := ℝ) n
  have heq := he'.self_of_nhdsWithin (mem_univ x)
  simp only [iteratedFDerivWithin_univ] at heq
  rw [heq]
  calc
    _ ≤ _ := norm_iteratedFDeriv_mul_le hb hDg x (WithTop.coe_le_coe.mpr le_top)
    _ ≤ ∑ i ∈ Finset.range (n+1), ((n.choose i : ℝ) * A i * R (n-i)) * t ^ n := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      calc
        _ ≤ (n.choose i : ℝ) * (A i * t ^ i) * (R (n-i) * t ^ (n-i)) := by
          gcongr
          · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA i) (pow_nonneg _ht _))
          · exact hbj i hin
          · exact hj (n-i) (Nat.sub_le _ _)
        _ = _ := by
          have hp : t ^ i * t ^ (n-i) = t ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hin]
          rw [← hp]
          ring
    _ = _ := (Finset.sum_mul _ _ _).symm

open MeasureTheory

/-- Normalized ambient angular cap weights have scale-sharp derivatives on the sphere.
Constants are independent of the scale, centers and the evaluation point. -/
theorem normalizedAngularCap_iteratedFDeriv_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset (sphere (0 : V) 1)) (δ : ℝ) (hδ : 0 < δ),
      (∀ c ∈ S, ∀ d ∈ S, c ≠ d → δ/2 < dist c d) →
      ∀ (c : sphere (0 : V) 1) (x : V),
        (∃ d ∈ S, dist x (d : V) ≤ δ/2) →
        ‖iteratedFDeriv ℝ n
            (fun y => halfCapBump (c : V) hδ y / angularCapDenominator S hδ y) x‖ ≤
          C * (δ⁻¹)^n := by
  choose A hA hAb using (fun j => halfCapBump_derivative_bound (V := V) j)
  choose B hB hBb using (fun j => angularCapDenominator_derivative_bound μ j)
  let M := max 1 (B 0)
  obtain ⟨C,hC,hCb⟩ := scaled_quotient_jet_bound (E := V) M (le_max_left _ _) A B hA hB n
  refine ⟨C,hC,fun S δ hδ hsep c x hx => ?_⟩
  have hlow := angularCapDenominator_one_le S hδ hx
  have hu := hBb 0 S δ hδ hsep x
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_of_nonneg (zero_le_one.trans hlow)] at hu
  exact hCb _ _ (δ⁻¹) (inv_nonneg.mpr hδ.le) x (halfCapBump (c : V) hδ).contDiff
    (angularCapDenominator_contDiff S hδ) ⟨hlow,hu.trans (le_max_right _ _)⟩
    (fun j _ => hAb j (c : V) δ hδ x) (fun j _ => hBb j S δ hδ hsep x)

end Falconer
