import Falconer.RadialOuterContact
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! The transverse smooth patch estimate in riem/main.md (1) integrated
against the original probability law. We estimate the clipped kernel
directly by expanding dyadic balls, using the positive exponent gap s-t
rather than demanding a finite s-energy at its critical endpoint. -/
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

noncomputable def smoothPatchKernel (r s : ℝ) (x z : X) : ℝ≥0∞ :=
  if dist x z ≤ r then 1 else ENNReal.ofReal ((r/dist x z)^s)

theorem smoothPatchKernel_majorant (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (x z : X) :
    smoothPatchKernel r s x z ≤
      ∑' n : ℕ, (closedBall x (r * 2^(n+1))).indicator
        (fun _ => ENNReal.ofReal ((2:ℝ)^(-s*(n:ℝ)))) z := by
  by_cases hd : dist x z ≤ r
  · apply le_trans _ (ENNReal.le_tsum 0)
    rw [smoothPatchKernel,if_pos hd, indicator_of_mem]
    · simp
    · rw [mem_closedBall,dist_comm]
      norm_num
      linarith
  · have hd' : r < dist x z := lt_of_not_ge hd
    have hdp : 0 < dist x z := hr.trans hd'
    let u := dist x z/r
    have hu : 0 < u := div_pos hdp hr
    have hu1 : 1 < u := (lt_div_iff₀ hr).mpr (by simpa using hd')
    let n := ⌊Real.logb 2 u⌋₊
    have hlog : 0 ≤ Real.logb 2 u :=
      (Real.logb_nonneg (by norm_num) hu1.le)
    have hn : (n:ℝ) ≤ Real.logb 2 u := Nat.floor_le hlog
    have hn' : Real.logb 2 u < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hlo : (2:ℝ)^n ≤ u := by
      rw [← Real.rpow_natCast]
      exact (Real.le_logb_iff_rpow_le (by norm_num : 1 < (2:ℝ)) hu).mp hn
    have hhi : u < (2:ℝ)^(n+1) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num : 1 < (2:ℝ)) hu).mp hn'
    have hz : z ∈ closedBall x (r * (2:ℝ)^(n+1)) := by
      rw [mem_closedBall,dist_comm]
      exact le_of_lt (by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hhi)
    apply le_trans _ (ENNReal.le_tsum n)
    rw [smoothPatchKernel,if_neg hd,indicator_of_mem hz]
    apply ENNReal.ofReal_le_ofReal
    have hbase : r / dist x z ≤ ((2:ℝ)^n)⁻¹ := by
      rw [← one_div]
      apply (div_le_div_iff₀ hdp (by positivity)).mpr
      simpa [mul_comm] using (le_div_iff₀ hr).mp hlo
    calc
      _ ≤ (((2:ℝ)^n)⁻¹)^s :=
        Real.rpow_le_rpow (div_nonneg hr.le hdp.le) hbase hs
      _ = (2:ℝ)^(-s*(n:ℝ)) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
        congr 1; ring

theorem smoothPatchKernel_integral (μ : Measure X) (r s t K : ℝ)
    (hr : 0 < r) (ht : 0 ≤ t) (hst : t < s) (hK : 0 ≤ K)
    (hF : ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal (K*a^t)) (x : X) :
    ∫⁻ z, smoothPatchKernel r s x z ∂μ ≤
      ENNReal.ofReal (K*r^t*(2:ℝ)^t/(1-(2:ℝ)^(t-s))) := by
  have hq : (2:ℝ)^(t-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hst)
  have hq0 : 0 ≤ (2:ℝ)^(t-s) := by positivity
  have hsum : Summable (fun n : ℕ => ((2:ℝ)^(t-s))^n) :=
    summable_geometric_of_lt_one hq0 hq
  calc
    _ ≤ ∫⁻ z, ∑' n : ℕ, (closedBall x (r*2^(n+1))).indicator
      (fun _ => ENNReal.ofReal ((2:ℝ)^(-s*(n:ℝ)))) z ∂μ :=
      lintegral_mono (fun z => smoothPatchKernel_majorant r s hr (ht.trans hst.le) x z)
    _ = ∑' n : ℕ, ENNReal.ofReal ((2:ℝ)^(-s*(n:ℝ))) * μ (closedBall x (r*2^(n+1))) := by
      rw [lintegral_tsum (fun n => (measurable_const.indicator isClosed_closedBall.measurableSet).aemeasurable)]
      simp_rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K*r^t*(2:ℝ)^t) * ENNReal.ofReal (((2:ℝ)^(t-s))^n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      refine (mul_le_mul_left' (hF x _ (by positivity)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)), Nat.cast_add,Nat.cast_one,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      calc
        _ = K*r^t*((2:ℝ)^(-s*(n:ℝ)) * (2:ℝ)^(((n:ℝ)+1)*t)) := by ring
        _ = K*r^t*((2:ℝ)^t * (2:ℝ)^((t-s)*(n:ℝ))) := by
          rw [←Real.rpow_add (by norm_num : 0 < (2:ℝ)), ←Real.rpow_add (by norm_num : 0 < (2:ℝ))]
          congr 2; ring
        _ = _ := by ring
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
        tsum_geometric_of_lt_one hq0 hq,←ENNReal.ofReal_mul (by positivity)]
      congr 1

variable {Y H : Type*} [MeasurableSpace Y] [PseudoMetricSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Equation (1) pays the original cap moment at each fixed first point.
The two-point geometric bound is assumed, not inferred from Frostman. -/
theorem smoothPatch_cap_mean (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Y × X → H) (hπ : Measurable π)
    (r s t K C : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hst : t < s)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hF : ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal (K*a^t))
    (hgeom : ∀ x z, ν {y | dist (π (y,x)) (π (y,z)) ≤ r} ≤
      ENNReal.ofReal C * smoothPatchKernel r s x z)
    (x : X) :
    ∫⁻ y, μ {z | dist (π (y,x)) (π (y,z)) ≤ r} ∂ν ≤
      ENNReal.ofReal (C*K*r^t*(2:ℝ)^t/(1-(2:ℝ)^(t-s))) := by
  let A : Set (Y × X) := {p | dist (π (p.1,x)) (π p) ≤ r}
  have hA : MeasurableSet A :=
    measurableSet_le ((hπ.comp (measurable_fst.prodMk measurable_const)).dist hπ)
      measurable_const
  have hk : Measurable (smoothPatchKernel r s x) :=
    (measurable_const : Measurable (fun _ : X => (1:ℝ≥0∞))).ite
      (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
      ((ENNReal.continuous_ofReal.measurable).comp
        ((measurable_const.div (continuous_const.dist continuous_id).measurable).pow_const _))
  calc
    _ = (ν.prod μ) A := (Measure.prod_apply hA).symm
    _ = ∫⁻ z, ν {y | dist (π (y,x)) (π (y,z)) ≤ r} ∂μ := Measure.prod_apply_symm hA
    _ ≤ ∫⁻ z, ENNReal.ofReal C * smoothPatchKernel r s x z ∂μ := lintegral_mono (hgeom x)
    _ = ENNReal.ofReal C * ∫⁻ z, smoothPatchKernel r s x z ∂μ :=
      lintegral_const_mul _ hk
    _ ≤ _ := by
      refine (mul_le_mul_left' (smoothPatchKernel_integral μ r s t K hr ht hst hK hF x) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC]
      congr 1; ring

/-- The cap deletion at a single radius with the exact manuscript
threshold—before restricting either side, and hence also valid after any
fibre restriction. -/
theorem smoothPatch_cap_deletion (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Y × X → H) (hπ : Measurable π)
    (r s t K C R S σ : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hst : t < s)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hR : 0 < R)
    (hF : ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal (K*a^t))
    (hgeom : ∀ x z, ν {y | dist (π (y,x)) (π (y,z)) ≤ r} ≤
      ENNReal.ofReal C * smoothPatchKernel r s x z) :
    (μ.prod ν) {p | ENNReal.ofReal (R^(σ/2)*r^S) <
        μ {z | dist (π (p.2,p.1)) (π (p.2,z)) ≤ r}} ≤
      ENNReal.ofReal (C*K*(2:ℝ)^t/(1-(2:ℝ)^(t-s))*R^(-σ/2)*r^(t-S)) := by
  let f : X × Y → ℝ≥0∞ :=
    fun p => μ {z | dist (π (p.2,p.1)) (π (p.2,z)) ≤ r}
  have hf := RadialOuterContact.contact_score_measurable μ π hπ r
  have hpos : 0 < R^(σ/2)*r^S := by positivity
  have hq : (2:ℝ)^(t-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hst)
  have hh := RadialOuterContact.original_pair_markov μ ν (Set.univ : Set (X × Y))
    MeasurableSet.univ f hf (T := ENNReal.ofReal (R^(σ/2)*r^S))
    (ε := ENNReal.ofReal (C*K*(2:ℝ)^t/(1-(2:ℝ)^(t-s))*R^(-σ/2)*r^(t-S)))
    (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)) ENNReal.ofReal_ne_top (by
      apply Filter.Eventually.of_forall
      intro x
      simp only [Set.preimage_univ,Measure.restrict_univ]
      refine (smoothPatch_cap_mean μ ν π hπ r s t K C hr ht hst hK hC hF hgeom x).trans_eq ?_
      rw [← ENNReal.ofReal_mul hpos.le, Real.rpow_sub hr]
      have hhR : R^(σ/2) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
      have hhr : r^S ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      congr 1
      rw [show -σ/2 = -(σ/2) by ring, Real.rpow_neg hR.le]
      rw [div_eq_mul_inv (r^t) (r^S)]
      generalize R ^ (σ / 2) = a at *
      generalize r ^ S = b at *
      symm
      calc
        _ = (a*a⁻¹)*(b*b⁻¹)*(C*K*r^t*(2:ℝ)^t/(1-(2:ℝ)^(t-s))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hhR,mul_inv_cancel₀ hhr,one_mul,one_mul])
  simpa [f] using hh

/-- The s-ball law yields the lower t-ball law on the original probability
measure, including radii larger than one. -/
theorem smoothPatch_lower_exponent (μ : Measure X) [IsProbabilityMeasure μ]
    (s t K : ℝ) (ht : 0 ≤ t) (hst : t ≤ s) (hK : 1 ≤ K)
    (hF : ∀ x : X, ∀ a : ℝ, 0 < a → a ≤ 1 →
      μ (closedBall x a) ≤ ENNReal.ofReal (K*a^s)) :
    ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal (K*a^t) := by
  intro x a ha
  by_cases h : a ≤ 1
  · apply (hF x a ha h).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ha h hst) (by linarith))
  · apply (measure_mono (subset_univ _)).trans
    rw [measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (le_of_not_ge h) ht))

/-- Sum the cap deletion cost over every dyadic radius between 1 and a
finest radius. The geometric sum depends only on t-S, not on the number
of scales. -/
theorem smoothPatch_dyadic_union {Z : Type*} [MeasurableSpace Z]
    (m : Measure Z) (A : ℕ → Set Z) (N : ℕ) (L θ : ℝ) (hL : 0 ≤ L) (hθ : 0 < θ)
    (hA : ∀ n ∈ Finset.range N, m (A n) ≤ ENNReal.ofReal (L*((2:ℝ)^(-θ*(n:ℝ))))) :
    m (⋃ n ∈ Finset.range N, A n) ≤ ENNReal.ofReal (L/(1-(2:ℝ)^(-θ))) := by
  have hq : (2:ℝ)^(-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hθ)
  have hq0 : 0 ≤ (2:ℝ)^(-θ) := by positivity
  have hsum : Summable (fun n : ℕ => ((2:ℝ)^(-θ))^n) :=
    summable_geometric_of_lt_one hq0 hq
  calc
    _ ≤ ∑ n ∈ Finset.range N, m (A n) := measure_biUnion_finset_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal L * ENNReal.ofReal (((2:ℝ)^(-θ))^n) := by
      apply Finset.sum_le_sum
      intro n hn
      apply (hA n hn).trans_eq
      rw [← ENNReal.ofReal_mul hL, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal L * ENNReal.ofReal (((2:ℝ)^(-θ))^n) :=
      ENNReal.sum_le_tsum _
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
        tsum_geometric_of_lt_one hq0 hq, ← ENNReal.ofReal_mul hL]
      congr 1

theorem smoothPatch_all_cap_deletion (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Y × X → H) (hπ : Measurable π)
    (s t K C R S σ : ℝ) (ht : 0 ≤ t) (hst : t < s) (hSt : S < t)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hR : 0 < R) (N : ℕ)
    (hF : ∀ x : X, ∀ a : ℝ, 0 < a → a ≤ 1 →
      μ (closedBall x a) ≤ ENNReal.ofReal (K*a^s))
    (hgeom : ∀ n ∈ Finset.range N, ∀ x z,
      ν {y | dist (π (y,x)) (π (y,z)) ≤ (2:ℝ)^(-(n:ℝ))} ≤
      ENNReal.ofReal C * smoothPatchKernel ((2:ℝ)^(-(n:ℝ))) s x z) :
    (μ.prod ν) (⋃ n ∈ Finset.range N,
      {p | ENNReal.ofReal (R^(σ/2)*((2:ℝ)^(-(n:ℝ)))^S) <
        μ {z | dist (π (p.2,p.1)) (π (p.2,z)) ≤ (2:ℝ)^(-(n:ℝ))}}) ≤
      ENNReal.ofReal ((C*K*(2:ℝ)^t/(1-(2:ℝ)^(t-s))*R^(-σ/2)) /
        (1-(2:ℝ)^(-(t-S)))) := by
  have hq : (2:ℝ)^(t-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hst)
  have hq' : 0 < 1-(2:ℝ)^(t-s) := sub_pos.mpr hq
  apply smoothPatch_dyadic_union _ _ N _ (t-S)
    (by positivity) (sub_pos.mpr hSt)
  intro n hn
  have hr : 0 < (2:ℝ)^(-(n:ℝ)) := by positivity
  refine (smoothPatch_cap_deletion μ ν π hπ _ s t K C R S σ hr ht hst
    (by linarith) hC hR (smoothPatch_lower_exponent μ s t K ht hst.le hK hF)
    (hgeom n hn)).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  congr 2
  ring

end Falconer
