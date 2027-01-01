import Falconer.PiecewiseCalibration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Radial calibration across the singular base point. A distance-like
nonnegative radial potential need not be differentiable at its zero set.
The last or first zero of the potential along an actual path reduces the
comparison to a smooth interval, without differentiating at the pin. -/
open Set MeasureTheory
open scoped InnerProductSpace Interval BigOperators
namespace Falconer

theorem radial_potential_increment_le {a b : ℝ} (hab : a ≤ b)
    (f df speed : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hfn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hs : ContinuousOn speed (Icc a b)) (hsn : ∀ t ∈ Icc a b, 0 ≤ speed t)
    (hd : ∀ t ∈ Ioo a b, f t ≠ 0 → HasDerivAt f (df t) t)
    (hb : ∀ t ∈ Ioo a b, f t ≠ 0 → |df t| ≤ speed t) :
    |f b - f a| ≤ ∫ t in a..b, speed t := by
  let K := (Icc a b) ∩ f ⁻¹' {0}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hint : IntervalIntegrable speed volume a b :=
    (uIcc_of_le hab ▸ hs).intervalIntegrable
  have hi : IntegrableOn speed (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint
  have hnonneg : 0 ≤ ∫ t in a..b, speed t :=
    intervalIntegral.integral_nonneg hab hsn
  have hsub (c d : ℝ) (hca : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
      (hz : ∀ t ∈ Ioo c d, f t ≠ 0) :
      |f d - f c| ≤ ∫ t in c..d, speed t := by
    have hcont := hf.mono (Icc_subset_Icc hca hdb)
    have hi' := hi.mono_set (Icc_subset_Icc hca hdb)
    have hb' t (ht : t ∈ Ioo c d) :=
      hb t ⟨hca.trans_lt ht.1, ht.2.trans_le hdb⟩ (hz t ht)
    have hd' t (ht : t ∈ Ioo c d) :=
      hd t ⟨hca.trans_lt ht.1, ht.2.trans_le hdb⟩ (hz t ht)
    apply abs_le.mpr
    constructor
    · have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hcd
        hcont.neg (fun t ht => (hd' t ht).neg.hasDerivWithinAt (s := Ioi t))
        hi' (fun t ht => (abs_le.mp (hb' t ht)).1 |> neg_le.mp)
      linarith
    · exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hcd
        hcont (fun t ht => (hd' t ht).hasDerivWithinAt (s := Ioi t))
        hi' (fun t ht => (abs_le.mp (hb' t ht)).2)
  by_cases hn : K.Nonempty
  · obtain ⟨c,hc⟩ := hK.exists_isGreatest hn
    obtain ⟨d,hds⟩ := hK.exists_isLeast hn
    have hcf : f c = 0 := hc.1.2
    have hdf : f d = 0 := hds.1.2
    have hc' : c ∈ Icc a b := hc.1.1
    have hd'' : d ∈ Icc a b := hds.1.1
    have hz1 t (ht : t ∈ Ioo c b) : f t ≠ 0 := by
      intro hz
      have hmem : t ∈ K := ⟨⟨hc'.1.trans ht.1.le,ht.2.le⟩,hz⟩
      exact (not_le_of_gt ht.1) (hc.2 hmem)
    have hz2 t (ht : t ∈ Ioo a d) : f t ≠ 0 := by
      intro hz
      have hmem : t ∈ K := ⟨⟨ht.1.le,ht.2.le.trans hd''.2⟩,hz⟩
      exact (not_le_of_gt ht.2) (hds.2 hmem)
    have h1 := hsub c b hc'.1 hc'.2 le_rfl hz1
    have h2 := hsub a d le_rfl hd''.1 hd''.2 hz2
    rw [hcf, sub_zero, abs_of_nonneg (hfn b ⟨hab,le_rfl⟩)] at h1
    rw [hdf, zero_sub, abs_neg, abs_of_nonneg (hfn a ⟨le_rfl,hab⟩)] at h2
    have h1' := h1.trans (intervalIntegral.integral_mono_interval hc'.1 hc'.2 le_rfl
      ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hsn t (Ioc_subset_Icc_self ht))) hint)
    have h2' := h2.trans (intervalIntegral.integral_mono_interval le_rfl hd''.1 hd''.2
      ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hsn t (Ioc_subset_Icc_self ht))) hint)
    exact abs_le.mpr ⟨by linarith [hfn b ⟨hab,le_rfl⟩], by linarith [hfn a ⟨le_rfl,hab⟩]⟩
  · apply hsub a b le_rfl hab le_rfl
    intro t ht hz
    exact hn ⟨t,⟨Ioo_subset_Icc_self ht,hz⟩⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual smooth coordinate paths satisfy the radial calibration even if
they revisit the pin. The radial potential need only be continuous at
zero; its unit-covector law is used strictly away from the zero set. -/
theorem coordinateRadialPotential_path_lower
    {D : Set E} {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G D) (hφc : ContinuousOn φ D)
    (hφn : ∀ x ∈ D, 0 ≤ φ x)
    (hφ : ∀ x ∈ D, φ x ≠ 0 → HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hpos : ∀ x ∈ D, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ D, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ D, φ x ≠ 0 → ⟪G x (T x),T x⟫_ℝ = 1)
    {a b : ℝ} (hab : a ≤ b) {γ v : ℝ → E}
    (hmap : MapsTo γ (Icc a b) D) (hγ : ContinuousOn γ (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) :
    |φ (γ b) - φ (γ a)| ≤ ∫ t in a..b, coordinateMetricSpeed G (γ t) (v t) := by
  apply radial_potential_increment_le hab (φ ∘ γ)
    (fun t => ⟪G (γ t) (T (γ t)),v t⟫_ℝ)
    (fun t => coordinateMetricSpeed G (γ t) (v t))
    (hφc.comp hγ hmap) (fun t ht => hφn _ (hmap ht))
    (((hG.comp hγ hmap).clm_apply hv).inner hv).sqrt
    (fun _ _ => Real.sqrt_nonneg _)
  · intro t ht hn
    simpa only [Function.comp_apply] using
      (hφ _ (hmap (Ioo_subset_Icc_self ht)) hn).comp_hasDerivAt t (hd t ht)
  · intro t ht hn
    have hmem := hmap (Ioo_subset_Icc_self ht)
    have hh := metric_inner_abs_le (G (γ t)) (hpos _ hmem) (hsym _ hmem) (T (γ t)) (v t)
    simpa [coordinateMetricSpeed,hunit _ hmem hn] using hh

/-- Exact sum of actual coordinate piece lengths controls the increment
of a radial potential even across singularities at piece joins or inside
a piece. -/
theorem CoordinatePieces.radialPotential_le_sum {n : ℕ} {p : ℕ → E}
    (P : CoordinatePieces n p) {D : Set E} {G : E → E →L[ℝ] E}
    {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G D) (hφc : ContinuousOn φ D)
    (hφn : ∀ x ∈ D, 0 ≤ φ x)
    (hφ : ∀ x ∈ D, φ x ≠ 0 → HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hpos : ∀ x ∈ D, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ D, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ D, φ x ≠ 0 → ⟪G x (T x),T x⟫_ℝ = 1)
    (hmap : ∀ i < n, MapsTo (P.γ i) (Icc (P.a i) (P.b i)) D) :
    |φ (p n) - φ (p 0)| ≤ ∑ i ∈ Finset.range n,
      ∫ t in P.a i..P.b i, coordinateMetricSpeed G (P.γ i t) (P.v i t) := by
  simpa only [one_mul,Real.norm_eq_abs] using
    (piecewise_norm_increment_le (φ ∘ p) (fun i => ∫ t in P.a i..P.b i,
      coordinateMetricSpeed G (P.γ i t) (P.v i t)) (m := 1) zero_le_one n
      (by
        intro i hi
        simpa only [Function.comp_apply,one_mul,Real.norm_eq_abs,P.left i hi,P.right i hi] using
          coordinateRadialPotential_path_lower hG hφc hφn hφ hpos hsym hunit
            (P.ordered i hi) (hmap i hi) (P.continuous i hi) (P.velocity i hi) (P.deriv i hi)))

end Falconer
