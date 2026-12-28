import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Complex.Basic

/-! The phase identity transfers an angular pairing to inverse chart coordinates.
The geometric construction of a chart and its uniform estimates are separate. -/
namespace Falconer
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure Set
open scoped MeasureTheory ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact change to inverse angular coordinates; the amplitude is extended by zero.
The phase identity is needed only inside the coordinate domain. -/
theorem chart_pairing_eq_integral_zeroExtension (μ : Measure E) [IsAddHaarMeasure μ]
    (e : PartialHomeomorph E E) (d : E → E →L[ℝ] E)
    (hd : ∀ x ∈ e.source, HasFDerivAt e (d x) x)
    (a p q : E → ℂ) (hc : Set.EqOn (fun x => p (e x)) q e.source) :
    (∫ x in e.target, p x * a x ∂μ) =
      ∫ x, e.source.indicator (fun x => q x * (|(d x).det| • a (e x))) x ∂μ := by
  rw [integral_indicator e.open_source.measurableSet]
  calc
    (∫ x in e.target, p x * a x ∂μ) =
        ∫ x in e.source, |(d x).det| • (p (e x) * a (e x)) ∂μ :=
      integral_target_eq_integral_abs_det_fderiv_smul μ hd _
    _ = _ := by
      apply setIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      have he : p (e x) = q x := hc hx
      dsimp only
      rw [he]
      exact (mul_smul_comm _ _ _).symm

/-- A smooth function on an open chart extends smoothly by zero if it vanishes
outside a closed set lying inside the chart. This is local even at the boundary. -/
theorem contDiff_zeroExtension_of_closed_subset {s k : Set E} {f : E → ℂ}
    {n : WithTop ℕ∞} (hs : IsOpen s) (hk : IsClosed k) (hks : k ⊆ s)
    (hf : ContDiffOn ℝ n f s) (hzero : ∀ x ∈ s, x ∉ k → f x = 0) :
    ContDiff ℝ n (s.indicator f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ s
  · have hn := hs.mem_nhds hx
    refine (hf.contDiffAt hn).congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    exact Set.indicator_of_mem hy f
  · have hxk : x ∉ k := fun h => hx (hks h)
    have hconst : ContDiffAt ℝ n (fun _ : E => (0 : ℂ)) x := contDiff_const.contDiffAt
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [hk.isOpen_compl.mem_nhds hxk] with y hy
    by_cases hys : y ∈ s
    · rw [Set.indicator_of_mem hys]
      exact hzero y hys hy
    · exact Set.indicator_of_not_mem hys f

/-- The compact localization retains compact support upon extension by zero. -/
theorem hasCompactSupport_zeroExtension {s k : Set E} {f : E → ℂ}
    (hk : IsCompact k) (hzero : ∀ x ∈ s, x ∉ k → f x = 0) :
    HasCompactSupport (s.indicator f) := by
  classical
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  by_contra hxk
  apply hx
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, hzero x hxs hxk]
  · exact Set.indicator_of_not_mem hxs f

/-- In the quadratic chart, a smooth compactly supported amplitude can be
passed directly to the Schwartz stationary phase theorem. -/
noncomputable def schwartzOfContDiffHasCompactSupport (f : E → ℂ)
    (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SchwartzMap E ℂ where
  toFun := f
  smooth' := h
  decay' := by
    intro k n
    let g : E → ℝ := fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
    have hg : Continuous g :=
      (continuous_norm.pow k).mul (h.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).norm
    have hcomp : IsCompact (tsupport (iteratedFDeriv ℝ n f)) :=
      hc.iteratedFDeriv (𝕜 := ℝ) n
    obtain ⟨M, hM⟩ := hcomp.bddAbove_image hg.continuousOn
    refine ⟨max M 0, fun x => ?_⟩
    change g x ≤ _
    by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ n f)
    · exact (hM (mem_image_of_mem g hx)).trans (le_max_left _ _)
    · have hz := image_eq_zero_of_nmem_tsupport hx
      simp [g, hz, le_max_right]

/-- The Jacobian-weighted chart amplitude belongs to the exact function class
needed for flat stationary phase, given smoothness and interior compact support.
The coefficient (including any old chart density) is part of `a`. -/
theorem chart_pairing_eq_schwartz (μ : Measure E) [IsAddHaarMeasure μ]
    (e : PartialHomeomorph E E) (d : E → E →L[ℝ] E)
    (hd : ∀ x ∈ e.source, HasFDerivAt e (d x) x)
    (a p q : E → ℂ) (hc : Set.EqOn (fun x => p (e x)) q e.source)
    {k : Set E} (hk : IsCompact k) (hks : k ⊆ e.source)
    (hsmooth : ContDiffOn ℝ ∞ (fun x => |(d x).det| • a (e x)) e.source)
    (hsupp : ∀ x ∈ e.source, x ∉ k → a (e x) = 0) :
    ∃ A : SchwartzMap E ℂ,
      (∀ x, A x = e.source.indicator (fun y => |(d y).det| • a (e y)) x) ∧
      (∫ x in e.target, p x * a x ∂μ) = ∫ x, A x * q x ∂μ := by
  let g : E → ℂ := fun x => |(d x).det| • a (e x)
  have hzero : ∀ x ∈ e.source, x ∉ k → g x = 0 := by
    intro x hx hxk
    simp [g, hsupp x hx hxk]
  let A := schwartzOfContDiffHasCompactSupport (e.source.indicator g)
    (contDiff_zeroExtension_of_closed_subset e.open_source hk.isClosed hks hsmooth hzero)
    (hasCompactSupport_zeroExtension hk hzero)
  refine ⟨A, fun _ => rfl, ?_⟩
  rw [chart_pairing_eq_integral_zeroExtension μ e d hd a p q hc]
  apply integral_congr_ae
  filter_upwards [] with x
  change e.source.indicator (fun y => q y * g y) x = e.source.indicator g x * q x
  by_cases hx : x ∈ e.source
  · simp only [Set.indicator_of_mem hx]
    exact mul_comm _ _
  · simp only [Set.indicator_of_not_mem hx, zero_mul]

/-- Transporting a symbol through a uniformly controlled inverse chart does not
lose powers of its scale. Fixed bounds on chart derivatives enter separately. -/
theorem norm_chart_comp_iteratedFDerivWithin_le
    {a : E → ℂ} {e : E → E} {s t : Set E} {x : E} {n : ℕ} {N : WithTop ℕ∞}
    (ha : ContDiffOn ℝ N a t) (he : ContDiffOn ℝ N e s) (hn : n ≤ N)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) (hst : MapsTo e s t) (hx : x ∈ s)
    {C A D : ℝ} (hC : 0 ≤ C) (hA : 1 ≤ A)
    (ha' : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i a t (e x)‖ ≤ C * A ^ i)
    (he' : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i e s x‖ ≤ D ^ i) :
    ‖iteratedFDerivWithin ℝ n (a ∘ e) s x‖ ≤ n.factorial * (C * A ^ n) * D ^ n := by
  apply norm_iteratedFDerivWithin_comp_le ha he hn ht hs hst hx _ he'
  intro i hi
  exact (ha' i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hi) hC)

open scoped BigOperators

/-- Applying a chart density with uniformly bounded derivatives preserves the
scale exponent of the transported amplitude, including a Jacobian factor. -/
theorem norm_chart_density_iteratedFDerivWithin_le
    {b : E → ℝ} {a : E → ℂ} {s : Set E} {x : E} {n : ℕ} {N : WithTop ℕ∞}
    (hb : ContDiffOn ℝ N b s) (ha : ContDiffOn ℝ N a s)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hn : n ≤ N)
    {B C A : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hb' : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i b s x‖ ≤ B)
    (ha' : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i a s x‖ ≤ C * A ^ i) :
    ‖iteratedFDerivWithin ℝ n (fun y => b y • a y) s x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B * C) * A ^ n := by
  refine (norm_iteratedFDerivWithin_smul_le hb ha hs hx hn).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : 0 ≤ (n.choose i : ℝ) := by positivity
  calc
    _ ≤ (n.choose i : ℝ) * B * (C * A ^ (n - i)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hb' i hi') hchoose)
        (ha' _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg hchoose hB)
    _ ≤ (n.choose i : ℝ) * B * (C * A ^ n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (Nat.sub_le _ _)) hC)
        (mul_nonneg hchoose hB)
    _ = _ := (mul_assoc _ _ _).symm

end Falconer
