import Falconer.IntrinsicChartSpeed
import Falconer.ChartPiecewiseCalibration
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Global piecewise smooth competitors with intrinsic tangent lengths.
No chart containment is required of the continuation after first exit. -/
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace BigOperators
namespace Falconer

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]

structure IntrinsicPiecewisePath (Q : M → E → ℝ) (x y : M) where
  n : ℕ
  positive : 0 < n
  cut : ℕ → ℝ
  ordered : Monotone cut
  startTime : cut 0 = 0
  endTime : cut n = 1
  path : ℝ → M
  start : path 0 = x
  finish : path 1 = y
  continuous : ContinuousOn path (Icc 0 1)
  piece : ℕ → ℝ → M
  agrees : ∀ i < n, ∀ t ∈ Icc (cut i) (cut (i+1)), piece i t = path t
  smooth : ∀ i < n, ∀ t ∈ Icc (cut i) (cut (i+1)),
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (piece i) t
  integrable : ∀ i < n, IntervalIntegrable (fun t ↦ Real.sqrt
    (Q (piece i t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (piece i) t (1 : ℝ)))) volume (cut i) (cut (i+1))

noncomputable def IntrinsicPiecewisePath.speed {Q : M → E → ℝ} {x y : M}
    (P : IntrinsicPiecewisePath Q x y) (i : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (Q (P.piece i t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (P.piece i) t (1 : ℝ)))

noncomputable def IntrinsicPiecewisePath.length {Q : M → E → ℝ} {x y : M}
    (P : IntrinsicPiecewisePath Q x y) : ℝ :=
  ∑ i ∈ Finset.range P.n, ∫ t in P.cut i..P.cut (i+1), P.speed i t

theorem chartAt_curve_smooth_deriv {z : M} {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ t)
    (hz : γ t ∈ (chartAt E z).source) :
    HasDerivAt (chartAt E z ∘ γ) (deriv (chartAt E z ∘ γ) t) t ∧
    ContinuousAt (deriv (chartAt E z ∘ γ)) t := by
  have h : ContDiffAt ℝ 1 (chartAt E z ∘ γ) t := by
    have hh := (contMDiffAt_extChartAt' (I := 𝓘(ℝ,E)) (n := 1) hz).comp t hγ
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hh.contDiffAt
  refine ⟨h.differentiableAt le_rfl |>.hasDerivAt, ?_⟩
  have hh := (h.fderiv_right (m := 0) (by simp)).continuousAt
  have hhh : ContinuousAt (fun s : ℝ ↦ fderiv ℝ (chartAt E z ∘ γ) s (1:ℝ)) t :=
    (ContinuousLinearMap.apply ℝ E (1:ℝ)).continuous.continuousAt.comp hh
  simpa only [fderiv_deriv] using hhh

/-- An arbitrary chart-contained prefix of a global competitor can be
read as coordinate pieces, with cost dominated by its full intrinsic
length. A cut at the exit point is permitted even at repeated breakpoints. -/
theorem IntrinsicPiecewisePath.chart_prefix {Q : M → E → ℝ} {x y z : M}
    (P : IntrinsicPiecewisePath Q x y) {R c : ℝ}
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    (hc : c ∈ Icc (0:ℝ) 1)
    (hpre : MapsTo P.path (Icc 0 c) ((chartAt E z).symm '' closedBall (0:E) R))
    {G : E → E →L[ℝ] E} {scale : ℝ} (hs : 0 ≤ scale)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ (n : ℕ) (p : ℕ → E) (C : CoordinatePieces n p),
      p 0 = chartAt E z (P.path 0) ∧ p n = chartAt E z (P.path c) ∧
      (∀ i < n, MapsTo (C.γ i) (Icc (C.a i) (C.b i)) (closedBall (0:E) R)) ∧
      (∑ i ∈ Finset.range n, ∫ t in C.a i..C.b i,
        coordinateMetricSpeed G (C.γ i t) (C.v i t)) ≤ scale * P.length := by
  obtain ⟨k,hk,hkc⟩ := exists_piece_index_of_mem_breakpoint_interval P.cut P.positive
    (by rwa [P.startTime,P.endTime] : c ∈ Icc (P.cut 0) (P.cut P.n))
  let d : ℕ → ℝ := fun i ↦ if i = k then c else P.cut (i+1)
  let p : ℕ → E := fun i ↦ chartAt E z (P.path (if i = k+1 then c else P.cut i))
  let γ : ℕ → ℝ → E := fun i ↦ chartAt E z ∘ P.piece i
  have hi (i : ℕ) (h : i < k+1) : i < P.n := by omega
  have ha (i : ℕ) (h : i < k+1) : P.cut i ≤ d i := by
    by_cases he : i = k
    · subst i; simpa [d] using hkc.1
    · simpa [d,he] using P.ordered (Nat.le_succ i)
  have hb (i : ℕ) (h : i < k+1) : d i ≤ P.cut (i+1) := by
    by_cases he : i = k
    · subst i; simpa [d] using hkc.2
    · simp [d,he]
  have ht (i : ℕ) (h : i < k+1) {t : ℝ} (ht : t ∈ Icc (P.cut i) (d i)) :
      t ∈ Icc 0 c := by
    constructor
    · have h0 : 0 ≤ P.cut i := by
        rw [← P.startTime]
        exact P.ordered (Nat.zero_le i)
      exact h0.trans ht.1
    · by_cases he : i = k
      · simpa [d,he] using ht.2
      · have hdc : d i ≤ c := by
          simpa [d,he] using (P.ordered (show i+1 ≤ k by omega)).trans hkc.1
        exact ht.2.trans hdc
  have hcell (i : ℕ) (h : i < k+1) {t : ℝ} (ht : t ∈ Icc (P.cut i) (d i)) :
      t ∈ Icc (P.cut i) (P.cut (i+1)) := ⟨ht.1,ht.2.trans (hb i h)⟩
  have hcoord (i : ℕ) (h : i < k+1) {t : ℝ} (hmem : t ∈ Icc (P.cut i) (d i)) :
      γ i t ∈ closedBall (0:E) R ∧ P.piece i t ∈ (chartAt E z).source := by
    obtain ⟨u,hu,he⟩ := hpre (ht i h hmem)
    have hag := P.agrees i (hi i h) t (hcell i h hmem)
    have he' : (chartAt E z).symm u = P.piece i t := he.trans hag.symm
    exact ⟨by change chartAt E z (P.piece i t) ∈ _; rw [← he',(chartAt E z).right_inv (hR hu)]; exact hu,
      he' ▸ (chartAt E z).map_target (hR hu)⟩
  let C : CoordinatePieces (k+1) p :=
    { a := P.cut
      b := d
      γ := γ
      v := fun i ↦ deriv (γ i)
      ordered := ha
      left := by
        intro i hi'
        have hne : i ≠ k+1 := by omega
        simp only [p,γ,Function.comp_apply,if_neg hne]
        rw [P.agrees i (hi i hi') _ ⟨le_rfl,P.ordered (Nat.le_succ i)⟩]
      right := by
        intro i hi'
        have he : d i = (if i+1 = k+1 then c else P.cut (i+1)) := by
          by_cases h : i = k
          · subst i; simp [d]
          · have h' : i+1 ≠ k+1 := by omega
            simp [d,h,h']
        dsimp only [γ,p,Function.comp_apply]
        rw [P.agrees i (hi i hi') _ ⟨ha i hi',hb i hi'⟩, he]
      continuous := fun i h t ht ↦
        (chartAt_curve_smooth_deriv (P.smooth i (hi i h) t (hcell i h ht))
          (hcoord i h ht).2).1.continuousAt.continuousWithinAt
      velocity := fun i h t ht ↦
        (chartAt_curve_smooth_deriv (P.smooth i (hi i h) t (hcell i h ht))
          (hcoord i h ht).2).2.continuousWithinAt
      deriv := fun i h t ht ↦
        (chartAt_curve_smooth_deriv (P.smooth i (hi i h) t (hcell i h (Ioo_subset_Icc_self ht)))
          (hcoord i h (Ioo_subset_Icc_self ht)).2).1 }
  refine ⟨k+1,p,C,by simp [p,P.startTime],by simp [p],fun i h t ht ↦ (hcoord i h ht).1,?_⟩
  have heq (i : ℕ) (h : i < k+1) :
      (∫ t in P.cut i..d i, coordinateMetricSpeed G (γ i t) (deriv (γ i) t)) =
      scale * ∫ t in P.cut i..d i, P.speed i t := by
    have hchart (t : ℝ) : extChartAt 𝓘(ℝ,E) z (P.piece i t) = γ i t := by
      simp [extChartAt_coe, γ, modelWithCornersSelf_coe, Function.comp_apply]
    have hfun : extChartAt 𝓘(ℝ,E) z ∘ P.piece i = γ i := funext hchart
    have hm (t : ℝ) (ht : t ∈ Ioo (P.cut i) (d i)) :=
      hcoord i h (Ioo_subset_Icc_self ht)
    have h' := extChartAt_piece_length_eq_scaled_intrinsic (ha i h)
      (fun t ht ↦ (P.smooth i (hi i h) t (hcell i h (Ioo_subset_Icc_self ht))).mdifferentiableAt le_rfl)
      (fun t ht ↦ by rw [extChartAt_source]; exact (hm t ht).2)
      G Q hs (v := deriv (γ i))
      (fun t ht ↦ hfun.symm ▸ (chartAt_curve_smooth_deriv
        (P.smooth i (hi i h) t (hcell i h (Ioo_subset_Icc_self ht))) (hm t ht).2).1)
      (fun t ht v ↦ by
        rw [hchart]; have hh := hpull _ (hm t ht).1 v
        change _ = _ at hh
        rw [show (chartAt E z).symm (γ i t) = P.piece i t from
          (chartAt E z).left_inv (hm t ht).2] at hh
        exact hh)
    simpa only [hchart,IntrinsicPiecewisePath.speed] using h'
  change (∑ i ∈ Finset.range (k+1), ∫ t in P.cut i..d i,
    coordinateMetricSpeed G (γ i t) (deriv (γ i) t)) ≤ scale * P.length
  rw [Finset.sum_congr rfl (fun i hi' ↦ heq i (Finset.mem_range.mp hi')), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hs
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), ∫ t in P.cut i..P.cut (i+1), P.speed i t := by
      apply Finset.sum_le_sum
      intro i hi'
      have h := Finset.mem_range.mp hi'
      apply intervalIntegral.integral_mono_interval le_rfl (ha i h) (hb i h) _ (P.integrable i (hi i h))
      exact Filter.Eventually.of_forall fun t ↦ Real.sqrt_nonneg _
    _ ≤ P.length := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro i hi' _
      exact intervalIntegral.integral_nonneg (P.ordered (Nat.le_succ i)) (fun _ _ ↦ Real.sqrt_nonneg _)

/-- The coordinate calibrated gap bounds the scaled intrinsic length of
every global piecewise smooth competitor, including paths which reenter
the chart after first exit. -/
theorem IntrinsicPiecewisePath.phase_bound {Q : M → E → ℝ} {x y z : M}
    (P : IntrinsicPiecewisePath Q x y)
    {R r m scale : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hT : ContinuousOn T (closedBall (0:E) R))
    (hφ : ∀ u ∈ closedBall (0:E) R, HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall (0:E) R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall (0:E) R, ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hx : x ∈ (chartAt E z).symm '' ball (0:E) R)
    (hxr : ‖chartAt E z x‖ ≤ r)
    (hmargin : |φ (chartAt E z y) - φ (chartAt E z x)| ≤ m*(R-r)) :
    |φ (chartAt E z y) - φ (chartAt E z x)| ≤ scale * P.length := by
  have hmar : |φ (chartAt E z (P.path 1)) - φ (chartAt E z (P.path 0))| ≤ m*(R-r) := by
    simpa only [P.start,P.finish] using hmargin
  have hh := chart_phase_le_of_piecewise_prefix (chartAt E z) hm hR hG hT hφ hp hsy hu hlow
    zero_le_one P.continuous (P.start.symm ▸ hx) (P.start.symm ▸ hxr) hmar
    (fun c hc hpre ↦ P.chart_prefix hR hc hpre hs hpull)
  simpa only [P.start,P.finish] using hh

/-- A smooth coordinate path inside the chart lifts to an actual
one-piece global competitor, with exact intrinsic length conversion. -/
theorem lift_smooth_coordinate_path {Q : M → E → ℝ} {z : M}
    {R scale : ℝ} (hs : 0 < scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} (hG : ContinuousOn G (closedBall (0:E) R))
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {γ : ℝ → E} (hmap : MapsTo γ (Icc 0 1) (closedBall (0:E) R))
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t) :
    ∃ P : IntrinsicPiecewisePath Q ((chartAt E z).symm (γ 0)) ((chartAt E z).symm (γ 1)),
      scale * P.length = ∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t) := by
  let f : ℝ → M := (chartAt E z).symm ∘ γ
  have htarget (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hR (hmap ht)
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 f t := by
    have he := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := 1) (x := z)).contMDiffAt
      ((chartAt E z).open_target.mem_nhds (htarget t ht))
    exact he.comp t (hγ t ht).contMDiffAt
  have hsource (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (chartAt E z).map_target (htarget t ht)
  have hcoords (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      extChartAt 𝓘(ℝ,E) z (f t) = γ t := by
    simpa [extChartAt_coe,modelWithCornersSelf_coe,f,Function.comp_apply] using
      (chartAt E z).right_inv (htarget t ht)
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      deriv (extChartAt 𝓘(ℝ,E) z ∘ f) t = deriv γ t := by
    have hnear : ∀ᶠ s in nhds t, γ s ∈ (chartAt E z).target :=
      (hγ t ht).continuousAt ((chartAt E z).open_target.mem_nhds (htarget t ht))
    have he : (extChartAt 𝓘(ℝ,E) z ∘ f) =ᶠ[nhds t] γ := by
      filter_upwards [hnear] with s hs'
      simpa [extChartAt_coe,modelWithCornersSelf_coe,f,Function.comp_apply] using
        (chartAt E z).right_inv hs'
    exact ((hγ t ht).differentiableAt le_rfl |>.hasDerivAt.congr_of_eventuallyEq he).deriv
  let speed : ℝ → ℝ := fun t ↦ Real.sqrt (Q (f t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f t (1:ℝ)))
  have hspeed (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      coordinateMetricSpeed G (γ t) (deriv γ t) = scale * speed t := by
    have h := extChartAt_speed_eq_scaled_intrinsic
      ((hf t ht).mdifferentiableAt le_rfl)
      (by rw [extChartAt_source]; exact hsource t ht)
      G Q hs.le (fun v ↦ by rw [hcoords t ht]; exact hpull _ (hmap ht) v)
    simpa only [hcoords t ht,hder t ht,speed] using h
  have hv : ContinuousOn (deriv γ) (Icc (0:ℝ) 1) := by
    intro t ht
    have hh := ((hγ t ht).fderiv_right (m := 0) (by simp)).continuousAt
    have hhh : ContinuousAt (fun s : ℝ ↦ fderiv ℝ γ s (1:ℝ)) t :=
      (ContinuousLinearMap.apply ℝ E (1:ℝ)).continuous.continuousAt.comp hh
    exact (by simpa only [fderiv_deriv] using hhh : ContinuousAt (deriv γ) t).continuousWithinAt
  have hcont : ContinuousOn γ (Icc (0:ℝ) 1) := fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  have hcs : ContinuousOn (fun t ↦ coordinateMetricSpeed G (γ t) (deriv γ t)) (Icc (0:ℝ) 1) :=
    (((hG.comp hcont hmap).clm_apply hv).inner hv).sqrt
  have hsi : ContinuousOn speed (Icc (0:ℝ) 1) := by
    apply (continuousOn_const.mul hcs : ContinuousOn (fun t ↦ scale⁻¹ * coordinateMetricSpeed G (γ t) (deriv γ t)) (Icc 0 1)).congr
    intro t ht
    change speed t = scale⁻¹ * coordinateMetricSpeed G (γ t) (deriv γ t)
    rw [hspeed t ht,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  have hint : IntervalIntegrable speed volume 0 1 :=
    (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one) ▸ hsi).intervalIntegrable
  let P : IntrinsicPiecewisePath Q ((chartAt E z).symm (γ 0)) ((chartAt E z).symm (γ 1)) :=
    { n := 1
      positive := by omega
      cut := fun i ↦ if i = 0 then 0 else 1
      ordered := by
        intro i j hij
        by_cases h : i = 0
        · by_cases hj : j = 0 <;> simp [h,hj]
        · have hj : j ≠ 0 := by omega
          simp [h,hj]
      startTime := by simp
      endTime := by simp
      path := f
      start := rfl
      finish := rfl
      continuous := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
      piece := fun _ ↦ f
      agrees := by simp
      smooth := by
        intro i hi t ht
        have he : i = 0 := by omega
        exact hf t (by simpa [he] using ht)
      integrable := by
        intro i hi
        have he : i = 0 := by omega
        simpa [he,speed] using hint }
  refine ⟨P,?_⟩
  have hlen : P.length = ∫ t in (0:ℝ)..1, speed t := by
    simp [IntrinsicPiecewisePath.length,P,IntrinsicPiecewisePath.speed,speed]
  rw [hlen,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact (hspeed t ht).symm

/-- The calibrated gap is the infimum over global piecewise-smooth
intrinsic lengths (with the common chart scale). The upper bound uses
one genuinely lifted coordinate curve, not an abstract cost witness. -/
theorem intrinsic_scaled_length_infimum_eq_phase
    {Q : M → E → ℝ} {z : M} {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hT : ContinuousOn T (closedBall (0:E) R))
    (hφ : ∀ u ∈ closedBall (0:E) R, HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall (0:E) R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall (0:E) R, ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {γ : ℝ → E} (hmap : MapsTo γ (Icc 0 1) (closedBall (0:E) R))
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hstart : γ 0 ∈ ball (0:E) R) (hsmall : ‖γ 0‖ ≤ r)
    (hmargin : |φ (γ 1) - φ (γ 0)| ≤ m*(R-r))
    (hcost : (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) =
      |φ (γ 1) - φ (γ 0)|) :
    sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (γ 0))
      ((chartAt E z).symm (γ 1)) ↦ scale * P.length) '' univ) =
      |φ (γ 1) - φ (γ 0)| := by
  obtain ⟨P,hP⟩ := lift_smooth_coordinate_path hs hR hG hpull hmap hγ
  apply phase_path_cost_infimum _ (φ (γ 1) - φ (γ 0)) _ P (hP.trans hcost)
  intro path
  have h0 := (chartAt E z).right_inv (hR (hmap (by simp : (0:ℝ) ∈ Icc 0 1)))
  have h1 := (chartAt E z).right_inv (hR (hmap (by simp : (1:ℝ) ∈ Icc 0 1)))
  have h0' : (chartAt E z).symm (γ 0) ∈ (chartAt E z).symm '' ball (0:E) R :=
    ⟨γ 0,hstart,rfl⟩
  have hh := path.phase_bound hm hs.le hR hG hT hφ hp hsy hu hlow hpull h0'
    (by simpa only [h0] using hsmall) (by simpa only [h0,h1] using hmargin)
  simpa only [h0,h1] using hh

/-- In particular the exact cost assumption of the preceding theorem is
automatic for a smooth signed unit-speed ray contained in the chart ball,
with either order of endpoints and also coincident endpoints. -/
theorem intrinsic_scaled_length_infimum_eq_signed_ray
    {Q : M → E → ℝ} {z : M} {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hT : ContinuousOn T (closedBall (0:E) R))
    (hφ : ∀ u ∈ closedBall (0:E) R, HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall (0:E) R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall (0:E) R, ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {c V : ℝ → E} {a b : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I)
    (hflow : ∀ t ∈ I, c t ∈ closedBall (0:E) R ∧
      ContDiffAt ℝ 1 c t ∧ HasDerivAt c (V t) t ∧ ⟪G (c t) (V t),V t⟫_ℝ = 1)
    (hstart : c a ∈ ball (0:E) R) (hsmall : ‖c a‖ ≤ r)
    (hmargin : |b-a| ≤ m*(R-r)) (hφa : φ (c a) = a) (hφb : φ (c b) = b) :
    sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (c a))
      ((chartAt E z).symm (c b)) ↦ scale * P.length) '' univ) = |b-a| := by
  let α : ℝ → ℝ := fun s ↦ a + s*(b-a)
  let γ := c ∘ α
  have hα : ContDiff ℝ 1 α := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hdα (s : ℝ) : HasDerivAt α (b-a) s := by
    change HasDerivAt (fun t ↦ a + t*(b-a)) (b-a) s
    simpa only [id_eq,one_mul] using (((hasDerivAt_id s).mul_const (b-a)).const_add a)
  have hmI (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : α s ∈ I := by
    have hh := hI ha hb (sub_nonneg.mpr hs'.2) hs'.1 (sub_add_cancel (1:ℝ) s)
    have he : (1-s) • a + s • b = α s := by
      change (1-s)*a + s*b = a + s*(b-a)
      ring
    rwa [he] at hh
  have hmap : MapsTo γ (Icc 0 1) (closedBall (0:E) R) :=
    fun s hs' ↦ (hflow _ (hmI s hs')).1
  have hγ (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 γ s :=
    (hflow _ (hmI s hs')).2.1.comp s hα.contDiffAt
  have hg0 : γ 0 = c a := by simp [γ,α]
  have hg1 : γ 1 = c b := by simp [γ,α]
  have hlen : (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) = |b-a| := by
    have heq (s : ℝ) (hs' : s ∈ uIcc (0:ℝ) 1) :
        coordinateMetricSpeed G (γ s) (deriv γ s) = |b-a| := by
      rw [uIcc_of_le zero_le_one] at hs'
      have hf := hflow _ (hmI s hs')
      have hd : HasDerivAt γ ((b-a) • V (α s)) s := hf.2.2.1.scomp s (hdα s)
      rw [hd.deriv,coordinateMetricSpeed_smul]
      change |b-a| * Real.sqrt ⟪G (c (α s)) (V (α s)),V (α s)⟫_ℝ = _
      rw [hf.2.2.2,Real.sqrt_one,mul_one]
    rw [intervalIntegral.integral_congr heq,intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hh := intrinsic_scaled_length_infimum_eq_phase hm hs hR hG hT hφ hp hsy hu hlow hpull
    hmap hγ (hg0.symm ▸ hstart) (hg0.symm ▸ hsmall)
    (by simpa only [hg0,hg1,hφa,hφb] using hmargin)
    (by simpa only [hg0,hg1,hφa,hφb] using hlen)
  let cost : E → E → ℝ := fun x y ↦ sInf ((fun P : IntrinsicPiecewisePath Q
    ((chartAt E z).symm x) ((chartAt E z).symm y) ↦ scale * P.length) '' univ)
  change cost (γ 0) (γ 1) = _ at hh
  change cost (c a) (c b) = _
  simpa only [hg0,hg1,hφa,hφb] using hh

end Falconer
