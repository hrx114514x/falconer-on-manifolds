import Falconer.IntrinsicPathAlgebra
import Mathlib.Topology.Piecewise

set_option maxHeartbeats 1000000
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace BigOperators Topology Interval
namespace Falconer

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
variable {Q : M → E → ℝ} {x y z : M}

/-- A fixed positive-speed affine reparameterization doubles the tangent
speed under the quadratic homogeneity of the intrinsic metric. -/
theorem intrinsic_double_affine_speed {g : ℝ → M} {t d : ℝ}
    (h : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 g (2*t+d))
    (hQ : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v) :
    Real.sqrt (Q (g (2*t+d))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s => g (2*s+d)) t (1:ℝ))) =
       2 * Real.sqrt (Q (g (2*t+d)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g (2*t+d) (1:ℝ))) := by
  have hs : HasDerivAt (fun s : ℝ => 2*s+d) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2:ℝ)).add_const d
  have hd : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => 2*s+d) t (1:ℝ) = (2:ℝ) := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s : ℝ => 2*s+d) t) (1:ℝ) = 2
    rw [fderiv_deriv,hs.deriv]
  change Real.sqrt (Q (g (2*t+d))
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (g ∘ (fun s : ℝ => 2*s+d)) t (1:ℝ))) = _
  rw [mfderiv_comp_apply t (h.mdifferentiableAt le_rfl) hs.differentiableAt.mdifferentiableAt,hd]
  have hmul := (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g (2*t+d)).map_smul (2:ℝ) (1:ℝ)
  rw [smul_eq_mul,mul_one] at hmul
  rw [hmul,hQ,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

theorem intrinsic_double_affine_mem {a b t d : ℝ} (ht : t ∈ Icc ((a-d)/2) ((b-d)/2)) :
    2*t+d ∈ Icc a b := by
  constructor <;> linarith [ht.1,ht.2]

theorem intrinsic_double_affine_smooth {g : ℝ → M} {t d : ℝ}
    (h : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 g (2*t+d)) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (fun s => g (2*s+d)) t := by
  have hs : ContDiff ℝ 1 (fun s : ℝ => 2*s+d) := (contDiff_const.mul contDiff_id).add contDiff_const
  exact h.comp t hs.contDiffAt.contMDiffAt

theorem intrinsic_double_affine_integrable {g : ℝ → M} {a b d : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 g t)
    (hint : IntervalIntegrable (fun t => Real.sqrt (Q (g t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g t (1:ℝ)))) volume a b)
    (hQ : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v) :
    IntervalIntegrable (fun t => Real.sqrt (Q (g (2*t+d))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s => g (2*s+d)) t (1:ℝ))))
      volume ((a-d)/2) ((b-d)/2) := by
  have hh := ((hint.comp_add_right d).comp_mul_left 2).const_mul (2:ℝ)
  apply hh.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by linarith : (a-d)/2 ≤ (b-d)/2)] at ht
  exact (intrinsic_double_affine_speed (hg _ (intrinsic_double_affine_mem (Ioc_subset_Icc_self ht))) hQ).symm

theorem intrinsic_double_affine_integral {g : ℝ → M} {a b d : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 g t)
    (hQ : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v) :
    (∫ t in ((a-d)/2)..((b-d)/2), Real.sqrt (Q (g (2*t+d))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s => g (2*s+d)) t (1:ℝ)))) =
    ∫ t in a..b, Real.sqrt (Q (g t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g t (1:ℝ))) := by
  calc
    _ = ∫ t in ((a-d)/2)..((b-d)/2), (2:ℝ) * Real.sqrt (Q (g (2*t+d))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g (2*t+d) (1:ℝ))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith : (a-d)/2 ≤ (b-d)/2)] at ht
        exact intrinsic_double_affine_speed (hg _ (intrinsic_double_affine_mem ht)) hQ
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      change (2:ℝ) • (∫ t in ((a-d)/2)..((b-d)/2), Real.sqrt (Q (g (2*t+d))
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g (2*t+d) (1:ℝ)))) = _
      let f : ℝ → ℝ := fun t => Real.sqrt (Q (g t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g t (1:ℝ)))
      change (2:ℝ) • (∫ t in ((a-d)/2)..((b-d)/2), f (2*t+d)) = ∫ t in a..b, f t
      rw [intervalIntegral.smul_integral_comp_mul_add f]
      simp only [show 2*((a-d)/2)+d=a by ring,show 2*((b-d)/2)+d=b by ring]

noncomputable def intrinsicJoinCut (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) (i : ℕ) : ℝ :=
  if i ≤ P.n then P.cut i/2 else (R.cut (i-P.n)+1)/2

theorem intrinsicJoinCut_left (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) {i : ℕ} (hi : i ≤ P.n) :
    intrinsicJoinCut P R i = P.cut i/2 := if_pos hi

theorem intrinsicJoinCut_right (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) {i : ℕ} (hi : P.n ≤ i) :
    intrinsicJoinCut P R i = (R.cut (i-P.n)+1)/2 := by
  rcases eq_or_lt_of_le hi with h | h
  · subst i
    simp [intrinsicJoinCut, P.endTime,R.startTime]
  · exact if_neg (by omega)

theorem intrinsicJoinCut_mono (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) : Monotone (intrinsicJoinCut P R) := by
  intro i j hij
  by_cases h : j ≤ P.n
  · rw [intrinsicJoinCut_left P R (hij.trans h),intrinsicJoinCut_left P R h]
    linarith [P.ordered hij]
  · have hj : P.n ≤ j := by omega
    by_cases hi : P.n ≤ i
    · rw [intrinsicJoinCut_right P R hi,intrinsicJoinCut_right P R hj]
      linarith [R.ordered (Nat.sub_le_sub_right hij P.n)]
    · rw [intrinsicJoinCut_left P R (by omega),intrinsicJoinCut_right P R hj]
      have hp := P.ordered (show i ≤ P.n by omega)
      have hr := R.ordered (Nat.zero_le (j-P.n))
      rw [P.endTime] at hp
      rw [R.startTime] at hr
      linarith

noncomputable def intrinsicJoinPath (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) (t : ℝ) : M :=
  if t ≤ 1/2 then P.path (2*t) else R.path (2*t-1)

theorem intrinsicJoinPath_left (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) {t : ℝ} (ht : t ≤ 1/2) :
    intrinsicJoinPath P R t = P.path (2*t) := if_pos ht

theorem intrinsicJoinPath_right (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) {t : ℝ} (ht : 1/2 ≤ t) :
    intrinsicJoinPath P R t = R.path (2*t-1) := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h, intrinsicJoinPath_left P R le_rfl]
    rw [show (2:ℝ)*(1/2)=1 by norm_num,show (1:ℝ)-1=0 by norm_num,P.finish,R.start]
  · exact if_neg (not_le.mpr h)

theorem intrinsicJoinPath_continuous (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z) :
    ContinuousOn (intrinsicJoinPath P R) (Icc 0 1) := by
  change ContinuousOn (piecewise (Iic (1/2:ℝ)) (fun t => P.path (2*t)) (fun t => R.path (2*t-1))) _
  apply ContinuousOn.piecewise
  · intro t ht
    rw [frontier_Iic] at ht
    have hh : t = 1/2 := ht.2
    subst t
    norm_num [P.finish,R.start]
  · rw [isClosed_Iic.closure_eq]
    apply P.continuous.comp (continuous_const.mul continuous_id).continuousOn
    intro t ht
    change 2*t ∈ Icc (0:ℝ) 1
    exact ⟨by linarith [ht.1.1],by linarith [show t ≤ 1/2 from ht.2]⟩
  · rw [compl_Iic,closure_Ioi]
    apply R.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
    intro t ht
    change 2*t-1 ∈ Icc (0:ℝ) 1
    exact ⟨by linarith [show 1/2 ≤ t from ht.2],by linarith [ht.1.2]⟩

noncomputable def IntrinsicPiecewisePath.join (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z)
    (hQ : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v) : IntrinsicPiecewisePath Q x z where
  n := P.n+R.n
  positive := by have := P.positive; omega
  cut := intrinsicJoinCut P R
  ordered := intrinsicJoinCut_mono P R
  startTime := by rw [intrinsicJoinCut_left P R (Nat.zero_le _),P.startTime]; norm_num
  endTime := by rw [intrinsicJoinCut_right P R (by omega),Nat.add_sub_cancel_left,R.endTime]; norm_num
  path := intrinsicJoinPath P R
  start := by rw [intrinsicJoinPath_left P R (by norm_num),mul_zero,P.start]
  finish := by rw [intrinsicJoinPath_right P R (by norm_num)]; norm_num [R.finish]
  continuous := intrinsicJoinPath_continuous P R
  piece := fun i t => if i < P.n then P.piece i (2*t+0) else R.piece (i-P.n) (2*t+(-1))
  agrees := by
    intro i hi t ht
    split_ifs with h
    · rw [intrinsicJoinCut_left P R (by omega),intrinsicJoinCut_left P R (by omega)] at ht
      have hupper := P.ordered (show i+1 ≤ P.n by omega)
      rw [P.endTime] at hupper
      have ht' : t ≤ 1/2 := by linarith [ht.2]
      rw [intrinsicJoinPath_left P R ht',add_zero]
      exact P.agrees i h _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · rw [intrinsicJoinCut_right P R (by omega),intrinsicJoinCut_right P R (by omega)] at ht
      have hlow := R.ordered (Nat.zero_le (i-P.n))
      rw [R.startTime] at hlow
      have ht' : 1/2 ≤ t := by linarith [ht.1]
      rw [intrinsicJoinPath_right P R ht',← sub_eq_add_neg]
      exact R.agrees _ (by omega) _ ⟨by linarith [ht.1],by
        rw [show i-P.n+1=i+1-P.n by omega]; linarith [ht.2]⟩
  smooth := by
    intro i hi t ht
    split_ifs with h
    · apply intrinsic_double_affine_smooth
      rw [intrinsicJoinCut_left P R (by omega),intrinsicJoinCut_left P R (by omega)] at ht
      exact P.smooth i h _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · apply intrinsic_double_affine_smooth
      rw [intrinsicJoinCut_right P R (by omega),intrinsicJoinCut_right P R (by omega)] at ht
      exact R.smooth _ (by omega) _ ⟨by linarith [ht.1],by
        rw [show i-P.n+1=i+1-P.n by omega]; linarith [ht.2]⟩
  integrable := by
    intro i hi
    split_ifs with h
    · rw [intrinsicJoinCut_left P R (by omega),intrinsicJoinCut_left P R (by omega)]
      have heq : (fun t : ℝ => if i < P.n then P.piece i (2*t+0) else R.piece (i-P.n) (2*t+(-1))) =
          (fun t : ℝ => P.piece i (2*t+0)) := funext (fun t => if_pos h)
      rw [heq]
      simpa only [sub_zero] using intrinsic_double_affine_integrable (d := 0)
        (P.ordered (Nat.le_succ i)) (P.smooth i h) (P.integrable i h) hQ
    · rw [intrinsicJoinCut_right P R (by omega),intrinsicJoinCut_right P R (by omega),
        ← show i-P.n+1=i+1-P.n by omega]
      have heq : (fun t : ℝ => if i < P.n then P.piece i (2*t+0) else R.piece (i-P.n) (2*t+(-1))) =
          (fun t : ℝ => R.piece (i-P.n) (2*t+(-1))) := funext (fun t => if_neg h)
      rw [heq]
      simpa only [sub_neg_eq_add] using intrinsic_double_affine_integrable (d := -1)
        (R.ordered (Nat.le_succ (i-P.n))) (R.smooth _ (by omega)) (R.integrable _ (by omega)) hQ

theorem IntrinsicPiecewisePath.join_length (P : IntrinsicPiecewisePath Q x y)
    (R : IntrinsicPiecewisePath Q y z)
    (hQ : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v) :
    (P.join R hQ).length = P.length+R.length := by
  unfold IntrinsicPiecewisePath.length
  change (∑ i ∈ Finset.range (P.n+R.n), ∫ t in intrinsicJoinCut P R i..intrinsicJoinCut P R (i+1),
    (P.join R hQ).speed i t) = _
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [intrinsicJoinCut_left P R (by omega),intrinsicJoinCut_left P R (by omega)]
    simp only [IntrinsicPiecewisePath.speed,IntrinsicPiecewisePath.join,if_pos h]
    have heq : (fun t : ℝ => if i < P.n then P.piece i (2*t+0) else R.piece (i-P.n) (2*t+(-1))) =
        (fun t : ℝ => P.piece i (2*t+0)) := funext (fun t => if_pos h)
    rw [heq]
    simpa only [sub_zero] using intrinsic_double_affine_integral (d := 0) (P.ordered (Nat.le_succ i)) (P.smooth i h) hQ
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [intrinsicJoinCut_right P R (by omega),intrinsicJoinCut_right P R (by omega)]
    simp only [IntrinsicPiecewisePath.speed,IntrinsicPiecewisePath.join,if_neg (show ¬ P.n+i < P.n by omega),
      Nat.add_sub_cancel_left,show P.n+i+1-P.n=i+1 by omega]
    have heq : (fun t : ℝ => if P.n+i < P.n then P.piece (P.n+i) (2*t+0) else R.piece (P.n+i-P.n) (2*t+(-1))) =
        (fun t : ℝ => R.piece i (2*t+(-1))) := by funext t; simp
    rw [heq]
    simpa only [sub_neg_eq_add] using intrinsic_double_affine_integral (d := -1) (R.ordered (Nat.le_succ i)) (R.smooth i h) hQ

theorem intrinsicPathInfimum_triangle {z : M}
    (hxy : Nonempty (IntrinsicPiecewisePath Q x y))
    (hyz : Nonempty (IntrinsicPiecewisePath Q y z))
    (hQ : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v) :
    intrinsicPathInfimum Q x z ≤ intrinsicPathInfimum Q x y + intrinsicPathInfimum Q y z :=
  intrinsicPathInfimum_triangle_of_join hxy hyz (fun P R => ⟨P.join R hQ,(P.join_length R hQ).le⟩)

/-- A competitor that reaches outside the closed chart ball must pay the
first-exit displacement bound, even if its continuation is outside the chart. -/
theorem IntrinsicPiecewisePath.exit_length_le {x y z : M}
    (P : IntrinsicPiecewisePath Q x y) {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hlow : ∀ u ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hx : x ∈ (chartAt E z).symm '' ball (0:E) R)
    (hxr : ‖chartAt E z x‖ ≤ r)
    (hy : y ∉ (chartAt E z).symm '' closedBall (0:E) R) :
    m * (R-r) ≤ scale * P.length := by
  have hstart : P.path 0 ∈ (chartAt E z).symm '' ball (0:E) R := P.start.symm ▸ hx
  rcases chart_closed_ball_first_exit (chartAt E z) hR P.continuous hstart with h | ⟨c,hc,_,hpre,_,hn⟩
  · exact False.elim (hy (P.finish ▸ h (show (1:ℝ) ∈ Icc 0 1 by norm_num)))
  · obtain ⟨n,p,C,h₀,h₁,hmap,hcost⟩ := P.chart_prefix hR ⟨hc.1.le,hc.2⟩ hpre hs hpull
    let speed : ℕ → ℝ → ℝ := fun i t ↦ coordinateMetricSpeed G (C.γ i t) (C.v i t)
    have hcont (i : ℕ) (hi : i < n) :
        ContinuousOn (speed i) (Icc (C.a i) (C.b i)) :=
      (((hG.comp (C.continuous i hi) (hmap i hi)).clm_apply
        (C.velocity i hi)).inner (C.velocity i hi)).sqrt
    have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable (speed i) volume (C.a i) (C.b i) :=
      (uIcc_of_le (C.ordered i hi) ▸ hcont i hi).intervalIntegrable
    have hh := C.displacement_le_sum speed hm hInt
      (fun i hi t ht ↦ hlow _ (hmap i hi (Ioo_subset_Icc_self ht)) _)
    rw [h₀,h₁,P.start] at hh
    apply le_trans _ (hh.trans hcost)
    apply mul_le_mul_of_nonneg_left _ hm
    linarith [norm_sub_norm_le (chartAt E z (P.path c)) (chartAt E z x)]

/-- Once existence, separation, and the local topological basis condition
are proved, the actual infimum gives a metric with the original topology.
No topology replacement is performed here. -/
noncomputable def intrinsicPathMetricSpace
    (hzero : ∀ p, Q p 0 = 0)
    (heven : ∀ p v, Q p (-v) = Q p v)
    (hhom : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v)
    (hpaths : ∀ x y : M, Nonempty (IntrinsicPiecewisePath Q x y))
    (hOpen : ∀ s : Set M, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0,
      ∀ y, intrinsicPathInfimum Q x y < ε → y ∈ s)
    (hsep : ∀ x y, intrinsicPathInfimum Q x y = 0 → x = y) : MetricSpace M :=
  MetricSpace.ofDistTopology (intrinsicPathInfimum Q)
    (fun x => intrinsicPathInfimum_self (hzero x))
    (fun _ _ => intrinsicPathInfimum_comm heven)
    (fun x y z => intrinsicPathInfimum_triangle (hpaths x y) (hpaths y z) hhom)
    hOpen hsep


end Falconer
