import Falconer.IntrinsicLengthBridge
import Falconer.MetricSpeedComparison
import Falconer.Geometry

/-! Local coordinate comparison of the intrinsic length infimum.
The lower bound covers global competitors leaving the chart. The upper
bound is supplied by an actual lifted straight segment. -/
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace BigOperators
namespace Falconer

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]

theorem IntrinsicPiecewisePath.length_nonneg {Q : M → E → ℝ} {x y : M}
    (P : IntrinsicPiecewisePath Q x y) : 0 ≤ P.length := by
  apply Finset.sum_nonneg
  intro i hi
  exact intervalIntegral.integral_nonneg (P.ordered (Nat.le_succ i))
    (fun t ht ↦ Real.sqrt_nonneg _)

theorem IntrinsicPiecewisePath.chart_displacement_le {Q : M → E → ℝ}
    {x y z : M} (P : IntrinsicPiecewisePath Q x y) {R r m scale : ℝ}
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
    (hmargin : ‖chartAt E z y - chartAt E z x‖ ≤ R-r) :
    m * ‖chartAt E z y - chartAt E z x‖ ≤ scale * P.length := by
  have hstart : P.path 0 ∈ (chartAt E z).symm '' ball (0:E) R :=
    P.start.symm ▸ hx
  have hprefix (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1)
      (hpre : MapsTo P.path (Icc 0 c) ((chartAt E z).symm '' closedBall (0:E) R)) :
      m * ‖chartAt E z (P.path c) - chartAt E z x‖ ≤ scale * P.length := by
    obtain ⟨n,p,C,h₀,h₁,hmap,hcost⟩ := P.chart_prefix hR hc hpre hs hpull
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
    exact hh.trans hcost
  rcases chart_closed_ball_first_exit (chartAt E z) hR P.continuous hstart with h | ⟨c,hc,_,hmap,_,hn⟩
  · simpa only [P.finish] using hprefix 1 ⟨zero_le_one,le_rfl⟩ h
  · apply le_trans _ (hprefix c ⟨hc.1.le,hc.2⟩ hmap)
    apply mul_le_mul_of_nonneg_left _ hm
    linarith [norm_sub_norm_le (chartAt E z (P.path c)) (chartAt E z x)]

theorem intrinsic_local_length_compare {Q : M → E → ℝ} {z : M}
    {R r m B scale : ℝ} (hr : 0 ≤ r) (hsmall : 3*r < R)
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E}
    (hG : ContinuousOn G (closedBall (0:E) R))
    (hb : ∀ u ∈ closedBall (0:E) R, ∀ v,
      m*‖v‖ ≤ coordinateMetricSpeed G u v ∧ coordinateMetricSpeed G u v ≤ B*‖v‖)
    (hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {u v : E} (hu : u ∈ closedBall (0:E) r) (hv : v ∈ closedBall (0:E) r) :
    let L := (fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm u) ((chartAt E z).symm v)
      ↦ scale * P.length) '' univ
    m * ‖v-u‖ ≤ sInf L ∧ sInf L ≤ B * ‖v-u‖ := by
  dsimp only
  let x := (chartAt E z).symm u
  let y := (chartAt E z).symm v
  let L := (fun P : IntrinsicPiecewisePath Q x y ↦ scale * P.length) '' univ
  have hrR : r < R := by linarith
  have huc : u ∈ closedBall (0:E) R := closedBall_subset_closedBall hrR.le hu
  have hvc : v ∈ closedBall (0:E) R := closedBall_subset_closedBall hrR.le hv
  have hxu : chartAt E z x = u := (chartAt E z).right_inv (hR huc)
  have hyv : chartAt E z y = v := (chartAt E z).right_inv (hR hvc)
  have hun : ‖u‖ ≤ r := by simpa using hu
  have hvn : ‖v‖ ≤ r := by simpa using hv
  have hmargin : ‖v-u‖ ≤ R-r := by linarith [norm_sub_le v u]
  have hLbound : ∀ l ∈ L, m * ‖v-u‖ ≤ l := by
    rintro l ⟨P,_,rfl⟩
    have h := P.chart_displacement_le (z := z) (r := r) hm hs.le hR hG
      (fun q hq w ↦ (hb q hq w).1) hpull
      ⟨u,closedBall_subset_ball hrR hu,rfl⟩ (by rw [hxu]; exact hun) (by rw [hxu,hyv]; exact hmargin)
    simpa only [hxu,hyv] using h
  let γ : ℝ → E := fun t ↦ u + t • (v-u)
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ1 : γ 1 = v := by simp [γ]
  have hγ : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hmap : MapsTo γ (Icc (0:ℝ) 1) (closedBall (0:E) R) := by
    intro t ht
    have hh := convex_closedBall (0:E) R huc hvc
      (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (show 1-t+t=1 by ring)
    change γ t ∈ _
    convert hh using 1 <;> simp [γ,sub_smul,smul_sub] <;> abel
  have hlift : ∃ P : IntrinsicPiecewisePath Q x y,
      scale * P.length = ∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t) := by
    have H := lift_smooth_coordinate_path (Q := Q) (z := z) hs hR hG hpull hmap
      (fun t _ ↦ hγ.contDiffAt)
    generalize h0 : γ 0 = u0 at H
    generalize h1 : γ 1 = v0 at H
    rw [hγ0] at h0
    rw [hγ1] at h1
    subst u0
    subst v0
    exact H
  obtain ⟨P,hP⟩ := hlift
  have hder (t : ℝ) : deriv γ t = v-u := by
    have h := (hasDerivAt_const t u).add ((hasDerivAt_id t).smul_const (v-u))
    simpa [γ] using h.deriv
  have hw : (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) ≤ B * ‖v-u‖ := by
    have hi : ContinuousOn (fun t ↦ coordinateMetricSpeed G (γ t) (deriv γ t)) (Icc (0:ℝ) 1) := by
      simp only [hder]
      exact (((hG.comp hγ.continuous.continuousOn hmap).clm_apply continuousOn_const).inner
        continuousOn_const).sqrt
    have hInt : IntervalIntegrable (fun t ↦ coordinateMetricSpeed G (γ t) (deriv γ t))
        volume (0:ℝ) 1 := (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one) ▸ hi).intervalIntegrable
    have H := intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ B * ‖v-u‖)
      zero_le_one hInt intervalIntegrable_const
      (fun t ht ↦ by rw [hder]; exact (hb _ (hmap ht) _).2)
    simpa using H
  have hLne : L.Nonempty := ⟨_,P,mem_univ _,rfl⟩
  have hBdd : BddBelow L := ⟨_,hLbound⟩
  constructor
  · exact le_csInf hLne hLbound
  · exact (csInf_le hBdd ⟨P,mem_univ _,rfl⟩).trans (hP.le.trans hw)

theorem intrinsic_normalized_local_comparison {Q : M → E → ℝ} {z : M}
    {U : Set E} (hU : IsOpen U) (h0 : (0:E) ∈ U)
    (hchart : U ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} (hG : ContinuousOn G U)
    (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {scale : ℝ} (hs : 0 < scale)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ r > (0:ℝ), closedBall (0:E) r ⊆ U ∧
      ∀ u ∈ closedBall (0:E) r, ∀ v ∈ closedBall (0:E) r,
        let L := (fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm u) ((chartAt E z).symm v)
          ↦ scale * P.length) '' univ
        (1/2:ℝ) * ‖v-u‖ ≤ sInf L ∧ sInf L ≤ 2 * ‖v-u‖ := by
  obtain ⟨R,hR,hRU,hb⟩ := exists_normalized_metric_speed_collar hU h0 hG hG0
  let r := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,(closedBall_subset_closedBall (by dsimp [r]; linarith)).trans hRU,?_⟩
  intro u hu v hv
  exact intrinsic_local_length_compare hr.le (by dsimp [r]; linarith) (by norm_num)
    hs (hRU.trans hchart) (hG.mono hRU) hb (fun u hu ↦ hpull u (hRU hu)) hu hv


/-- When the ambient metric is the intrinsic path-length metric, the
normalized chart preserves Hausdorff dimension on a sufficiently small
coordinate ball. This is a compatibility assumption, not a construction
of a Riemannian metric-space instance. -/
theorem intrinsic_normalized_chart_dimH {M' : Type} [MetricSpace M']
    [ChartedSpace E M'] [IsManifold 𝓘(ℝ,E) 1 M']
    {Q : M' → E → ℝ} {z : M'} {U : Set E}
    (hU : IsOpen U) (h0 : (0:E) ∈ U) (hchart : U ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} (hG : ContinuousOn G U)
    (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {scale : ℝ} (hs : 0 < scale)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hmetric : ∀ u ∈ U, ∀ v ∈ U,
      scale * dist ((chartAt E z).symm u) ((chartAt E z).symm v) =
        sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm u) ((chartAt E z).symm v)
          ↦ scale * P.length) '' univ)) :
    ∃ r > (0:ℝ), ∀ S ⊆ closedBall (0:E) r,
      dimH ((chartAt E z).symm '' S) = dimH S := by
  obtain ⟨r,hr,hsub,hcomp⟩ := intrinsic_normalized_local_comparison hU h0 hchart hG hG0 hs hpull
  refine ⟨r,hr,fun S hS ↦ ?_⟩
  have hb (u : E) (hu : u ∈ S) (v : E) (hv : v ∈ S) :
      (1/2:ℝ)*‖v-u‖ ≤ scale * dist ((chartAt E z).symm u) ((chartAt E z).symm v) ∧
      scale * dist ((chartAt E z).symm u) ((chartAt E z).symm v) ≤ 2*‖v-u‖ := by
    rw [hmetric u (hsub (hS hu)) v (hsub (hS hv))]
    exact hcomp u (hS hu) v (hS hv)
  apply dimH_image_eq_of_chart (K := Real.toNNReal (2/scale))
    (L := Real.toNNReal (2*scale)) (g := chartAt E z)
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.coe_toNNReal _ (by positivity),dist_comm u v,dist_eq_norm]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hs).mpr
    simpa [mul_comm] using (hb u hu v hv).2
  · apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [Real.coe_toNNReal _ (by positivity),
      (chartAt E z).right_inv (hchart (hsub (hS hu))),
      (chartAt E z).right_inv (hchart (hsub (hS hv))),dist_comm u v,dist_eq_norm]
    linarith [(hb u hu v hv).1]
  · exact fun u hu ↦ (chartAt E z).right_inv (hchart (hsub (hS hu)))


end Falconer
