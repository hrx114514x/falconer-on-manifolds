import Falconer.IntrinsicCollarConstruction

open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace Topology BigOperators
namespace Falconer
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]

/-! Intrinsic metric collars at arbitrary chart centers. No alteration of the
original atlas or tangent length is made. -/

theorem chart_shifted_ball_first_exit (e : PartialHomeomorph M E)
    {o : E} {R : ℝ} (hR : closedBall o R ⊆ e.target)
    {a b : ℝ} {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc a b))
    (hstart : γ a ∈ e.symm '' ball o R) :
    (MapsTo γ (Icc a b) (e.symm '' closedBall o R)) ∨
    ∃ c ∈ Ioc a b,
      (∀ t ∈ Ico a c, γ t ∈ e.symm '' ball o R) ∧
      MapsTo γ (Icc a c) (e.symm '' closedBall o R) ∧
      γ c ∈ e.source ∧ ‖e (γ c)-o‖ = R := by
  let U := e.symm '' ball o R
  let B := e.symm '' closedBall o R
  have hsub : U ⊆ B := image_mono ball_subset_closedBall
  have hopen : IsOpen U :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hR)
  have hclosed : IsClosed B :=
    ((isCompact_closedBall o R).image_of_continuousOn (e.continuousOn_symm.mono hR)).isClosed
  have hcl : closure U ⊆ B := closure_minimal hsub hclosed
  by_cases hm : MapsTo γ (Icc a b) U
  · exact Or.inl (hm.mono_right hsub)
  · have hout : ∃ t ∈ Icc a b, γ t ∉ U := by
      unfold MapsTo at hm
      push_neg at hm
      exact hm
    obtain ⟨c,hc,hpre,hccl,hcout⟩ := exists_first_exit hopen hγ hstart hout
    refine Or.inr ⟨c,hc,hpre,?_,?_,?_⟩
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hcl hccl
      · exact hsub (hpre t ⟨ht.1,hlt⟩)
    · obtain ⟨z,hz,h⟩ := hcl hccl
      rw [← h]
      exact e.map_target (hR hz)
    · obtain ⟨z,hz,h⟩ := hcl hccl
      rw [← h,e.right_inv (hR hz)]
      have hn : ‖z-o‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hz
      apply le_antisymm hn
      by_contra! hn'
      exact hcout ⟨z,by simpa [mem_ball,dist_eq_norm] using hn',h⟩

theorem IntrinsicPiecewisePath.shifted_chart_prefix {Q : M → E → ℝ} {x y z : M}
    (P : IntrinsicPiecewisePath Q x y) {o : E} {R c : ℝ}
    (hR : closedBall o R ⊆ (chartAt E z).target)
    (hc : c ∈ Icc (0:ℝ) 1)
    (hpre : MapsTo P.path (Icc 0 c) ((chartAt E z).symm '' closedBall o R))
    {G : E → E →L[ℝ] E} {scale : ℝ} (hs : 0 ≤ scale)
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ (n : ℕ) (p : ℕ → E) (C : CoordinatePieces n p),
      p 0 = chartAt E z (P.path 0) ∧ p n = chartAt E z (P.path c) ∧
      (∀ i < n, MapsTo (C.γ i) (Icc (C.a i) (C.b i)) (closedBall o R)) ∧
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
      γ i t ∈ closedBall o R ∧ P.piece i t ∈ (chartAt E z).source := by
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

theorem lift_smooth_shifted_coordinate_path {Q : M → E → ℝ} {z : M}
    {o : E} {R scale : ℝ} (hs : 0 < scale)
    (hR : closedBall o R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} (hG : ContinuousOn G (closedBall o R))
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {γ : ℝ → E} (hmap : MapsTo γ (Icc 0 1) (closedBall o R))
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

theorem IntrinsicPiecewisePath.shifted_chart_displacement_le {Q : M → E → ℝ}
    {x y z : M} (P : IntrinsicPiecewisePath Q x y) {o : E} {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ scale)
    (hR : closedBall o R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E}
    (hG : ContinuousOn G (closedBall o R))
    (hlow : ∀ u ∈ closedBall o R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hx : x ∈ (chartAt E z).symm '' ball o R)
    (hxr : ‖chartAt E z x-o‖ ≤ r)
    (hmargin : ‖chartAt E z y - chartAt E z x‖ ≤ R-r) :
    m * ‖chartAt E z y - chartAt E z x‖ ≤ scale * P.length := by
  have hstart : P.path 0 ∈ (chartAt E z).symm '' ball o R :=
    P.start.symm ▸ hx
  have hprefix (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1)
      (hpre : MapsTo P.path (Icc 0 c) ((chartAt E z).symm '' closedBall o R)) :
      m * ‖chartAt E z (P.path c) - chartAt E z x‖ ≤ scale * P.length := by
    obtain ⟨n,p,C,h₀,h₁,hmap,hcost⟩ := P.shifted_chart_prefix hR hc hpre hs hpull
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
  rcases chart_shifted_ball_first_exit (chartAt E z) hR P.continuous hstart with h | ⟨c,hc,_,hmap,_,hn⟩
  · simpa only [P.finish] using hprefix 1 ⟨zero_le_one,le_rfl⟩ h
  · apply le_trans _ (hprefix c ⟨hc.1.le,hc.2⟩ hmap)
    apply mul_le_mul_of_nonneg_left _ hm
    have hd := norm_sub_norm_le (chartAt E z (P.path c)-o) (chartAt E z x-o)
    rw [show chartAt E z (P.path c)-o-(chartAt E z x-o) = chartAt E z (P.path c)-chartAt E z x by abel] at hd
    linarith

theorem intrinsic_shifted_local_length_compare {Q : M → E → ℝ} {z : M}
    {o : E} {R r m B scale : ℝ} (hr : 0 ≤ r) (hsmall : 3*r < R)
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : closedBall o R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E}
    (hG : ContinuousOn G (closedBall o R))
    (hb : ∀ u ∈ closedBall o R, ∀ v,
      m*‖v‖ ≤ coordinateMetricSpeed G u v ∧ coordinateMetricSpeed G u v ≤ B*‖v‖)
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {u v : E} (hu : u ∈ closedBall o r) (hv : v ∈ closedBall o r) :
    let L := (fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm u) ((chartAt E z).symm v)
      ↦ scale * P.length) '' univ
    m * ‖v-u‖ ≤ sInf L ∧ sInf L ≤ B * ‖v-u‖ := by
  dsimp only
  let x := (chartAt E z).symm u
  let y := (chartAt E z).symm v
  let L := (fun P : IntrinsicPiecewisePath Q x y ↦ scale * P.length) '' univ
  have hrR : r < R := by linarith
  have huc : u ∈ closedBall o R := closedBall_subset_closedBall hrR.le hu
  have hvc : v ∈ closedBall o R := closedBall_subset_closedBall hrR.le hv
  have hxu : chartAt E z x = u := (chartAt E z).right_inv (hR huc)
  have hyv : chartAt E z y = v := (chartAt E z).right_inv (hR hvc)
  have hun : ‖u-o‖ ≤ r := by simpa [dist_eq_norm] using hu
  have hvn : ‖v-o‖ ≤ r := by simpa [dist_eq_norm] using hv
  have hmargin : ‖v-u‖ ≤ R-r := by
    have he : v-u = (v-o)-(u-o) := by abel
    rw [he]
    linarith [norm_sub_le (v-o) (u-o)]
  have hLbound : ∀ l ∈ L, m * ‖v-u‖ ≤ l := by
    rintro l ⟨P,_,rfl⟩
    have h := P.shifted_chart_displacement_le (z := z) (r := r) hm hs.le hR hG
      (fun q hq w ↦ (hb q hq w).1) hpull
      ⟨u,closedBall_subset_ball hrR hu,rfl⟩ (by rw [hxu]; exact hun) (by rw [hxu,hyv]; exact hmargin)
    simpa only [hxu,hyv] using h
  let γ : ℝ → E := fun t ↦ u + t • (v-u)
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ1 : γ 1 = v := by simp [γ]
  have hγ : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hmap : MapsTo γ (Icc (0:ℝ) 1) (closedBall o R) := by
    intro t ht
    have hh := convex_closedBall o R huc hvc
      (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (show 1-t+t=1 by ring)
    change γ t ∈ _
    convert hh using 1 <;> simp [γ,sub_smul,smul_sub] <;> abel
  have hlift : ∃ P : IntrinsicPiecewisePath Q x y,
      scale * P.length = ∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t) := by
    have H := lift_smooth_shifted_coordinate_path (Q := Q) (z := z) hs hR hG hpull hmap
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

theorem IntrinsicPiecewisePath.shifted_exit_length_le {x y z : M}
    (P : IntrinsicPiecewisePath Q x y) {o : E} {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ scale)
    (hR : closedBall o R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E}
    (hG : ContinuousOn G (closedBall o R))
    (hlow : ∀ u ∈ closedBall o R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hx : x ∈ (chartAt E z).symm '' ball o R)
    (hxr : ‖chartAt E z x-o‖ ≤ r)
    (hy : y ∉ (chartAt E z).symm '' closedBall o R) :
    m * (R-r) ≤ scale * P.length := by
  have hstart : P.path 0 ∈ (chartAt E z).symm '' ball o R := P.start.symm ▸ hx
  rcases chart_shifted_ball_first_exit (chartAt E z) hR P.continuous hstart with h | ⟨c,hc,_,hpre,_,hn⟩
  · exact False.elim (hy (P.finish ▸ h (show (1:ℝ) ∈ Icc 0 1 by norm_num)))
  · obtain ⟨n,p,C,h₀,h₁,hmap,hcost⟩ := P.shifted_chart_prefix hR ⟨hc.1.le,hc.2⟩ hpre hs hpull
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
    have hd := norm_sub_norm_le (chartAt E z (P.path c)-o) (chartAt E z x-o)
    rw [show chartAt E z (P.path c)-o-(chartAt E z x-o) = chartAt E z (P.path c)-chartAt E z x by abel] at hd
    linarith

variable {Q : M → E → ℝ}

/-- A quantitative chart collar. The point covered by this collar need not
be the origin of its coordinates. All metric comparisons are explicit. -/
structure ShiftedIntrinsicMetricCollar (Q : M → E → ℝ) where
  z : M
  center : E
  R : ℝ
  r : ℝ
  m : ℝ
  B : ℝ
  scale : ℝ
  hr : 0 < r
  hsmall : 3*r < R
  hm : 0 < m
  hB : 0 < B
  hs : 0 < scale
  hR : closedBall center R ⊆ (chartAt E z).target
  G : E → E →L[ℝ] E
  hG : ContinuousOn G (closedBall center R)
  hb : ∀ u ∈ closedBall center R, ∀ v,
    m*‖v‖ ≤ coordinateMetricSpeed G u v ∧ coordinateMetricSpeed G u v ≤ B*‖v‖
  hpull : ∀ u ∈ closedBall center R, ∀ v : E,
    ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
        (range (𝓘(ℝ,E))) u v)

namespace ShiftedIntrinsicMetricCollar
variable (C : ShiftedIntrinsicMetricCollar Q)
def carrier : Set M := (chartAt E C.z).symm '' ball C.center C.r

theorem r_lt_R : C.r < C.R := by linarith [C.hr,C.hsmall]

theorem isOpen_carrier : IsOpen C.carrier := by
  exact (chartAt E C.z).isOpen_image_symm_of_subset_target isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall C.r_lt_R.le)).trans C.hR)

theorem path_of_closed {u v : E} (hu : u ∈ closedBall C.center C.r)
    (hv : v ∈ closedBall C.center C.r) :
    Nonempty (IntrinsicPiecewisePath Q ((chartAt E C.z).symm u) ((chartAt E C.z).symm v)) := by
  let γ : ℝ → E := fun t ↦ u + t • (v-u)
  have hg : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hmap : MapsTo γ (Icc (0:ℝ) 1) (closedBall C.center C.R) := by
    intro t ht
    have hh := convex_closedBall C.center C.R
      (closedBall_subset_closedBall C.r_lt_R.le hu)
      (closedBall_subset_closedBall C.r_lt_R.le hv)
      (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (show 1-t+t=1 by ring)
    change γ t ∈ _
    convert hh using 1 <;> simp [γ,sub_smul,smul_sub] <;> abel
  obtain ⟨P,_⟩ := lift_smooth_shifted_coordinate_path (Q := Q) (z := C.z) C.hs C.hR C.hG
    C.hpull hmap (fun t _ ↦ hg.contDiffAt)
  exact ⟨by simpa [γ] using P⟩

theorem path_of_mem {x y : M} (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) :
    Nonempty (IntrinsicPiecewisePath Q x y) := by
  rcases hx with ⟨u,hu,rfl⟩
  rcases hy with ⟨v,hv,rfl⟩
  exact C.path_of_closed (ball_subset_closedBall hu) (ball_subset_closedBall hv)

end ShiftedIntrinsicMetricCollar

/-- A covering by chart collars turns connectedness into piecewise smooth
path connectedness without invoking an ambient metric on the manifold. -/
theorem intrinsic_paths_of_shifted_collar_cover [PreconnectedSpace M]
    (hzero : ∀ p, Q p 0 = 0)
    (heven : ∀ p v, Q p (-v) = Q p v)
    (hhom : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v)
    (hcover : ∀ x : M, ∃ C : ShiftedIntrinsicMetricCollar Q, x ∈ C.carrier) :
    ∀ x y : M, Nonempty (IntrinsicPiecewisePath Q x y) := by
  intro x
  let S : Set M := {y | Nonempty (IntrinsicPiecewisePath Q x y)}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨C,hC⟩ := hcover y
    have ⟨P⟩ := hy
    apply Filter.mem_of_superset (C.isOpen_carrier.mem_nhds hC)
    intro w hw
    obtain ⟨R⟩ := C.path_of_mem hC hw
    exact ⟨P.join R hhom⟩
  have hc : IsClosed S := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨C,hC⟩ := hcover y
    apply Filter.mem_of_superset (C.isOpen_carrier.mem_nhds hC)
    intro w hw hw'
    obtain ⟨P⟩ := hw'
    obtain ⟨R⟩ := C.path_of_mem hw hC
    exact hy ⟨P.join R hhom⟩
  have hS : S = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨x,⟨IntrinsicPiecewisePath.constant x (hzero x)⟩⟩
  intro y
  change y ∈ S
  rw [hS]
  exact mem_univ y


namespace ShiftedIntrinsicMetricCollar
variable (C : ShiftedIntrinsicMetricCollar Q)

theorem compare {u v : E} (hu : u ∈ closedBall C.center C.r)
    (hv : v ∈ closedBall C.center C.r) :
    C.m*‖v-u‖ ≤ C.scale * intrinsicPathInfimum Q ((chartAt E C.z).symm u) ((chartAt E C.z).symm v) ∧
      C.scale * intrinsicPathInfimum Q ((chartAt E C.z).symm u) ((chartAt E C.z).symm v) ≤ C.B*‖v-u‖ := by
  have H := intrinsic_shifted_local_length_compare C.hr.le C.hsmall C.hm.le C.hs C.hR
    C.hG C.hb C.hpull hu hv
  dsimp only at H
  rwa [intrinsicPathInfimum_scaled C.hs (C.path_of_closed hu hv)] at H

theorem exit {x y : M} (hx : x ∈ C.carrier)
    (hy : y ∉ (chartAt E C.z).symm '' closedBall C.center C.r)
    (hpath : Nonempty (IntrinsicPiecewisePath Q x y)) :
    C.m*(C.r-‖chartAt E C.z x-C.center‖) ≤ C.scale * intrinsicPathInfimum Q x y := by
  have hsub : closedBall C.center C.r ⊆ closedBall C.center C.R :=
    closedBall_subset_closedBall C.r_lt_R.le
  rw [← intrinsicPathInfimum_scaled C.hs hpath]
  apply le_csInf
  · obtain ⟨P⟩ := hpath
    exact ⟨_,P,mem_univ _,rfl⟩
  · rintro _ ⟨P,_,rfl⟩
    exact P.shifted_exit_length_le C.hm.le C.hs.le (hsub.trans C.hR) (C.hG.mono hsub)
      (fun u hu v => (C.hb u (hsub hu) v).1) (fun u hu => C.hpull u (hsub hu))
      hx le_rfl hy

theorem sep {x y : M} (hx : x ∈ C.carrier)
    (hpath : Nonempty (IntrinsicPiecewisePath Q x y))
    (hd : intrinsicPathInfimum Q x y = 0) : x = y := by
  rcases hx with ⟨u,hu,rfl⟩
  by_cases hy : y ∈ (chartAt E C.z).symm '' closedBall C.center C.r
  · rcases hy with ⟨v,hv,rfl⟩
    have H := (C.compare (ball_subset_closedBall hu) hv).1
    rw [hd,mul_zero] at H
    have hn : ‖v-u‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right H C.hm) (norm_nonneg _)
    have he : v = u := sub_eq_zero.mp (norm_eq_zero.mp hn)
    rw [he]
  · have H := C.exit (x := (chartAt E C.z).symm u) ⟨u,hu,rfl⟩ hy hpath
    rw [hd,mul_zero,(chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le
      (ball_subset_closedBall hu)))] at H
    have hpos : 0 < C.r-‖u-C.center‖ := sub_pos.mpr (by simpa [dist_eq_norm] using hu)
    exact False.elim ((not_lt_of_ge H) (mul_pos C.hm hpos))

end ShiftedIntrinsicMetricCollar


theorem intrinsic_open_iff_of_shifted_collar_cover
    (hcover : ∀ x : M, ∃ C : ShiftedIntrinsicMetricCollar Q, x ∈ C.carrier)
    (hpaths : ∀ x y : M, Nonempty (IntrinsicPiecewisePath Q x y)) (s : Set M) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0,
      ∀ y, intrinsicPathInfimum Q x y < ε → y ∈ s := by
  constructor
  · intro h x hx
    obtain ⟨C,hC⟩ := hcover x
    rcases hC with ⟨u,hu,rfl⟩
    have htarget := C.hR (closedBall_subset_closedBall C.r_lt_R.le (ball_subset_closedBall hu))
    let V := (chartAt E C.z).target ∩ (chartAt E C.z).symm ⁻¹' s
    obtain ⟨δ,hδ,hV⟩ := Metric.isOpen_iff.mp
      ((chartAt E C.z).isOpen_inter_preimage_symm h) u ⟨htarget,hx⟩
    have hmargin : 0 < C.r-‖u-C.center‖ := sub_pos.mpr (by simpa [dist_eq_norm] using hu)
    let a := min δ (C.r-‖u-C.center‖)
    have ha : 0 < a := lt_min hδ hmargin
    refine ⟨C.m*a/C.scale,div_pos (mul_pos C.hm ha) C.hs,?_⟩
    intro y hy
    have hstrict : C.scale * intrinsicPathInfimum Q ((chartAt E C.z).symm u) y < C.m*a := by
      have h' := (lt_div_iff₀ C.hs).mp hy
      linarith
    by_cases hyc : y ∈ (chartAt E C.z).symm '' closedBall C.center C.r
    · rcases hyc with ⟨v,hv,rfl⟩
      have hb := (C.compare (ball_subset_closedBall hu) hv).1
      have hlt : ‖v-u‖ < a := (mul_lt_mul_left C.hm).mp (hb.trans_lt hstrict)
      have hv' : v ∈ ball u δ := by
        rw [mem_ball,dist_eq_norm]
        exact hlt.trans_le (min_le_left _ _)
      exact (hV hv').2
    · have hb := C.exit ⟨u,hu,rfl⟩ hyc (hpaths _ _)
      rw [(chartAt E C.z).right_inv htarget] at hb
      have hcontra := (mul_le_mul_of_nonneg_left (min_le_right δ (C.r-‖u-C.center‖)) C.hm.le).trans hb
      exact False.elim ((not_lt_of_ge hcontra) hstrict)
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε,hε,hεx⟩ := h x hx
    obtain ⟨C,hC⟩ := hcover x
    rcases hC with ⟨u,hu,rfl⟩
    let δ := ε*C.scale/C.B
    have hδ : 0 < δ := div_pos (mul_pos hε C.hs) C.hB
    let W := ball C.center C.r ∩ ball u δ
    have hW : IsOpen W := isOpen_ball.inter isOpen_ball
    have hsub : W ⊆ (chartAt E C.z).target :=
      inter_subset_left.trans (ball_subset_closedBall.trans
        ((closedBall_subset_closedBall C.r_lt_R.le).trans C.hR))
    have hw : u ∈ W := ⟨hu,mem_ball_self hδ⟩
    apply Filter.mem_of_superset
      (((chartAt E C.z).isOpen_image_symm_of_subset_target hW hsub).mem_nhds ⟨u,hw,rfl⟩)
    rintro y ⟨v,hv,rfl⟩
    apply hεx
    have H := (C.compare (ball_subset_closedBall hu) (ball_subset_closedBall hv.1)).2
    have hv' : ‖v-u‖ < δ := by simpa [dist_eq_norm] using hv.2
    have hh : C.B*‖v-u‖ < ε*C.scale := by
      have h' := (lt_div_iff₀ C.hB).mp hv'
      linarith
    have h' := H.trans_lt hh
    exact (mul_lt_mul_left C.hs).mp (by simpa [mul_comm C.scale ε] using h')

/-- The intrinsic metric induces the original topology under a cover of
explicit local metric collars and connectedness. No metric space
structure on the original manifold was assumed. -/
noncomputable def intrinsicMetricSpace_of_shifted_collar_cover [PreconnectedSpace M]
    (hzero : ∀ p, Q p 0 = 0)
    (heven : ∀ p v, Q p (-v) = Q p v)
    (hhom : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v)
    (hcover : ∀ x : M, ∃ C : ShiftedIntrinsicMetricCollar Q, x ∈ C.carrier) :
    MetricSpace M :=
  let hpaths := intrinsic_paths_of_shifted_collar_cover hzero heven hhom hcover
  intrinsicPathMetricSpace hzero heven hhom hpaths
    (intrinsic_open_iff_of_shifted_collar_cover hcover hpaths)
    (fun x y hd => by
      obtain ⟨C,hC⟩ := hcover x
      exact C.sep hC (hpaths x y) hd)


/-- With the constructed metric, each chosen collar is a bi-Lipschitz
coordinate patch, so the chart dimension transfer no longer needs a
separate metric compatibility hypothesis. -/
theorem intrinsicMetricSpace_of_shifted_collar_cover_dimH [PreconnectedSpace M]
    (hzero : ∀ p, Q p 0 = 0)
    (heven : ∀ p v, Q p (-v) = Q p v)
    (hhom : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v)
    (hcover : ∀ x : M, ∃ C : ShiftedIntrinsicMetricCollar Q, x ∈ C.carrier)
    (C : ShiftedIntrinsicMetricCollar Q) (S : Set E) (hS : S ⊆ closedBall C.center C.r) :
    letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover hzero heven hhom hcover
    dimH ((chartAt E C.z).symm '' S) = dimH S := by
  letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover hzero heven hhom hcover
  have hdist (x y : M) : dist x y = intrinsicPathInfimum Q x y := rfl
  apply dimH_image_eq_of_chart (K := Real.toNNReal (C.B/C.scale))
    (L := Real.toNNReal (C.scale/C.m)) (g := chartAt E C.z)
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.coe_toNNReal _ (div_nonneg C.hB.le C.hs.le),dist_comm u v,dist_eq_norm,hdist]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ C.hs).mpr
    simpa only [mul_comm (intrinsicPathInfimum Q _ _) C.scale] using
      (C.compare (hS hu) (hS hv)).2
  · apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [Real.coe_toNNReal _ (div_nonneg C.hs.le C.hm.le),
      (chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le (hS hu))),
      (chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le (hS hv))),
      dist_comm u v,dist_eq_norm,hdist,div_mul_eq_mul_div]
    apply (le_div_iff₀ C.hm).mpr
    simpa [mul_comm] using (C.compare (hS hu) (hS hv)).1
  · exact fun u hu => (chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le (hS hu)))

theorem exists_shiftedIntrinsicMetricCollar_of_positive_pullback {z : M}
    {U : Set E}
    (hU : IsOpen U) (h0 : chartAt E z z ∈ U)
    (hchart : U ⊆ (chartAt E z).target)
    (G : E → E →L[ℝ] E) (hG : ContinuousOn G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ C : ShiftedIntrinsicMetricCollar Q, C.z = z ∧ C.scale = 1 ∧ C.G = G ∧ z ∈ C.carrier := by
  obtain ⟨a,ha,hab⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let R := a/2
  let r := R/4
  have hR : 0 < R := half_pos ha
  have hr : 0 < r := by dsimp [r]; positivity
  have hRU : closedBall (chartAt E z z) R ⊆ U := fun x hx =>
    hab (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self ha)))
  obtain ⟨m,hm,B,hB,hb⟩ := coordinateMetricSpeed_bounds_of_compact_positive
    (isCompact_closedBall (chartAt E z z) R) (hG.mono hRU) (fun x hx => hp x (hRU hx))
  let C : ShiftedIntrinsicMetricCollar Q :=
    { z := z, center := chartAt E z z, R := R, r := r, m := m, B := B, scale := 1,
      hr := hr, hsmall := by dsimp [r]; linarith,
      hm := hm, hB := hB, hs := zero_lt_one, hR := hRU.trans hchart,
      G := G, hG := hG.mono hRU, hb := hb,
      hpull := fun u hu v => by simpa using hpull u (hRU hu) v }
  refine ⟨C,rfl,rfl,rfl,?_⟩
  change z ∈ (chartAt E z).symm '' ball (chartAt E z z) r
  refine ⟨chartAt E z z,mem_ball_self hr,?_⟩
  exact (chartAt E z).left_inv (mem_chart_source E z)

/-- An arbitrary atlas equipped with actual continuous positive metric
pullbacks supplies the collar cover needed for the intrinsic metric theorem. -/
theorem shiftedIntrinsicMetricCollar_cover_of_pullback
        (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hp : ∀ z : M, ∀ x ∈ (chartAt E z).target, ∀ v ≠ 0, 0 < ⟪G z x v,v⟫_ℝ)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∀ z : M, ∃ C : ShiftedIntrinsicMetricCollar Q, z ∈ C.carrier := by
  intro z
  have h0 : chartAt E z z ∈ (chartAt E z).target := by
    exact (chartAt E z).map_source (mem_chart_source E z)
  obtain ⟨C,_,_,_,hzC⟩ := exists_shiftedIntrinsicMetricCollar_of_positive_pullback
    (chartAt E z).open_target h0 (Subset.rfl) (G z) (hG z) (hp z) (hpull z)
  exact ⟨C,hzC⟩

theorem shiftedIntrinsicMetricCollar_cover_of_tangent_positive
        (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∀ z : M, ∃ C : ShiftedIntrinsicMetricCollar Q, z ∈ C.carrier :=
  shiftedIntrinsicMetricCollar_cover_of_pullback G hG
    (fun z x hx => positive_chart_pullback_of_tangent hQ hx (G z) (hpull z x hx)) hpull

noncomputable def intrinsicMetricSpace_of_positive_pullback [PreconnectedSpace M]
        (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) : MetricSpace M :=
  let laws := tangent_quadratic_laws_of_pullback G hpull
  intrinsicMetricSpace_of_shifted_collar_cover laws.1 laws.2.1 laws.2.2
    (shiftedIntrinsicMetricCollar_cover_of_tangent_positive hQ G hG hpull)

/-- The induced intrinsic metric preserves Hausdorff dimension in every
small collar. -/
theorem intrinsicMetricSpace_of_positive_pullback_dimH [PreconnectedSpace M]
        (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (C : ShiftedIntrinsicMetricCollar Q) (S : Set E) (hS : S ⊆ closedBall C.center C.r) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback
      hQ G hG hpull
    dimH ((chartAt E C.z).symm '' S) = dimH S :=
  let laws := tangent_quadratic_laws_of_pullback G hpull
  intrinsicMetricSpace_of_shifted_collar_cover_dimH laws.1 laws.2.1 laws.2.2
    (shiftedIntrinsicMetricCollar_cover_of_tangent_positive hQ G hG hpull) C S hS


theorem chart_shifted_phase_le_of_piecewise_prefix
    (e : PartialHomeomorph M E)
    {o : E} {R r m : ℝ} (hm : 0 ≤ m) (hR : closedBall o R ⊆ e.target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall o R))
    (hT : ContinuousOn T (closedBall o R))
    (hφ : ∀ x ∈ closedBall o R, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hp : ∀ x ∈ closedBall o R, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsy : ∀ x ∈ closedBall o R, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hu : ∀ x ∈ closedBall o R, ⟪G x (T x),T x⟫_ℝ = 1)
    (hlow : ∀ x ∈ closedBall o R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc a b))
    (ha : γ a ∈ e.symm '' ball o R)
    (har : ‖e (γ a)-o‖ ≤ r) {L : ℝ}
    (hmargin : |φ (e (γ b)) - φ (e (γ a))| ≤ m*(R-r))
    (hprefix : ∀ c ∈ Icc a b, MapsTo γ (Icc a c) (e.symm '' closedBall o R) →
      ∃ (n : ℕ) (p : ℕ → E) (P : CoordinatePieces n p),
        p 0 = e (γ a) ∧ p n = e (γ c) ∧
        (∀ i < n, MapsTo (P.γ i) (Icc (P.a i) (P.b i)) (closedBall o R)) ∧
        (∑ i ∈ Finset.range n, ∫ (t : ℝ) in P.a i..P.b i,
          coordinateMetricSpeed (E := E) G (P.γ i t) (P.v i t)) ≤ L) :
    |φ (e (γ b)) - φ (e (γ a))| ≤ L := by
  rcases chart_shifted_ball_first_exit e hR hγ ha with h | ⟨c,hc,_,hpre,_,hn⟩
  · obtain ⟨n,p,P,h₀,h₁,hmap,hL⟩ := hprefix b ⟨hab,le_rfl⟩ h
    have h := P.phase_le_sum hG hT hφ hp hsy hu hmap
    rw [h₀,h₁] at h
    exact h.trans hL
  · obtain ⟨n,p,P,h₀,h₁,hmap,hL⟩ := hprefix c ⟨hc.1.le,hc.2⟩ hpre
    let speed : ℕ → ℝ → ℝ := fun i t ↦ coordinateMetricSpeed (E := E) G (P.γ i t) (P.v i t)
    have hcont (i : ℕ) (hi : i < n) :
        ContinuousOn (speed i) (Icc (P.a i) (P.b i)) := by
      exact (((hG.comp (P.continuous i hi) (hmap i hi)).clm_apply
        (P.velocity i hi)).inner (P.velocity i hi)).sqrt
    have hin (i : ℕ) (hi : i < n) : IntervalIntegrable (speed i) volume (P.a i) (P.b i) :=
      (uIcc_of_le (P.ordered i hi) ▸ hcont i hi).intervalIntegrable
    have hh := P.displacement_le_sum speed hm hin
      (fun i hi t ht ↦ hlow _ (hmap i hi (Ioo_subset_Icc_self ht)) _)
    rw [h₀,h₁] at hh
    apply hmargin.trans (le_trans _ (hh.trans hL))
    apply mul_le_mul_of_nonneg_left _ hm
    have hd := norm_sub_norm_le (e (γ c)-o) (e (γ a)-o)
    rw [show e (γ c)-o-(e (γ a)-o) = e (γ c)-e (γ a) by abel] at hd
    linarith

theorem IntrinsicPiecewisePath.shifted_phase_bound {Q : M → E → ℝ} {x y z : M}
    (P : IntrinsicPiecewisePath Q x y)
    {o : E} {R r m scale : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ scale)
    (hR : closedBall o R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall o R))
    (hT : ContinuousOn T (closedBall o R))
    (hφ : ∀ u ∈ closedBall o R, HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall o R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall o R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall o R, ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall o R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hx : x ∈ (chartAt E z).symm '' ball o R)
    (hxr : ‖chartAt E z x-o‖ ≤ r)
    (hmargin : |φ (chartAt E z y) - φ (chartAt E z x)| ≤ m*(R-r)) :
    |φ (chartAt E z y) - φ (chartAt E z x)| ≤ scale * P.length := by
  have hmar : |φ (chartAt E z (P.path 1)) - φ (chartAt E z (P.path 0))| ≤ m*(R-r) := by
    simpa only [P.start,P.finish] using hmargin
  have hh := chart_shifted_phase_le_of_piecewise_prefix (chartAt E z) hm hR hG hT hφ hp hsy hu hlow
    zero_le_one P.continuous (P.start.symm ▸ hx) (P.start.symm ▸ hxr) hmar
    (fun c hc hpre ↦ P.shifted_chart_prefix hR hc hpre hs hpull)
  simpa only [P.start,P.finish] using hh

theorem intrinsic_shifted_scaled_length_infimum_eq_phase
    {Q : M → E → ℝ} {z : M} {o : E} {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : closedBall o R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall o R))
    (hT : ContinuousOn T (closedBall o R))
    (hφ : ∀ u ∈ closedBall o R, HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall o R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall o R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall o R, ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall o R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {γ : ℝ → E} (hmap : MapsTo γ (Icc 0 1) (closedBall o R))
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 γ t)
    (hstart : γ 0 ∈ ball o R) (hsmall : ‖γ 0-o‖ ≤ r)
    (hmargin : |φ (γ 1) - φ (γ 0)| ≤ m*(R-r))
    (hcost : (∫ t in (0:ℝ)..1, coordinateMetricSpeed G (γ t) (deriv γ t)) =
      |φ (γ 1) - φ (γ 0)|) :
    sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (γ 0))
      ((chartAt E z).symm (γ 1)) ↦ scale * P.length) '' univ) =
      |φ (γ 1) - φ (γ 0)| := by
  obtain ⟨P,hP⟩ := lift_smooth_shifted_coordinate_path hs hR hG hpull hmap hγ
  apply phase_path_cost_infimum _ (φ (γ 1) - φ (γ 0)) _ P (hP.trans hcost)
  intro path
  have h0 := (chartAt E z).right_inv (hR (hmap (by simp : (0:ℝ) ∈ Icc 0 1)))
  have h1 := (chartAt E z).right_inv (hR (hmap (by simp : (1:ℝ) ∈ Icc 0 1)))
  have h0' : (chartAt E z).symm (γ 0) ∈ (chartAt E z).symm '' ball o R :=
    ⟨γ 0,hstart,rfl⟩
  have hh := path.shifted_phase_bound hm hs.le hR hG hT hφ hp hsy hu hlow hpull h0'
    (by simpa only [h0] using hsmall) (by simpa only [h0,h1] using hmargin)
  simpa only [h0,h1] using hh

/-- In particular the exact cost assumption of the preceding theorem is
automatic for a smooth signed unit-speed ray contained in the chart ball,
with either order of endpoints and also coincident endpoints. -/
theorem intrinsic_shifted_scaled_length_infimum_eq_signed_ray
    {Q : M → E → ℝ} {z : M} {o : E} {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : closedBall o R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G (closedBall o R))
    (hT : ContinuousOn T (closedBall o R))
    (hφ : ∀ u ∈ closedBall o R, HasFDerivAt φ (innerSL ℝ (G u (T u))) u)
    (hp : ∀ u ∈ closedBall o R, ∀ v ≠ 0, 0 < ⟪G u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall o R, ∀ v w, ⟪G u v,w⟫_ℝ = ⟪G u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall o R, ⟪G u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall o R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G u v)
    (hpull : ∀ u ∈ closedBall o R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {c V : ℝ → E} {a b : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I)
    (hflow : ∀ t ∈ I, c t ∈ closedBall o R ∧
      ContDiffAt ℝ 1 c t ∧ HasDerivAt c (V t) t ∧ ⟪G (c t) (V t),V t⟫_ℝ = 1)
    (hstart : c a ∈ ball o R) (hsmall : ‖c a-o‖ ≤ r)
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
  have hmap : MapsTo γ (Icc 0 1) (closedBall o R) :=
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
  have hh := intrinsic_shifted_scaled_length_infimum_eq_phase hm hs hR hG hT hφ hp hsy hu hlow hpull
    hmap hγ (hg0.symm ▸ hstart) (hg0.symm ▸ hsmall)
    (by simpa only [hg0,hg1,hφa,hφb] using hmargin)
    (by simpa only [hg0,hg1,hφa,hφb] using hlen)
  let cost : E → E → ℝ := fun x y ↦ sInf ((fun P : IntrinsicPiecewisePath Q
    ((chartAt E z).symm x) ((chartAt E z).symm y) ↦ scale * P.length) '' univ)
  change cost (γ 0) (γ 1) = _ at hh
  change cost (c a) (c b) = _
  simpa only [hg0,hg1,hφa,hφb] using hh


/-- The metric obtained from arbitrary positive chart pullbacks is literally
the original intrinsic path infimum, not an equivalent substitute. -/
theorem intrinsicMetricSpace_of_positive_pullback_dist [PreconnectedSpace M]
    (hQ : ∀ x : M, ∀ v ≠ 0, 0 < Q x v)
    (G : M → E → E →L[ℝ] E)
    (hG : ∀ z : M, ContinuousOn (G z) (chartAt E z).target)
    (hpull : ∀ z : M, ∀ u ∈ (chartAt E z).target, ∀ v : E,
      ⟪G z u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (a b : M) :
    letI : MetricSpace M := intrinsicMetricSpace_of_positive_pullback hQ G hG hpull
    dist a b = intrinsicPathInfimum Q a b := rfl

end Falconer
