import Falconer.UniformFrameThresholds

open Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

theorem gnomonic_derivative_bound [FiniteDimensional ℝ V] (e : E)
    (T : V →ₗᵢ[ℝ] E) (r : ℝ) :
    ∃ M ≥ (1 : ℝ), ∀ u ∈ closedBall (0 : V) r, ‖fderiv ℝ (gnomonicChart e T) u‖ ≤ M := by
  have hcont := ((gnomonicChart_contDiff e T).continuous_fderiv (by simp)).norm
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : V) r).bddAbove_image hcont.continuousOn
  exact ⟨max M 1,le_max_right _ _,fun u hu => (hM (mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩

theorem fixedFrame_chart_gradient_lower
    (e : E) (T : V →ₗᵢ[ℝ] E) {f : E → ℝ} {r M : ℝ}
    (hM : 1 ≤ M) (hD : ∀ u ∈ closedBall (0 : V) r, ‖fderiv ℝ (gnomonicChart e T) u‖ ≤ M)
    (hf : ∀ u ∈ closedBall (0 : V) r, DifferentiableAt ℝ f (gnomonicChart e T u))
    (hF : ContDiff ℝ ∞ (f ∘ gnomonicChart e T))
    (G : V → V) (hG : G = fun u => (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ (f ∘ gnomonicChart e T) u))
    (hH : ∀ u ∈ closedBall (0 : V) r, ‖fderiv ℝ G u + 1‖ ≤ (1/2 : ℝ))
    {z u : V} (hz : z ∈ closedBall (0 : V) r) (hu : u ∈ closedBall (0 : V) r)
    (hzero : G z = 0) :
    ‖gnomonicChart e T u - gnomonicChart e T z‖ ≤
      (2*M*M)*‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f (gnomonicChart e T u))‖ := by
  have hGc : ContDiff ℝ ∞ G := by
    rw [hG]
    exact (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
      (hF.fderiv_right (by simp))
  have hdist := (distance_bounds_of_derivative_perturbation
    (convex_closedBall (0 : V) r) (-ContinuousLinearMap.id ℝ V) 1 (1/2 : ℝ)
    (fun x _ => ((hGc.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => by simpa only [sub_neg_eq_add] using hH x hx)
    (fun x => by simp) hz hu).1
  rw [hzero,sub_zero] at hdist
  have hnorm := gnomonic_gradient_norm_le_ambient e T u (hf u hu)
  rw [← show G u = _ from congrFun hG u] at hnorm
  have hc := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => ((gnomonicChart_contDiff e T).differentiable (by simp)) x)
    hD hz hu
  have hnn : 0 ≤ M := by linarith
  calc
    _ ≤ M * ‖u-z‖ := hc
    _ ≤ M * (2*‖G u‖) := mul_le_mul_of_nonneg_left (by linarith) hnn
    _ ≤ M * (2*(M * ‖(InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ f (gnomonicChart e T u))‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hnorm.trans (mul_le_mul_of_nonneg_right (hD u hu) (norm_nonneg _))) (by norm_num)) hnn
    _ = _ := by ring

theorem flatChord_remote_gradient_lower {θ w g : E} (hθ : ‖θ‖ = 1) (hw : ‖w‖ = 1)
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hp : b ≤ ‖w-θ‖) (hm : b ≤ ‖w+θ‖)
    (hG : ‖g - flatChordTest θ w‖ ≤ b/4) : b/4 ≤ ‖g‖ := by
  have hs := flatChordTest_sq_lower hθ hw hb.le hp hm
  have hs₁ : b^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb₁) hb.le]
  have hs₂ : b^2/4 ≤ ‖flatChordTest θ w‖^2 := by
    have h := mul_le_mul_of_nonneg_left (show (1/4 : ℝ) ≤ 1-b^2/4 by linarith) (sq_nonneg b)
    nlinarith
  have hfloor : b/2 ≤ ‖flatChordTest θ w‖ := by
    by_contra! hn
    have hh := sq_lt_sq' (show -(b/2) < ‖flatChordTest θ w‖ by linarith [norm_nonneg (flatChordTest θ w)]) hn
    nlinarith
  have ht := norm_sub_norm_le (flatChordTest θ w) g
  rw [norm_sub_rev] at ht
  linarith

theorem zoomSegmentAngular_growth_of_fixedCap
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ ε s : ℝ} {y θ e : E}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (ε,(q₁,x)) = Ψ (ε,(q₂,x)))
    (hodd : ∀ q ∈ O, -q ∈ O → ∀ x ∈ R, Ψ (ε,(-q,x)) = -Ψ (ε,(q,x)))
    (hε : ε ∈ Ioo (-δ) δ) (hy : y ∈ R) (hy' : y + s • θ ∈ R)
    (he : ‖e‖ = 1) (hθ : ‖θ‖ = 1)
    (T : V →ₗᵢ[ℝ] E) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    {b : V} {r ρ : ℝ} (hρ : 0 < ρ)
    (hb : b ∈ ball (0 : V) r)
    (hρ₁ : ρ ≤ 1)
    (hρe : ρ + ‖θ-e‖ ≤ 1/2) (hsmall : (8/7 : ℝ) * (ρ + ‖θ-e‖) < r)
    (herror : ∀ w, ‖w‖ = 1 →
      ‖zoomAngularGradient Ψ ε ((w,y),(s,θ)) - (θ - ⟪θ,w⟫_ℝ • w)‖ ≤ ρ/4)

    {M : ℝ} (hM : 1 ≤ M)
    (hD : ∀ u ∈ closedBall (0 : V) r, ‖fderiv ℝ (gnomonicChart e T) u‖ ≤ M)
    (hF : ContDiff ℝ ∞ (zoomSegmentAngular Ψ ε y s θ ∘ gnomonicChart e T))
    (hH : ∀ u ∈ closedBall (0 : V) r, ‖fderiv ℝ
      (fixedFrameZoomGradient Ψ e T ε (y,s,θ)) u + 1‖ ≤ (1/2 : ℝ))
    (hzero : fderiv ℝ (zoomSegmentAngular Ψ ε y s θ ∘ gnomonicChart e T) b = 0) :
    ∀ w, ‖w‖ = 1 →
      min ‖w - gnomonicChart e T b‖ ‖w + gnomonicChart e T b‖ ≤
      (max (2*M*M) (8/ρ))*‖zoomAngularGradient Ψ ε ((w,y),(s,θ))‖ := by
  let f := zoomSegmentAngular Ψ ε y s θ
  let G := fun w => zoomAngularGradient Ψ ε ((w,y),(s,θ))
  obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  have hd (w : E) (hw : w ∈ O) : DifferentiableAt ℝ f w := by
    have hm : MapsTo (fun w : E => (ε,((w,y),(s,θ)))) O
        (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) := fun q hq => ⟨hε,hq,hy,hy'⟩
    have hs : ContDiff ℝ ∞ (fun w : E => (ε,((w,y),(s,θ)))) :=
      contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    exact ((hZ.comp hs.contDiffOn hm).contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y + (t*s) • θ ∈ R := by
    have hc := hcR hy hy' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hc
    simpa only [mul_smul] using hc
  have hGeq (w : E) : G w = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f w) := rfl

  have hp (w : E) (hw : ‖w‖ = 1) (hwc : ‖w-θ‖ ≤ ρ) :
      ‖w - gnomonicChart e T b‖ ≤ (2*M*M)*‖G w‖ := by
    obtain ⟨u,hu,huw⟩ := fixedFrame_coord_of_moving_chord e T he ho honto hw
      (le_refl ‖θ-e‖) hwc (by linarith) (by rwa [add_comm])
    rw [← huw]
    exact fixedFrame_chart_gradient_lower e T hM hD
      (fun u _ => hd _ (hSphere _ (norm_gnomonicChart e T he ho u))) hF
      (fixedFrameZoomGradient Ψ e T ε (y,s,θ)) rfl hH
      (ball_subset_closedBall hb) (ball_subset_closedBall hu)
      (by change (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (zoomSegmentAngular Ψ ε y s θ ∘ gnomonicChart e T) b) = 0; rw [hzero,map_zero])
  have heven (w : E) (hw : ‖w‖ = 1) : G (-w) = G w := by
    have hwO := hSphere w hw
    have hmO := hSphere (-w) (by simpa only [norm_neg] using hw)
    have hneg : (fun v => f (-v)) =ᶠ[𝓝 w] (fun v => -f v) := by
      filter_upwards [hO.mem_nhds hwO, (continuous_neg.continuousAt (x := w)).eventually_mem
        (hO.mem_nhds hmO)] with z hz hzn
      exact zoomSegmentPhase_neg_pole hO hR hΨ (hodd z hz hzn) hε hz hzn hseg
    rw [hGeq,hGeq,angular_fderiv_even_of_locally_odd (hd w hwO) (hd (-w) hmO) hneg]
  intro w hw
  change _ ≤ _ * ‖G w‖
  by_cases hwp : ‖w-θ‖ ≤ ρ
  · exact (min_le_left _ _).trans ((hp w hw hwp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  by_cases hwm : ‖w+θ‖ ≤ ρ
  · have hh : ‖-w - θ‖ ≤ ρ := by rwa [show -w - θ = -(w+θ) by abel,norm_neg]
    have h := hp (-w) (by simpa using hw) hh
    rw [heven w hw,show -w - gnomonicChart e T b = -(w + gnomonicChart e T b) by abel,norm_neg] at h
    exact (min_le_right _ _).trans (h.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hn := flatChord_remote_gradient_lower hθ hw hρ hρ₁ (le_of_not_ge hwp) (le_of_not_ge hwm)
    (herror w hw)
  have htwo : ‖w - gnomonicChart e T b‖ ≤ 2 := by
    calc
      _ ≤ ‖w‖ + ‖gnomonicChart e T b‖ := norm_sub_le _ _
      _ = 2 := by rw [hw,norm_gnomonicChart e T he ho]; norm_num
  have hscale : 2 ≤ (8/ρ)*‖G w‖ := by
    have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8/ρ by positivity)
    rw [show (8/ρ)*(ρ/4) = 2 by field_simp [hρ.ne'] <;> norm_num] at h
    exact h
  exact (min_le_left _ _).trans (htwo.trans (hscale.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))

theorem uniform_zoomSegment_twoCap_growth
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ R,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1 + p.2.1 • p.2.2 ∈ R)
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :

    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ a, |a| < ε → ∀ p ∈ K, ∃ q : E, ‖q‖ = 1 ∧
      0 < zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 q ∧
      (∀ w, ‖w‖ = 1 → (zoomAngularGradient Ψ a ((w,p.1),(p.2.1,p.2.2)) = 0 ↔
        w = q ∨ w = -q)) ∧
      (∀ w, ‖w‖ = 1 → min ‖w-q‖ ‖w+q‖ ≤ C * ‖zoomAngularGradient Ψ a ((w,p.1),(p.2.1,p.2.2))‖) := by
  classical
  obtain ⟨S,T,r,ρ,b,hb,hcover,hpatch⟩ :=
    exists_finite_fixed_direction_cover_margins (E := E) n (η := 1/4) (by norm_num)

  choose M hM hMb using fun q : sphere (0 : E) 1 => gnomonic_derivative_bound q.1 (T q) (r q)
  let N := max 1 (∑ q ∈ S, max (M q) 0)
  have hN : 1 ≤ N := le_max_left _ _
  have hNbound (q) (hq : q ∈ S) : M q ≤ N := by
    have hsum := Finset.single_le_sum (f := fun v => max (M v) 0)
      (fun v _ => le_max_right _ _) hq
    exact (le_max_left _ _).trans (hsum.trans (le_max_right _ _))
  let C := max (2*N*N) (8/b)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 8/b) (le_max_right _ _)
  have hnorm (q : sphere (0 : E) 1) : ‖q.1‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using q.2
  obtain ⟨εH,hεH,HH⟩ := finite_fixedFrameZoom_uniform_hessian S (fun q => q.1) T r
    (fun q _ => hnorm q) (fun q hq => (hpatch q hq).2.2.2.2.2.1)
    hδ hO hR hcR hΨ hflat hSphere hK hends (η := 1/4) (by norm_num)
  let η := min (1/2 : ℝ) (b^2/8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηb : 4*η < b^2 := by
    have : η ≤ b^2/8 := min_le_right _ _
    nlinarith [sq_pos_of_ne_zero hb.ne']
  obtain ⟨εV,hεV,HV⟩ := zoomSegmentAngular_uniform_flat_value hδ hO hR hcR hΨ hflat
    hSphere hK hends hη
  obtain ⟨εG,hεG,HG⟩ := zoomSegmentAngular_uniform_flat_gradient hδ hO hR hcR hΨ hflat
    hSphere hK hends (show 0 < b/4 by positivity)
  let ε := min δ (min εH (min εV εG))
  refine ⟨C,hCpos,ε,lt_min hδ (lt_min hεH (lt_min hεV hεG)),fun a ha p hp => ?_⟩
  have haδ : a ∈ Ioo (-δ) δ := abs_lt.mp (ha.trans_le (min_le_left _ _))
  have haH : |a| < εH := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haV : |a| < εV := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haG : |a| < εG := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q,hq,hqθ⟩ := hcover _ (hunit p hp)
  obtain ⟨hr,hρ,hbρ,hρ₁,hρr,ho,honto,hcap⟩ := hpatch q hq
  obtain ⟨hsize,hmargin,hHflat⟩ := hcap _ (ball_subset_closedBall hqθ)
  let f := zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2
  have hC : ContinuousOn f (sphere (0 : E) 1) := by
    obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
    let M : E → ℝ × AngularSegmentInput E := fun w => (a,((w,p.1),p.2))
    have hM : Continuous M := continuous_const.prodMk ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    exact hZ.continuousOn.comp hM.continuousOn (fun w hw =>
      ⟨haδ,hSphere w (by simpa only [mem_sphere,dist_zero_right] using hw),(hends p hp).1,(hends p hp).2⟩)
  obtain ⟨z,hz,hpos,hstat⟩ := exists_fixedFrameZoom_positive_root Ψ a p q.1 (T q)
    (hnorm q) (hunit p hp) ho honto hb hη₁ hηb hsize hmargin hC
    (fun w hw => (HV a haV p hp w hw).le)
  have hF := fixedFrameZoom_contDiff_slice hδ hO hR hcR hΨ hflat hSphere
    haδ p (hends p hp) q.1 (T q) (hnorm q) ho
  have hh (u) (hu : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r q)) :
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ q.1 (T q) a p) u + 1‖ ≤ (1/2 : ℝ) := by
    have h₁ := HH a haH q hq p hp u hu
    have h₂ := hHflat u hu
    let A := fderiv ℝ (fixedFrameZoomGradient Ψ q.1 (T q) a p) u
    let B := fderiv ℝ (fixedFrameGradient q.1 (T q) p.2.2) u
    change ‖A + 1‖ ≤ _
    calc
      ‖A + 1‖ = ‖(A-B)+(B+1)‖ := by congr 1; abel
      _ ≤ ‖A-B‖+‖B+1‖ := norm_add_le _ _
      _ ≤ 1/2 := by linarith

  have huniq := fixedFrameZoom_stationary_unique Ψ a p q.1 (T q) hF
    (show (1/2 : ℝ) < 1 by norm_num) (fun u hu => hh u (ball_subset_closedBall hu)) hz hstat
  refine ⟨gnomonicChart q.1 (T q) z,norm_gnomonicChart q.1 (T q) (hnorm q) ho z,hpos,?_,?_⟩
  · exact zoomSegmentAngular_twoCritical_of_fixedCap hδ hO hR hcR hΨ hflat hSphere
      (hinv a haδ) (hodd a haδ) haδ (hends p hp).1 (hends p hp).2
      (hnorm q) (hunit p hp) (T q) ho honto hb hz hsize hmargin
      (fun w hw => (HG a haG p hp w hw).le) huniq
  · exact zoomSegmentAngular_growth_of_fixedCap hδ hO hR hcR hΨ hflat hSphere
      (hinv a haδ) (hodd a haδ) haδ (hends p hp).1 (hends p hp).2
      (hnorm q) (hunit p hp) (T q) ho honto hb hz
      (by linarith [norm_nonneg (p.2.2-q.1),hsize]) hsize hmargin
      (fun w hw => (HG a haG p hp w hw).le) hN
      (fun u hu => (hMb q u hu).trans (hNbound q hq)) hF hh hstat

end Falconer
