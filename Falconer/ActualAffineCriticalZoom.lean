import Falconer.ActualIntrinsicRay
import Falconer.ActualAffineIntrinsicSignedRay
open Set Metric MeasureTheory ChartedSpace Filter
open scoped Manifold InnerProductSpace ContDiff Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
theorem exists_actual_affine_intrinsic_critical_zoom {Gorig : E → E →L[ℝ] E} {U : Set E}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] {z : M} {Q : M → E → ℝ} {scale : ℝ}
    (o:E) (Lnorm:E≃L[ℝ] E) (hs : 0 < scale) (hUchart : (fun u:E=>o+Lnorm u) '' U ⊆ (chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hpull : ∀ u ∈ (fun u:E=>o+Lnorm u) '' U, ∀ v : E,
      ⟪Gorig u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ = ⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : actualMetricAffinePullback Gorig o Lnorm 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C) (hnz : ∃ x : E, ‖x‖ ≠ 0) :
    ∃ d₀ > (0:ℝ), ∃ Ψ : ℝ × (E × E) → ℝ,
      ContDiffOn ℝ ∞ Ψ (Ioo (-d₀) d₀ ×ˢ (O ×ˢ ball (0:E) (1/4))) ∧
      (∀ q ∈ O, ∀ z ∈ ball (0:E) (1/4), Ψ (0,(q,z)) = ⟪z,radialNormalize q⟫_ℝ) ∧
      (∀ e ∈ Ioo (-d₀) d₀, ∀ q q' z, q ∈ O → q' ∈ O → z ∈ ball (0:E) (1/4) →
        radialNormalize q' = radialNormalize q → Ψ (e,(q',z)) = Ψ (e,(q,z))) ∧
      (∀ e ∈ Ioo (-d₀) d₀, ∀ q z, q ∈ O → -q ∈ O → z ∈ ball (0:E) (1/4) →
        Ψ (e,(-q,z)) = -Ψ (e,(q,z))) ∧
      ∀ e ∈ Ioo 0 d₀, ∃ r > (0:ℝ), r = e/80 ∧
      ∃ Φ : E × E → ℝ, ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*r)) ∧
      (∀ q x, q ∈ O → x ∈ ball (0:E) (9*r) → Φ (q,x) = e * Ψ (e,(q,e⁻¹ • x))) ∧
      (∀ q q' x, q ∈ O → q' ∈ O → x ∈ ball (0:E) (9*r) →
        radialNormalize q' = radialNormalize q → Φ (q',x) = Φ (q,x)) ∧
      (∀ q x, q ∈ O → -q ∈ O → x ∈ ball (0:E) (9*r) →
        Φ (-q,x) = -Φ (q,x)) ∧
      ∀ q ∈ O, ‖q‖ = 1 → ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
        fderiv ℝ (fun u ↦ Φ (u,y) - Φ (u,x)) q = 0 →
        sInf ((fun p : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y)) ↦ scale * p.length) '' univ) =
          |Φ (q,y) - Φ (q,x)| := by
  let G := actualMetricAffinePullback Gorig o Lnorm
  obtain ⟨δ,hδ,ρ,hρ,φ,P,T,R,hφ,hP,hT,hinv,hodd,⟨ψ,hψ,hφψ,hflat,hψinv,hψodd⟩,H⟩ :=
    exists_actual_metricPhase hU hG hp hsym h0 hG0 hC hC₀ hO hOC (S := 1) zero_lt_one hnz
  obtain ⟨b,hb,hbU,hbs⟩ := exists_normalized_metric_speed_collar hU h0 hG.continuousOn hG0
  obtain ⟨d,hd,hfoot⟩ := exists_uniform_physicalMetricFootprint_injOn hU hG hp h0 hG0 hC hC₀
  let d₀ := min δ (min b d)
  have hd₀ : 0 < d₀ := lt_min hδ (lt_min hb hd)
  let W₀ : ℝ × (E × E) → MetricPhaseInput E := fun u ↦ ((u.1,u.2.1),u.2.2)
  let Ψ := ψ ∘ W₀
  have hW₀ : ContDiff ℝ ∞ W₀ := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hleδ : d₀ ≤ δ := min_le_left _ _
  have hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-d₀) d₀ ×ˢ (O ×ˢ ball (0:E) (1/4))) := by
    apply hψ.comp hW₀.contDiffOn
    intro w hw
    exact ⟨⟨⟨(neg_le_neg hleδ).trans_lt hw.1.1, hw.1.2.trans_le hleδ⟩,hw.2.1⟩,hw.2.2⟩
  have hinterval : Ioo (-d₀) d₀ ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hleδ) hleδ
  refine ⟨d₀,hd₀,Ψ,hΨ,?_,?_,?_,?_⟩
  · intro q hq z hz
    exact hflat q z ⟨⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hq⟩,hz⟩
  · intro e he q q' z hq hq' hz heq
    exact hψinv e q q' z ⟨⟨hinterval he,hq⟩,hz⟩ ⟨⟨hinterval he,hq'⟩,hz⟩ heq
  · intro e he q z hq hq' hz
    exact hψodd e q z ⟨⟨hinterval he,hq⟩,hz⟩ ⟨⟨hinterval he,hq'⟩,hz⟩
  · intro e he'
    have he : 0 < e := he'.1
    have heδ : e < δ := he'.2.trans_le hleδ
    have heb : e ≤ b := he'.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hed : e ≤ d := he'.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    let L := e/8
    let r := L/10
    have hL : 0 < L := by dsimp [L]; positivity
    have hr : 0 < r := by dsimp [r]; positivity
    have hrL : r < L := by dsimp [r]; linarith
    have h9 : 9*r < L := by dsimp [r]; linarith
    let A := (Ioo (-δ) δ ×ˢ O) ×ˢ ball (0:E) (1/4)
    let B := closedBall (0:E) L
    have hBL : B ⊆ closedBall (0:E) b :=
      closedBall_subset_closedBall (by dsimp [L]; linarith)
    have hBU : B ⊆ U := hBL.trans hbU
    let W : E × E → MetricPhaseInput E := fun u ↦ ((e,u.1),e⁻¹ • u.2)
    let Φ : E × E → ℝ := φ ∘ W
    have hW : ContDiff ℝ ∞ W :=
      (contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _)
    have hm : MapsTo W (O ×ˢ B) A := by
      rintro ⟨q,x⟩ hx
      have hqn : q ∈ O := hx.1
      have hxn : ‖x‖ ≤ L := by simpa [B] using hx.2
      refine ⟨⟨⟨by linarith,heδ⟩,hqn⟩,?_⟩
      change e⁻¹ • x ∈ ball (0:E) (1/4)
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
      calc
        _ ≤ e⁻¹ * L := mul_le_mul_of_nonneg_left hxn (inv_nonneg.mpr he.le)
        _ = 1/8 := by dsimp only [L]; field_simp [he.ne']
        _ < 1/4 := by norm_num
    have hcont : ContDiffOn ℝ ∞ Φ (O ×ˢ B) := hφ.comp hW.contDiffOn hm
    have hx' (x : E) : e • (e⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
    refine ⟨r,hr,(by dsimp [r,L]; ring),Φ,hcont.mono (by
      intro u hu; exact ⟨hu.1,ball_subset_closedBall (ball_subset_ball h9.le hu.2)⟩),?_,?_,?_,?_⟩
    · intro q x hq hx
      have hxB : x ∈ B := ball_subset_closedBall (ball_subset_ball h9.le hx)
      exact hφψ (W (q,x)) (hm ⟨hq,hxB⟩)
    · intro q q' x hq hq' hx hnorm
      have hxB : x ∈ B := ball_subset_closedBall (ball_subset_ball h9.le hx)
      exact hinv e q q' (e⁻¹ • x) (@hm (q,x) ⟨hq,hxB⟩) (@hm (q',x) ⟨hq',hxB⟩) hnorm
    · intro q x hq hq' hx
      have hxB : x ∈ B := ball_subset_closedBall (ball_subset_ball h9.le hx)
      exact hodd e q (e⁻¹ • x) (@hm (q,x) ⟨hq,hxB⟩) (@hm (-q,x) ⟨hq',hxB⟩)
    · intro q hq hq1 x hx y hy hcrit
      let Wx := W (q,x)
      let Wy := W (q,y)
      have hxB : x ∈ B := closedBall_subset_closedBall hrL.le hx
      have hyB : y ∈ B := closedBall_subset_closedBall hrL.le hy
      obtain ⟨_,hbx,hposx,_,_,hflowx,_,_,hangx,hpx⟩ := H Wx (hm ⟨hq,hxB⟩)
      obtain ⟨_,hby,hposy,_,_,_,_,_,hangy,hpy⟩ := H Wy (hm ⟨hq,hyB⟩)
      have hpb (p : E) (h : ‖p‖ ≤ |e| *(1:ℝ)) : p ∈ closedBall (0:E) d := by
        rw [abs_of_pos he,mul_one] at h
        exact mem_closedBall.mpr (by simpa only [dist_zero_right] using h.trans hed)
      have hPeq : P Wy = P Wx := by
        apply metricPhase_pair_critical_same_foot
          (c := fun p ↦ metricFootprintFactor G p (radialNormalize q))
          (K := closedBall (0:E) d)
        · exact hangy hq1
        · exact hangx hq1
        · exact hcrit
        · exact hfoot q (hOC hq)
        · exact hpb _ hpy
        · exact hpb _ hpx
      let J := Ioo (-2*ρ) (2*ρ)
      let c : ℝ → E × E := fun t ↦ R (t,(P Wx,movingMetricNormal (G (P Wx)).inverse (radialNormalize q)))
      let a := Φ (q,x)
      let b' := Φ (q,y)
      have haJ : a ∈ J := by
        have hh := abs_lt.mp (show |φ Wx| < 2*ρ from hbx.trans_lt (by linarith))
        exact ⟨by change (-2)*ρ < φ Wx; linarith [hh.1],hh.2⟩
      have hbJ : b' ∈ J := by
        have hh := abs_lt.mp (show |φ Wy| < 2*ρ from hby.trans_lt (by linarith))
        exact ⟨by change (-2)*ρ < φ Wy; linarith [hh.1],hh.2⟩
      have hxa : (c a).1 = x := hposx.trans (hx' x)
      have hyb : (c b').1 = y := by
        change (R (φ Wy,(P Wx,movingMetricNormal (G (P Wx)).inverse (radialNormalize q)))).1 = y
        rw [← hPeq]
        exact hposy.trans (hx' y)
      let V : E → E := fun z ↦ T (W (q,z))
      let f : E → ℝ := fun z ↦ Φ (q,z)
      have hV : ContinuousOn V B :=
        hT.continuousOn.comp ((hW.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn)
          (fun z hz ↦ hm ⟨hq,hz⟩)
      have hf (z : E) (hz : z ∈ B) : HasFDerivAt f (innerSL ℝ (G z (V z))) z := by
        have hh := (H (W (q,z)) (hm ⟨hq,hz⟩)).2.2.2.2.2.2.2.1 he.ne'
        change HasFDerivAt f (innerSL ℝ (G (e • (e⁻¹ • z)) (V z))) (e • (e⁻¹ • z)) at hh
        rwa [hx'] at hh
      have hu (z : E) (hz : z ∈ B) : ⟪G z (V z),V z⟫_ℝ = 1 := by
        obtain ⟨_,hτ,hz',hv',_,hflow,_,_,_,_⟩ := H (W (q,z)) (hm ⟨hq,hz⟩)
        have hτ' := abs_lt.mp (hτ.trans_lt (by linarith : ρ < 2*ρ))
        have hh := (hflow _ ⟨by linarith [hτ'.1],hτ'.2⟩).2.2.2
        rw [hz',hv',hx'] at hh
        exact hh
      have hxnr : ‖x‖ ≤ r := by simpa using hx
      have hynr : ‖y‖ ≤ r := by simpa using hy
      have hbound := coordinateMetricPhase_increment_le_euclidean (convex_closedBall (0:E) L)
        (by norm_num : (0:ℝ) ≤ 2) hf (fun z hz ↦ hp z (hBU hz))
        (fun z hz ↦ hsym z (hBU hz)) hu (fun z hz v ↦ (hbs z (hBL hz) v).2) hxB hyB
      have hmargin : |b'-a| < (1/2:ℝ)*(L-r) := by
        change |f y - f x| < _
        linarith [norm_sub_le y x]
      have hcflow (t : ℝ) (ht : t ∈ J) :
          HasDerivAt (fun t ↦ (c t).1) (c t).2 t ∧
          DifferentiableAt ℝ (fun t ↦ (c t).2) t ∧
          ⟪G (c t).1 (c t).2,(c t).2⟫_ℝ = 1 :=
        ⟨(hflowx t ht).2.1,(hflowx t ht).2.2.1.differentiableAt,(hflowx t ht).2.2.2⟩
      have hcn (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 (fun s ↦ (c s).1) t := by
        apply contDiffAt_one_iff.mpr
        refine ⟨fun s ↦ ContinuousLinearMap.smulRightL ℝ ℝ E 1 (c s).2,
          J,(isOpen_Ioo.mem_nhds ht),?_,fun s hs ↦ (hcflow s hs).1.hasFDerivAt⟩
        exact (ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp_continuousOn
          (fun s hs ↦ (hcflow s hs).2.1.continuousAt.continuousWithinAt)
      have hstart : x ∈ ball (0:E) L := mem_ball.mpr (by rw [dist_zero_right]; exact hxnr.trans_lt hrL)
      have hstay := signed_unit_ray_stays_in_ball (convex_Ioo _ _) haJ hbJ
        (by norm_num) hrL hcflow (fun z hz v ↦ (hbs z (hBL hz) v).1)
        (by rw [hxa]; exact hxnr) (by rw [hyb]; exact hynr) hmargin
      have hJI : uIcc a b' ⊆ J := (convex_Ioo (-2*ρ) (2*ρ)).ordConnected.uIcc_subset haJ hbJ
      have hBphys := image_mono (f:=fun u:E=>o+Lnorm u) hBU
      have hvalue := intrinsic_affine_scaled_length_infimum_eq_signed_ray o Lnorm
        (Q := Q) (z := z) (G := Gorig) (φ := f) (T := V)
        (m := (1/2:ℝ)) (by norm_num) hs (hBphys.trans hUchart)
        (hGorig.mono hBphys) (hG.continuousOn.mono hBU) hV hf
        (fun z hz ↦ hp z (hBU hz)) (fun z hz ↦ hsym z (hBU hz)) hu
        (fun z hz v ↦ (hbs z (hBL hz) v).1) (fun u hu v ↦ hpull u (hBphys hu) v)
        (c := fun t ↦ (c t).1) (V := fun t ↦ (c t).2)
        (convex_Icc _ _) left_mem_uIcc right_mem_uIcc
        (fun t ht ↦ ⟨ball_subset_closedBall (hstay ht),hcn t (hJI ht),
          (hcflow t (hJI ht)).1,(hcflow t (hJI ht)).2.2⟩)
        (by change (c a).1 ∈ ball (0:E) L; rw [hxa]; exact hstart)
        (by change ‖(c a).1‖ ≤ r; rw [hxa]; exact hxnr) hmargin.le
        (by change f (c a).1 = a; rw [hxa])
        (by change f (c b').1 = b'; rw [hyb])
      change sInf ((fun p : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm (c a).1))
        ((chartAt E z).symm (o+Lnorm (c b').1)) ↦ scale * p.length) '' univ) = |b'-a| at hvalue
      rwa [hxa,hyb] at hvalue

end Falconer
