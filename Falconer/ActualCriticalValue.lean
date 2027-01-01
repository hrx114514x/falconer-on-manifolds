import Falconer.ActualMetricPhase
import Falconer.MetricFootprintInjective
import Falconer.MetricSpeedComparison

/-! The actual angular critical values on a common coordinate ball.
The cost here is the infimum over C¹ coordinate competitors; the manifold
path class bridge is not asserted. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A single smooth zoom family supplies the calibrated coordinate phases
at every sufficiently small positive zoom. The zoom can thus be chosen
after compact-uniform derivative estimates on the same family. -/
theorem exists_actual_coordinate_critical_zoom {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C) (hnz : ∃ x : E, ‖x‖ ≠ 0) :
    ∃ d₀ > (0:ℝ), ∃ Ψ : ℝ × (E × E) → ℝ,
      ContDiffOn ℝ ∞ Ψ (Ioo (-d₀) d₀ ×ˢ (O ×ˢ ball (0:E) (1/4))) ∧
      (∀ q ∈ O, ∀ z ∈ ball (0:E) (1/4), Ψ (0,(q,z)) = ⟪z,radialNormalize q⟫_ℝ) ∧
      (∀ e ∈ Ioo (-d₀) d₀, ∀ q q' z, q ∈ O → q' ∈ O → z ∈ ball (0:E) (1/4) →
        radialNormalize q' = radialNormalize q → Ψ (e,(q',z)) = Ψ (e,(q,z))) ∧
      (∀ e ∈ Ioo (-d₀) d₀, ∀ q z, q ∈ O → -q ∈ O → z ∈ ball (0:E) (1/4) →
        Ψ (e,(-q,z)) = -Ψ (e,(q,z))) ∧
      ∀ e ∈ Ioo 0 d₀, ∃ r > (0:ℝ), r = e/72 ∧
      ∃ Φ : E × E → ℝ, ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*r)) ∧
      (∀ q x, q ∈ O → x ∈ ball (0:E) (9*r) → Φ (q,x) = e * Ψ (e,(q,e⁻¹ • x))) ∧
      (∀ q q' x, q ∈ O → q' ∈ O → x ∈ ball (0:E) (9*r) →
        radialNormalize q' = radialNormalize q → Φ (q',x) = Φ (q,x)) ∧
      (∀ q x, q ∈ O → -q ∈ O → x ∈ ball (0:E) (9*r) →
        Φ (-q,x) = -Φ (q,x)) ∧
      ∀ q ∈ O, ‖q‖ = 1 → ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
        fderiv ℝ (fun u ↦ Φ (u,y) - Φ (u,x)) q = 0 →
        sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G x y))) =
          |Φ (q,y) - Φ (q,x)| := by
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
    let r := L/9
    have hL : 0 < L := by dsimp [L]; positivity
    have hr : 0 < r := by dsimp [r]; positivity
    have hrL : r < L := by dsimp [r]; linarith
    have h9 : 9*r = L := by dsimp [r]; ring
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
      intro u hu; exact ⟨hu.1,ball_subset_closedBall (by simpa only [h9] using hu.2)⟩),?_,?_,?_,?_⟩
    · intro q x hq hx
      have hxB : x ∈ B := ball_subset_closedBall (by simpa only [h9] using hx)
      exact hφψ (W (q,x)) (hm ⟨hq,hxB⟩)
    · intro q q' x hq hq' hx hnorm
      have hxB : x ∈ B := ball_subset_closedBall (by simpa only [h9] using hx)
      exact hinv e q q' (e⁻¹ • x) (@hm (q,x) ⟨hq,hxB⟩) (@hm (q',x) ⟨hq',hxB⟩) hnorm
    · intro q x hq hq' hx
      have hxB : x ∈ B := ball_subset_closedBall (by simpa only [h9] using hx)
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
      have hmargin := metricPhase_gap_le_exit_margin (convex_closedBall (0:E) L) hf
        (fun z hz ↦ hp z (hBU hz)) (fun z hz ↦ hsym z (hBU hz)) hu
        (fun z hz v ↦ (hbs z (hBL hz) v).2) hxB hyB hxnr hynr h9.le
      have hstart : x ∈ ball (0:E) L := mem_ball.mpr (by rw [dist_zero_right]; exact hxnr.trans_lt hrL)
      have hvalue := coordinateMetricPhase_infimum_eq_signed_gap
        (G := G) (φ := f) (T := V) (m := (1/2:ℝ)) (by norm_num) (hG.continuousOn.mono hBU)
        hV hf (fun z hz ↦ hp z (hBU hz)) (fun z hz ↦ hsym z (hBU hz)) hu
        (fun z hz v ↦ (hbs z (hBL hz) v).1)
        (c := fun t ↦ (c t).1) (V := fun t ↦ (c t).2) (convex_Ioo _ _) haJ hbJ
        (fun t ht ↦ ⟨(hflowx t ht).2.1, (hflowx t ht).2.2.1.differentiableAt,(hflowx t ht).2.2.2⟩)
        (by change (c a).1 ∈ ball (0:E) L; rwa [hxa])
        (by change ‖(c a).1‖ ≤ r; rwa [hxa]) hmargin
        (by change f (c a).1 = a; rw [hxa])
        (by change f (c b').1 = b'; rw [hyb])
      change sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G (c a).1 (c b').1))) =
        |b'-a| at hvalue
      rwa [hxa,hyb] at hvalue

theorem exists_actual_coordinate_critical_phase {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C) (hnz : ∃ x : E, ‖x‖ ≠ 0) :
    ∃ r > (0:ℝ), ∃ Φ : E × E → ℝ, ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*r)) ∧
      (∀ q q' x, q ∈ O → q' ∈ O → x ∈ ball (0:E) (9*r) →
        radialNormalize q' = radialNormalize q → Φ (q',x) = Φ (q,x)) ∧
      (∀ q x, q ∈ O → -q ∈ O → x ∈ ball (0:E) (9*r) →
        Φ (-q,x) = -Φ (q,x)) ∧
      ∀ q ∈ O, ‖q‖ = 1 → ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
        fderiv ℝ (fun u ↦ Φ (u,y) - Φ (u,x)) q = 0 →
        sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G x y))) =
          |Φ (q,y) - Φ (q,x)| := by
  obtain ⟨d,hd,_,_,_,_,_,H⟩ := exists_actual_coordinate_critical_zoom hU hG hp hsym h0 hG0
    hC hC₀ hO hOC hnz
  obtain ⟨r,hr,_,Φ,hΦ,_,hinv,hodd,hcrit⟩ := H (d/2) ⟨half_pos hd,half_lt_self hd⟩
  exact ⟨r,hr,Φ,hΦ,hinv,hodd,hcrit⟩

end Falconer
