import Falconer.MetricAmbientInverse
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The compact inverse of the actual metric-normal chart returns a single
smooth signed spray family, not unrelated curves for individual endpoints. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- For a fixed compact family of nonzero directions and common target ball,
rescaling an inverse-chart coordinate recovers its actual metric-unit geodesic
and the geodesic reaches the target at the signed inverse time. -/
theorem exists_metricInverseRayFamily {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C)
    {S : ℝ} (hS : 0 < S) (hnz : ∃ x : E, ‖x‖ ≠ 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ ε > 0, ∃ g : (ℝ × E) × E → E,
      ∃ R : ℝ × (E × E) → E × E,
      let A := (Ioo (-δ) δ ×ˢ O) ×ˢ ball (0:E) (S/4)
      ContDiffOn ℝ ∞ g A ∧
      ContDiffOn ℝ ∞ R (Ioo (-2*ρ) (2*ρ) ×ˢ
        ((scaleSprayVelocity ρ) ⁻¹' ball (0 : E × E) ε)) ∧
      (∀ e q q' z, ((e,q),z) ∈ A → ((e,q'),z) ∈ A →
        (radialNormalize q' = radialNormalize q ∨ q' = -q) →
        g ((e,q'),z) = g ((e,q),z)) ∧
      (∀ q z, ((0,q),z) ∈ A → g ((0,q),z) = z) ∧
      ∀ w ∈ A,
        let e := w.1.1
        let θ := radialNormalize w.1.2
        let u := g w
        let p := e • ambientNormalFoot θ u
        let t := e * ambientNormalTime θ u
        let n := movingMetricNormal (G p).inverse θ
        let c := fun s : ℝ ↦ R (s,(p,n))
        (p,ρ • n) ∈ ball (0 : E × E) ε ∧
        |t| ≤ ρ ∧ c 0 = (p,n) ∧ (c t).1 = e • w.2 ∧
        ⟪θ,p⟫_ℝ = 0 ∧
        (∀ s ∈ Ioo (-2*ρ) (2*ρ), (c s).1 ∈ U ∧
          HasDerivAt (fun r ↦ (c r).1) (c s).2 s ∧
          HasDerivAt (fun r ↦ (c r).2)
            (-metricSprayCoefficient G (c s).1 (c s).2 (c s).2) s ∧
          ⟪G (c s).1 (c s).2,(c s).2⟫_ℝ = 1) ∧
        ‖p‖ ≤ |e| *S := by
  obtain ⟨ε,hε,Exp,Ray,hE,hzero,hjet,hRay,hgeo⟩ :=
    exists_extended_metricLocalExp_signed hU hG hp h0
  obtain ⟨r,hr,D,hD,hq,hx,hcollar⟩ := exists_metricNormalCollar hU h0 hC₀ hS
  obtain ⟨d,hd,g,hg,hi,huniq⟩ :=
    exists_metricAmbientInverse hG hp h0 hG0 Exp hE hzero hjet hD hq hx
      hC hO hOC hr hS hcollar hnz
  obtain ⟨ρ,hρ,b,hb,hadm⟩ := exists_uniform_metricNormalRayInputs hU hG hp h0 hC hC₀ hS (half_pos hε)
  let δ := min d b
  have hsub : (Ioo (-δ) δ ×ˢ O) ×ˢ ball (0:E) (S/4) ⊆
      (Ioo (-d) d ×ˢ O) ×ˢ ball (0:E) (S/4) := by
    intro w hw
    exact ⟨⟨abs_lt.mp ((abs_lt.mpr hw.1.1).trans_le (min_le_left _ _)),hw.1.2⟩,hw.2⟩
  refine ⟨δ,lt_min hd hb,ρ,hρ,ε,hε,g,physicalMetricRay ρ Ray,hg.mono hsub,
    (contDiffOn_physicalMetricRay hρ hRay).mono
      (fun _ hw ↦ ⟨hw.1,ball_subset_closedBall hw.2⟩),?_,?_,?_⟩
  · intro e q q' z hw hw' hdirection
    have h := hsub hw
    have h' := hsub hw'
    obtain ⟨hu,heq⟩ := hi (e,q) h.1 z h.2
    have hu' : g ((e,q),z) ∈ ball (0:E) S :=
      mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (half_lt_self hS))
    symm
    apply huniq (e,q') h'.1 z h'.2 _ hu'
    rcases hdirection with hnorm | rfl
    · let u := g ((e,q),z)
      change expZoom Exp (ambientNormalFoot (radialNormalize q') u,
        ambientNormalTime (radialNormalize q') u •
          movingMetricNormal (G (e • ambientNormalFoot (radialNormalize q') u)).inverse
            (radialNormalize q'), e) = z
      rw [hnorm]
      exact heq
    · rw [ambientNormalChart_neg_direction]
      exact heq
  · intro q z hz
    have hz' := hsub hz
    have hK : (G (0:E)).inverse = ContinuousLinearMap.id ℝ E := by
      ext v
      have h := metric_inverse_left (G 0) (hp _ h0) v
      simpa only [hG0, ContinuousLinearMap.id_apply] using h
    have hh := (hi (0,q) hz'.1 z hz'.2).2
    rw [ambientNormalChart_zero Exp _ hK hjet q _ (hC₀ q (hOC hz.1.2))] at hh
    exact hh
  · intro w hw
    have hw' := hsub hw
    let e := w.1.1
    let θ := radialNormalize w.1.2
    let u := g w
    let p := e • ambientNormalFoot θ u
    let t := e * ambientNormalTime θ u
    let n := movingMetricNormal (G p).inverse θ
    let c := fun s : ℝ ↦ physicalMetricRay ρ Ray (s,(p,n))
    have hq0 := hC₀ _ (hOC hw.1.2)
    have hθ := norm_radialNormalize_of_ne_zero _ hq0
    have hθ₀ : θ ≠ 0 := by
      change ‖θ‖ = 1 at hθ
      intro h
      simp [h] at hθ
    have hu := (hi _ hw'.1 _ hw'.2).1
    have hu' : u ∈ closedBall (0:E) S := closedBall_subset_closedBall (by linarith) hu
    obtain ⟨hhalf,ht⟩ := hadm e ((abs_lt.mpr hw.1.1).trans_le (min_le_right _ _))
      _ (hOC hw.1.2) u hu'
    have hinput : (p,ρ • n) ∈ ball (0:E × E) ε :=
      mem_ball.mpr ((mem_closedBall.mp hhalf).trans_lt (half_lt_self hε))
    obtain ⟨hinit,hscl,hflow⟩ := hgeo _ (ball_subset_closedBall hinput)
    obtain ⟨hinit',hflow'⟩ := metricPhysicalRay_ode hρ p n hinit hflow
    have hmatch : (c t).1 = Exp (p,t • n) := metricPhysicalRay_eq_exp Exp Ray hρ ht p n hscl
    have hend : e • ambientNormalChart Exp (fun x ↦ (G x).inverse) (w.1,u) = (c t).1 :=
      smul_ambientNormalChart_eq_metricRay G Exp (physicalMetricRay ρ Ray) hE hzero e _ u hmatch
    have hend' : (c t).1 = e • w.2 := by
      rw [← hend,(hi _ hw'.1 _ hw'.2).2]
    have hperp : ⟪θ,p⟫_ℝ = 0 := by
      dsimp only [p]
      rw [real_inner_smul_right,ambientNormalFoot_orthogonal θ u hθ,mul_zero]
    have ht₀ : (0:ℝ) ∈ Ioo (-2*ρ) (2*ρ) := ⟨by linarith,by linarith⟩
    have hunit := metricNormalRay_unit hU hG hp hsym isOpen_Ioo (convex_Ioo _ _) ht₀
      hθ₀ (x := fun s ↦ (c s).1) (T := fun s ↦ (c s).2)
      (by
        change (c 0).2 = movingMetricNormal (G (c 0).1).inverse θ
        change c 0 = (p,n) at hinit'
        rw [hinit']) hflow'
    have hpbound : ‖p‖ ≤ |e| *S := by
      change ‖θ‖ = 1 at hθ
      have huu : ‖u‖ ≤ S/2 := by simpa using hu
      change ‖e • (u - ambientNormalTime θ u • θ)‖ ≤ |e| *S
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,hθ,mul_one]
      have hangle := abs_real_inner_le_norm u θ
      rw [hθ,mul_one] at hangle
      unfold ambientNormalTime
      linarith
    exact ⟨hinput,ht,hinit',hend',hperp,(fun s hs ↦
      ⟨(hflow' s hs).1,(hflow' s hs).2.1,(hflow' s hs).2.2,hunit s hs⟩),hpbound⟩

end Falconer
