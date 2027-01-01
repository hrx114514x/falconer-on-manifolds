import Falconer.ActualIntrinsicRay
import Falconer.ActualTwoCapIncidence

/-! The physical angular cap criterion and intrinsic critical length use
one and the same jointly smooth metric phase. -/
open Set Metric Filter ChartedSpace
open scoped ContDiff InnerProductSpace Manifold Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_actual_intrinsic_twoCap_phase
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {G : E → E →L[ℝ] E} {U : Set E}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] {z : M} {Q : M → E → ℝ} {scale : ℝ}
    (hs : 0 < scale) (hUchart : U ⊆ (chartAt E z).target)
    (hpull : ∀ u ∈ U, ∀ v : E, ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
        (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C) (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hnz : ∃ x : E, ‖x‖ ≠ 0)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ closedBall (0:E) (1/80) ∧ p.1 + p.2.1 • p.2.2 ∈ closedBall (0:E) (1/80))
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    ∃ δ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ Ψ : ℝ × (E × E) → ℝ,
      ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ ball (0:E) (1/4))) ∧
      ∀ a ∈ Ioo 0 δ, ∃ Φ : E × E → ℝ,
      ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*(a/80))) ∧
      (∀ w x, w ∈ O → x ∈ ball (0:E) (9*(a/80)) → Φ (w,x) = a * Ψ (a,(w,a⁻¹ • x))) ∧
      ∀ p ∈ K, ∃ q : E, ‖q‖ = 1 ∧ 0 < zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 q ∧
        (∀ w, ‖w‖ = 1 → (zoomAngularGradient Ψ a ((w,p.1),p.2) = 0 ↔ w = q ∨ w = -q)) ∧
        let x := a • p.1
        let y := a • (p.1+p.2.1 • p.2.2)
        let d := dist y x
        let ang := fun (w t : E) => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun v => Φ (v,t)) w)
        sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm x) ((chartAt E z).symm y) =>
          scale * path.length) '' univ) = a * |p.2.1| * zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 q ∧
        ∀ τ w, ‖w‖ = 1 → 0 < d → ‖ang w y - ang w x‖ ≤ τ →
          dist w q ≤ C₀ * τ / d ∨ dist w (-q) ≤ C₀ * τ / d := by
  obtain ⟨δ,hδ,Ψ,hΨ,hflat,hinv,hodd,Hφ⟩ := exists_actual_intrinsic_critical_zoom hs hUchart hpull
    hU hG hp hsym h0 hG0 hC hC₀ hO hOC hnz
  let B := ball (0:E) (1/4)
  have hsub : closedBall (0:E) (1/80) ⊆ B := closedBall_subset_ball (by norm_num)
  have hends' (p) (hp' : p ∈ K) : p.1 ∈ B ∧ p.1+p.2.1 • p.2.2 ∈ B :=
    ⟨hsub (hends p hp').1,hsub (hends p hp').2⟩
  obtain ⟨C₀,hC₀',ε,hε,hεδ,H⟩ := uniform_physical_retained_twoCap n hδ hO isOpen_ball
    (convex_ball _ _) hΨ hflat hSphere
    (fun a ha q₁ hq₁ q₂ hq₂ y hy h => hinv a ha q₂ q₁ y hq₂ hq₁ hy h)
    (fun a ha q hq hnq y hy => hodd a ha q y hq hnq hy) hK hends' hunit
  have hsubδ : Ioo (-ε) ε ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hεδ) hεδ
  refine ⟨ε,hε,C₀,hC₀',Ψ,hΨ.mono (Set.prod_mono hsubδ Subset.rfl),?_⟩
  intro a ha
  have ha' : a ∈ Ioo 0 δ := ⟨ha.1,ha.2.trans_le hεδ⟩
  have haI : a ∈ Ioo (-δ) δ := ⟨by linarith [ha.1],ha'.2⟩
  obtain ⟨r,hr,hrEq,Φ,hΦ,heq,_,_,hcrit⟩ := Hφ a ha'
  subst r
  refine ⟨Φ,hΦ,heq,?_⟩
  intro p hpk
  obtain ⟨q,hq,hpos,hclass,_,Hcap⟩ := H a (by rw [abs_of_pos ha.1]; exact ha.2) p hpk
  refine ⟨q,hq,hpos,hclass,?_⟩
  dsimp only
  have hclosed (v : E) (hv : v ∈ closedBall (0:E) (1/80)) : a • v ∈ closedBall (0:E) (a/80) := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1]
    rw [mem_closedBall,dist_zero_right] at hv
    convert mul_le_mul_of_nonneg_left hv ha.1.le using 1 <;> ring
  have hball (v : E) (hv : v ∈ closedBall (0:E) (1/80)) : a • v ∈ ball (0:E) (9*(a/80)) :=
    closedBall_subset_ball (by linarith [ha.1]) (hclosed v hv)
  have hscale (v : E) : a⁻¹ • (a • v) = v := by rw [smul_smul,inv_mul_cancel₀ ha.1.ne',one_smul]
  have hang (w v : E) (hw : w ∈ O) (hv : v ∈ closedBall (0:E) (1/80)) :
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun u => Φ (u,a • v)) w) =
        a • retainedAngular Ψ (a,(w,v)) := by
    apply actualRetainedPair_physical_angular
    · exact (hΨ.contDiffAt ((isOpen_Ioo.prod (hO.prod isOpen_ball)).mem_nhds
        (show (a,(w,v)) ∈ Ioo (-δ) δ ×ˢ (O ×ˢ B) from ⟨haI,hw,hsub hv⟩))).differentiableAt (by simp)
    · filter_upwards [hO.mem_nhds hw] with u hu
      rw [heq u _ hu (hball v hv),hscale]
      rfl
  have hqO := hSphere q hq
  have hy := (hends p hpk).1
  have hz := (hends p hpk).2
  have hqzero := (hclass q hq).2 (Or.inl rfl)
  have hzero : fderiv ℝ (fun u => zoomSegmentPhase Ψ (a,((u,p.1),p.2))) q = 0 := by
    apply (InnerProductSpace.toDual ℝ E).symm.injective
    simpa only [map_zero] using hqzero
  have Hval := intrinsic_length_eq_of_zoom_segment_critical hδ ha.1 ha'.2 hO isOpen_ball
    (convex_ball _ _) hΨ hflat heq hcrit hqO hq (by positivity : 0 < a/80)
    (hsub hy) (hsub hz) (hclosed _ hy) (hclosed _ hz) hzero
  change 0 < zoomSegmentPhase Ψ (a,((q,p.1),p.2)) at hpos
  rw [abs_of_pos hpos] at Hval
  refine ⟨Hval,?_⟩
  intro τ w hw hd hsmall
  rw [hang _ _ (hSphere w hw) hz,hang _ _ (hSphere w hw) hy] at hsmall
  exact Hcap τ w hw hd hsmall

end Falconer
