import Falconer.ActualNearDistanceCoefficientSupport
import Falconer.ActualAffineIntrinsicInversePartition

/-! The global inverse expansion for the actual geometric phase is now
at the physical distance frequency, with the same intrinsic path infimum
and exact endpoint eikonal phase. -/
open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators Nat Topology Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump (FixedFrameMorseParameter E)]

theorem actual_affine_twoSign_coefficient_support_of_phase
    (n j : ℕ) [Fact (Module.finrank ℝ E = n+2)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] (z : M) (Q : M → E → ℝ) (scale : ℝ) (o:E) (Lnorm:E≃L[ℝ] E)
    (Ψ : ℝ × (E × E) → ℝ) {O : Set E} {δ : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hSphere : ∀ w : E, ‖w‖=1 → w∈O)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ ball (0:E) (1/4))))
    (hflat : ∀ q ∈ O, ∀ z ∈ ball (0:E) (1/4), Ψ (0,(q,z)) = ⟪z,radialNormalize q⟫_ℝ)
    (hinv : ∀ e ∈ Ioo (-δ) δ, ∀ q q' z, q ∈ O → q' ∈ O → z ∈ ball (0:E) (1/4) →
        radialNormalize q' = radialNormalize q → Ψ (e,(q',z)) = Ψ (e,(q,z)))
    (hodd : ∀ e ∈ Ioo (-δ) δ, ∀ q z, q ∈ O → -q ∈ O → z ∈ ball (0:E) (1/4) →
        Ψ (e,(-q,z)) = -Ψ (e,(q,z)))
    (HΦ : ∀ e ∈ Ioo 0 δ, ∃ r > (0:ℝ), r = e/80 ∧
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
          |Φ (q,y) - Φ (q,x)|)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ closedBall (0:E) (1/80) ∧
      p.1+p.2.1 • p.2.2 ∈ closedBall (0:E) (1/80))
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    let P := FixedFrameMorseParameter E
    let D := actualAffineIntrinsicZoomDistance Q scale z o Lnorm
    ∃ ε > (0:ℝ), ε≤δ ∧
      ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε ×ˢ (O ×ˢ ball (0:E) (1/4))) ∧
      (∀ q ∈ O, ∀ x ∈ ball (0:E) (1/4), Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ) ∧
      let C := Icc (-(ε/2)) (ε/2) ×ˢ K
      ∃ (N : ℕ) (h : P → ℝ)
        (cpos cneg : Fin N → P → (E → ℂ) → ℕ → ℂ),
        (∀ p ∈ C, 0 < h p ∧ ∃ w : E, ‖w‖ = 1 ∧
          zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
          zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w = h p) ∧
        (∀ a ∈ Ioo 0 ε, ∃ Φ : E × E → ℝ,
          ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*(a/80))) ∧
          ∀ p ∈ C, p.1 = a →
            D p = a*|p.2.2.1| *h p ∧
            ∀ w ∈ O, Φ (w,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w,a • p.2.1) =
              (a*p.2.2.1)*zoomInversePhase Ψ p w) ∧
        (∀ i p, p∈C → ∀ a k, ∃ w : E, ‖w‖=1 ∧
          zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
          zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w = h p ∧
          (cpos i p a k ≠ 0 → w ∈ tsupport a) ∧
          (cneg i p a k ≠ 0 → -w ∈ tsupport a)) ∧
        (∃ Bc ≥ (0:ℝ), ∀ (p) (_hp : p ∈ C) (a : E → ℂ) (S B : ℝ), ContDiff ℝ ∞ a →
          1 ≤ S → 0 ≤ B →
          (∀ w : E, ‖w‖ = 1 → ∀ k ≤ j+j, ‖iteratedFDeriv ℝ k a w‖ ≤ B*S^k) →
          ∀ i k, k ≤ j → ‖cpos i p a k‖ ≤ Bc*B*S^(k+k) ∧ ‖cneg i p a k‖ ≤ Bc*B*S^(k+k)) ∧
        ∃ U > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ p∈C, 0<p.1 → 0<p.2.2.1 →
        ∀ a : E → ℂ, ContDiff ℝ ∞ a → ∀ r S : ℝ,
        0<r → max 1 U ≤ r*D p → 1≤S →
        (∀ w : E, ‖w‖=1 → ∀ i≤2*(j+1)+(n+1)+3, ‖iteratedFDeriv ℝ i a w‖ ≤ S^i) →
        let lam := r*D p
        let f := fun w : sphere (0:E) 1 =>
          realPhaseExp (r*(p.1*p.2.2.1)) (zoomInversePhase Ψ p (w:E)) * a w
        ‖(∫ w, f w ∂(volume : Measure E).toSphere) -
          ∑ i : Fin N, ((realPhaseExp lam 1 *
            ∑ k ∈ Finset.range (j+1), ((lam ^ (-((n+1:ℝ)/2+k)) : ℝ):ℂ) * cpos i p a k) +
            (realPhaseExp lam (-1) *
            ∑ k ∈ Finset.range (j+1), ((lam ^ (-((n+1:ℝ)/2+k)) : ℝ):ℂ) * cneg i p a k))‖ ≤
          B*(lam ^ (-((n+1:ℝ)/2) - (j+1:ℕ)) * S^(2*(j+1)+(n+1)+3)) := by
  dsimp only
  let R := ball (0:E) (1/4)
  have hsub : closedBall (0:E) (1/80) ⊆ R := closedBall_subset_ball (by norm_num)
  have hends' (p) (hp' : p∈K) : p.1 ∈ R ∧ p.1+p.2.1 • p.2.2 ∈ R :=
    ⟨hsub (hends p hp').1,hsub (hends p hp').2⟩
  obtain ⟨ε,hε,hεδ,N,h,cpos,cneg,Hroot,Hsupport,Hcoef,U,hU',B,hB,HB⟩ :=
    actual_zoom_distance_coefficient_support_expansion n j hδ hO (isOpen_ball (x:= (0:E))) (convex_ball (0:E) (1/4))
      hΨ hflat hSphere
      (fun a ha q₁ hq₁ q₂ hq₂ y hy heq => hinv a ha q₂ q₁ y hq₂ hq₁ hy heq)
      (fun a ha q hq hqn y hy => hodd a ha q y hq hqn hy)
      hK hends' hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have Hphys : ∀ a ∈ Ioo 0 ε, ∃ Φ : E × E → ℝ,
      ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*(a/80))) ∧
      ∀ p ∈ C, p.1 = a →
        actualAffineIntrinsicZoomDistance Q scale z o Lnorm p = a*|p.2.2.1| *h p ∧
        ∀ w ∈ O, Φ (w,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w,a • p.2.1) =
          (a*p.2.2.1)*zoomInversePhase Ψ p w := by
    intro a ha
    have ha' : a ∈ Ioo 0 δ := ⟨ha.1,ha.2.trans_le hεδ⟩
    obtain ⟨r,hr,hrEq,Φ,hΦ,heq,_,_,hcrit⟩ := HΦ a ha'
    subst r
    refine ⟨Φ,hΦ,?_⟩
    intro p hp hpa
    obtain ⟨hpos,w₀,hw₀,hcrit₀,hheight₀⟩ := Hroot p hp
    have hclosed (v : E) (hv : v ∈ closedBall (0:E) (1/80)) :
        a • v ∈ closedBall (0:E) (a/80) := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1]
      rw [mem_closedBall,dist_zero_right] at hv
      convert mul_le_mul_of_nonneg_left hv ha.1.le using 1 <;> ring
    have hball (v : E) (hv : v ∈ closedBall (0:E) (1/80)) :
        a • v ∈ ball (0:E) (9*(a/80)) :=
      closedBall_subset_ball (by linarith [ha.1]) (hclosed v hv)
    have hscale (v : E) : a⁻¹ • (a • v) = v := by rw [smul_smul,inv_mul_cancel₀ ha.1.ne',one_smul]
    have hqO := hSphere w₀ hw₀
    have hy := (hends p.2 hp.2).1
    have hy' := (hends p.2 hp.2).2
    have hz0 : fderiv ℝ (fun u => zoomSegmentPhase Ψ (a,((u,p.2.1),p.2.2))) w₀ = 0 := by
      apply (InnerProductSpace.toDual ℝ E).symm.injective
      rw [← hpa]
      simpa only [map_zero] using hcrit₀
    have Hval := intrinsic_affine_length_eq_of_zoom_segment_critical o Lnorm hδ ha.1 ha'.2 hO isOpen_ball
      (convex_ball _ _) hΨ hflat heq hcrit hqO hw₀ (by positivity : 0 < a/80)
      (hsub hy) (hsub hy') (hclosed _ hy) (hclosed _ hy') hz0
    have hheight : zoomSegmentPhase Ψ (a,((w₀,p.2.1),p.2.2)) = h p := by
      rw [← hpa]
      exact hheight₀
    rw [hheight,abs_of_pos hpos] at Hval
    refine ⟨?_,?_⟩
    · unfold actualAffineIntrinsicZoomDistance
      rw [hpa]
      exact Hval
    · intro w hw
      obtain ⟨_,_,_,HH⟩ := zoomSegmentPhase_data hδ hO isOpen_ball (convex_ball _ _) hΨ hflat
      rw [heq _ _ hw (hball _ hy'),heq _ _ hw (hball _ hy), hscale, hscale,←mul_sub]
      have haI : a ∈ Ioo (-δ) δ := ⟨by linarith [ha.1],ha'.2⟩
      rw [HH a ((w,p.2.1),p.2.2) ⟨haI,hw,hsub hy,hsub hy'⟩,mul_assoc]
      unfold zoomInversePhase
      rw [hpa]
      rfl
  have hΨ' : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε ×ˢ (O ×ˢ R)) :=
    hΨ.mono (Set.prod_mono (Ioo_subset_Ioo (neg_le_neg hεδ) hεδ) (fun _ h => h))
  refine ⟨ε,hε,hεδ,hΨ',hflat,N,h,cpos,cneg,Hroot,Hphys,Hsupport,Hcoef,U,hU',B,hB,?_⟩
  intro p hpC ha hs' a ha' r S hr hfreq hS hj
  have hpa : p.1 ∈ Ioo 0 ε := ⟨ha,by have hp := hpC.1; linarith [hp.2]⟩
  obtain ⟨Φ,hΦ,H⟩ := Hphys p.1 hpa
  have hD := (H p hpC rfl).1
  rw [abs_of_pos hs'] at hD
  exact HB p hpC a ha' r (p.1*p.2.2.1)
    (actualAffineIntrinsicZoomDistance Q scale z o Lnorm p) S hr (mul_pos ha hs') hD hfreq hS hj

end
end Falconer
