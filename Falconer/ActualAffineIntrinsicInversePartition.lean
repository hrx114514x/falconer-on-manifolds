import Falconer.ActualZoomInversePartition
import Falconer.ActualAffineCriticalZoom
import Falconer.ActualAffineSegmentCritical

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

def actualAffineIntrinsicZoomDistance {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] (Q : M → E → ℝ) (scale : ℝ) (z : M) (o:E) (Lnorm:E≃L[ℝ] E)
    (p : FixedFrameMorseParameter E) : ℝ :=
  sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm (p.1 • p.2.1)))
    ((chartAt E z).symm (o+Lnorm (p.1 • (p.2.1+p.2.2.1 • p.2.2.2)))) => scale * path.length) '' univ)

theorem actual_affine_intrinsic_positive_inverse_partition
    (n j : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))]
    {Gorig : E → E →L[ℝ] E} {U : Set E}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] {z : M} {Q : M → E → ℝ} {scale : ℝ}
    (o:E) (Lnorm:E≃L[ℝ] E) (hs : 0 < scale) (hUchart : (fun u:E=>o+Lnorm u) '' U ⊆ (chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hpull : ∀ u ∈ (fun u:E=>o+Lnorm u) '' U, ∀ v : E, ⟪Gorig u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
        (range (𝓘(ℝ,E))) u v))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ = ⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : actualMetricAffinePullback Gorig o Lnorm 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C) (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hnz : ∃ x : E, ‖x‖ ≠ 0)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ closedBall (0:E) (1/80) ∧
      p.1+p.2.1 • p.2.2 ∈ closedBall (0:E) (1/80))
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    let V := EuclideanSpace ℝ (Fin n)
    let P := FixedFrameMorseParameter E
    let D := actualAffineIntrinsicZoomDistance Q scale z o Lnorm
    ∃ ε > (0:ℝ), ∃ Ψ : ℝ × (E × E) → ℝ,
      let C := Icc (-(ε/2)) (ε/2) ×ˢ K
      ∃ (N : ℕ) (χ : Fin N → P → ℝ) (e : Fin N → E)
        (T : Fin N → V →ₗᵢ[ℝ] E)
        (b : Fin N → P → V)
        (A : Fin N → P × V → ℝ)
        (S : Fin N → ℕ → Finset (ZoomInverseWord V))
        (g : Fin N → ℕ → ZoomInverseWord V → P → ℂ)
        (w₀ : P → E) (h : P → ℝ),
        ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε ×ˢ (O ×ˢ ball (0:E) (1/4))) ∧
        (∀ w∈O, ∀ x∈ball (0:E) (1/4), Ψ (0,(w,x))=⟪x,radialNormalize w⟫_ℝ) ∧
        (∀ a∈Ioo (-ε) ε, ∀ w₁∈O, ∀ w₂∈O, ∀ x∈ball (0:E) (1/4),
          radialNormalize w₁=radialNormalize w₂ → Ψ (a,(w₁,x))=Ψ (a,(w₂,x))) ∧
        (∀ a∈Ioo (-ε) ε, ∀ w∈O, -w∈O → ∀ x∈ball (0:E) (1/4),
          Ψ (a,(-w,x))= -Ψ (a,(w,x))) ∧
        (∀ i, ‖e i‖ = 1 ∧ ∀ x, ⟪e i,T i x⟫_ℝ = 0) ∧
        Measurable w₀ ∧ ContinuousOn w₀ C ∧ ContinuousOn h C ∧
        (∀ p ∈ C, ‖w₀ p‖ = 1 ∧
          zoomAngularGradient Ψ p.1 ((w₀ p,p.2.1),p.2.2) = 0 ∧
          zoomInversePhase Ψ p (w₀ p) = h p ∧ 0 < h p) ∧
        (∀ p∈C, ∀ w : E, ‖w‖=1 → (zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ↔ w=w₀ p ∨ w= -w₀ p)) ∧
        (∃ l > (0:ℝ), ∃ U > (0:ℝ), ∀ p ∈ C, l ≤ h p ∧ h p ≤ U) ∧
        (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
          ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) ∧
        (∀ p∈C, ∑ i : Fin N, χ i p = 1) ∧
        (∀ i p, p ∈ C → p ∈ tsupport (χ i) →
          gnomonicChart (e i) (T i) (b i p) = w₀ p ∧
          zoomInverseHeight Ψ (e i) (T i) (b i) p = h p) ∧
        (∀ i, ∃ U : Set P, IsOpen U ∧ tsupport (χ i) ⊆ U ∧
          ContDiffOn ℝ ∞ (zoomInverseHeight Ψ (e i) (T i) (b i)) U ∧
          ∀ p∈U, 0<zoomInverseHeight Ψ (e i) (T i) (b i) p) ∧
        (∀ i p, p ∉ tsupport (χ i) → ∀ z, A i (p,z)=0) ∧
        (∀ i t w, ContDiff ℝ ∞ (g i t w) ∧ HasCompactSupport (g i t w)) ∧
        (∀ i t, ∀ w ∈ S i t, w.length ≤ 2*t) ∧
        (∀ a ∈ Ioo 0 ε, ∃ Φ : E × E → ℝ,
          ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*(a/80))) ∧
          (∀ w x, w∈O → x∈ball (0:E) (9*(a/80)) → Φ (w,x)=a*Ψ (a,(w,a⁻¹ • x))) ∧
          (∀ w w' x, w∈O → w'∈O → x∈ball (0:E) (9*(a/80)) →
            radialNormalize w'=radialNormalize w → Φ (w',x)=Φ (w,x)) ∧
          (∀ w x, w∈O → -w∈O → x∈ball (0:E) (9*(a/80)) → Φ (-w,x)= -Φ (w,x)) ∧
          (∀ w∈O, ‖w‖=1 → ∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
            fderiv ℝ (fun u => Φ (u,y)-Φ (u,x)) w=0 →
            sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y)) =>
              scale * path.length) '' univ)=|Φ (w,y)-Φ (w,x)|) ∧
          ∀ p ∈ C, p.1 = a →
            D p = a*|p.2.2.1| *h p ∧
            ∀ w ∈ O, Φ (w,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w,a • p.2.1) =
              (a*p.2.2.1)*zoomInversePhase Ψ p w) ∧
        ∃ B ≥ (0:ℝ), ∀ p∈C, 0<p.1 → 0<p.2.2.1 →
        ∀ a : E → ℂ, ContDiff ℝ ∞ a → ∀ {amp L freq : ℝ},
        0≤amp → 1≤L → 0<freq → L^2/(freq*D p)≤1 →
        (∀ w : E, ‖w‖=1 → ∀ t≤4*(j+1)+(Module.finrank ℝ V+1),
          ‖iteratedFDeriv ℝ t a w‖ ≤ amp*L^t) →
        let lam := freq*D p
        ‖(∑ i : Fin N, ∑ t ∈ Finset.range (j+1),
            ((lam⁻¹:ℝ):ℂ)^t*(zoomInverseFixedIntegral Ψ (e i) (T i) (A i)
              (S i) (g i) p a (freq*(p.1*p.2.2.1)) t / zoomInverseG (Module.finrank ℝ V) lam)) - a (w₀ p)‖ ≤
          B*amp*(L^2/lam)^(j+1)*L^(Module.finrank ℝ V+2) := by
  dsimp only
  obtain ⟨δ,hδ,Ψ,hΨ,hflat,hinv,hodd,HΦ⟩ := exists_actual_affine_intrinsic_critical_zoom o Lnorm hs hUchart hGorig hpull
    hU hG hp hsym h0 hG0 hC hC₀ hO hOC hnz
  let R := ball (0:E) (1/4)
  have hsub : closedBall (0:E) (1/80) ⊆ R := closedBall_subset_ball (by norm_num)
  have hends' (p) (hp' : p∈K) : p.1 ∈ R ∧ p.1+p.2.1 • p.2.2 ∈ R :=
    ⟨hsub (hends p hp').1,hsub (hends p hp').2⟩
  obtain ⟨ε,hε,hεδ,N,χ,e,T,b,A,S,g,w₀,h,Hframe,Hwm,Hwc,Hhc,Hroot,Hclass,Hheight,Hsmooth,Hχ,Hcommon,Hcollar,Hout,Hg,HS,B,hB,HB⟩ :=
    actual_zoom_positive_inverse_partition n j hδ hO (isOpen_ball (x:= (0:E))) (convex_ball (0:E) (1/4))
      hΨ hflat hSphere
      (fun a ha q₁ hq₁ q₂ hq₂ y hy heq => hinv a ha q₂ q₁ y hq₂ hq₁ hy heq)
      (fun a ha q hq hqn y hy => hodd a ha q y hq hqn hy)
      hK hends' hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have Hphys : ∀ a ∈ Ioo 0 ε, ∃ Φ : E × E → ℝ,
      ContDiffOn ℝ ∞ Φ (O ×ˢ ball (0:E) (9*(a/80))) ∧
      (∀ w x, w∈O → x∈ball (0:E) (9*(a/80)) → Φ (w,x)=a*Ψ (a,(w,a⁻¹ • x))) ∧
      (∀ w w' x, w∈O → w'∈O → x∈ball (0:E) (9*(a/80)) →
        radialNormalize w'=radialNormalize w → Φ (w',x)=Φ (w,x)) ∧
      (∀ w x, w∈O → -w∈O → x∈ball (0:E) (9*(a/80)) → Φ (-w,x)= -Φ (w,x)) ∧
      (∀ w∈O, ‖w‖=1 → ∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
        fderiv ℝ (fun u => Φ (u,y)-Φ (u,x)) w=0 →
        sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y)) =>
          scale * path.length) '' univ)=|Φ (w,y)-Φ (w,x)|) ∧
      ∀ p ∈ C, p.1 = a →
        actualAffineIntrinsicZoomDistance Q scale z o Lnorm p = a*|p.2.2.1| *h p ∧
        ∀ w ∈ O, Φ (w,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w,a • p.2.1) =
          (a*p.2.2.1)*zoomInversePhase Ψ p w := by
    intro a ha
    have ha' : a ∈ Ioo 0 δ := ⟨ha.1,ha.2.trans_le hεδ⟩
    obtain ⟨r,hr,hrEq,Φ,hΦ,heq,hΦinv,hΦodd,hcrit⟩ := HΦ a ha'
    subst r
    refine ⟨Φ,hΦ,heq,hΦinv,hΦodd,hcrit,?_⟩
    intro p hp hpa
    have hpr := Hroot p hp
    have hclosed (v : E) (hv : v ∈ closedBall (0:E) (1/80)) :
        a • v ∈ closedBall (0:E) (a/80) := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1]
      rw [mem_closedBall,dist_zero_right] at hv
      convert mul_le_mul_of_nonneg_left hv ha.1.le using 1 <;> ring
    have hball (v : E) (hv : v ∈ closedBall (0:E) (1/80)) :
        a • v ∈ ball (0:E) (9*(a/80)) :=
      closedBall_subset_ball (by linarith [ha.1]) (hclosed v hv)
    have hscale (v : E) : a⁻¹ • (a • v) = v := by rw [smul_smul,inv_mul_cancel₀ ha.1.ne',one_smul]
    have hqO := hSphere (w₀ p) hpr.1
    have hy := (hends p.2 hp.2).1
    have hy' := (hends p.2 hp.2).2
    have hz0 : fderiv ℝ (fun u => zoomSegmentPhase Ψ (a,((u,p.2.1),p.2.2))) (w₀ p) = 0 := by
      apply (InnerProductSpace.toDual ℝ E).symm.injective
      rw [← hpa]
      simpa only [map_zero] using hpr.2.1
    have Hval := intrinsic_affine_length_eq_of_zoom_segment_critical o Lnorm hδ ha.1 ha'.2 hO isOpen_ball
      (convex_ball _ _) hΨ hflat heq hcrit hqO hpr.1 (by positivity : 0 < a/80)
      (hsub hy) (hsub hy') (hclosed _ hy) (hclosed _ hy') hz0
    have hheight : zoomSegmentPhase Ψ (a,((w₀ p,p.2.1),p.2.2)) = h p := by
      rw [← hpa]
      exact hpr.2.2.1
    rw [hheight,abs_of_pos hpr.2.2.2] at Hval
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
  have hsubδ : Ioo (-ε) ε⊆Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hεδ) hεδ
  refine ⟨ε,hε,Ψ,N,χ,e,T,b,A,S,g,w₀,h,hΨ.mono (Set.prod_mono hsubδ Subset.rfl),hflat,
    (fun a ha w₁ hw₁ w₂ hw₂ x hx hh => hinv a (hsubδ ha) w₂ w₁ x hw₂ hw₁ hx hh),
    (fun a ha w hw hn x hx => hodd a (hsubδ ha) w x hw hn hx),Hframe,Hwm,Hwc,Hhc,Hroot,Hclass,Hheight,Hsmooth,Hχ,Hcommon,Hcollar,Hout,Hg,HS,Hphys,B,hB,?_⟩
  intro p hpC ha hs' a ha' amp L freq hamp hL hf hq hj
  have hpa : p.1 ∈ Ioo 0 ε := ⟨ha,by have hp := hpC.1; linarith [hp.2]⟩
  obtain ⟨Φ,hΦ,_,_,_,_,H⟩ := Hphys p.1 hpa
  have hD := (H p hpC rfl).1
  rw [abs_of_pos hs'] at hD
  have heq : freq*(p.1*p.2.2.1)*h p = freq*(actualAffineIntrinsicZoomDistance Q scale z o Lnorm p) := by rw [hD]; ring
  have hf' : 0<freq*(p.1*p.2.2.1) := by positivity
  have hq' : L^2/(freq*(p.1*p.2.2.1)*h p)≤1 := by rw [heq]; exact hq
  have H' := HB p hpC a ha' hamp hL hf' hq' hj
  dsimp only at H' ⊢
  rw [heq] at H'
  exact H'

end
end Falconer
