import Falconer.ActualAffineSamePhaseFarSupport
import Falconer.ActualFarStationaryShellError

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

theorem actual_affine_far_shell_polynomial_of_phase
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
        ∀ a : E → ℂ, ContDiff ℝ ∞ a → ∀ V S q : ℝ,
        0<V → 4*max 1 U ≤ V*D p → 1≤S → 0≤q → 4*S^2/(V*D p) ≤ q →
        (∀ w : E, ‖w‖=1 → ∀ i≤2*(j+1)+(n+1)+3, ‖iteratedFDeriv ℝ i a w‖ ≤ S^i) →
        ∀ t ∈ Icc (1/4:ℝ) 4,
        ‖(∫ w : sphere (0:E) 1, realPhaseExp (V*t*(p.1*p.2.2.1)) (zoomInversePhase Ψ p (w:E)) * a w
             ∂(volume : Measure E).toSphere) -
          ∑ i : FarStationaryIndex N j, farStationaryTerm (n+1) (farStationaryOrder i) V (D p)
            (farStationarySign i) t (farStationaryCoeff (fun i k => cpos i p a k) (fun i k => cneg i p a k) i)‖ ≤
          B*S^((n+1)+3)*q^(j+1) := by
  dsimp only
  obtain ⟨ε,hε,hεδ,hΨ',hflat',N,h,cpos,cneg,Hroot,Hphys,Hsupport,Hcoef,U,hU,B,hB,HB⟩ :=
    actual_affine_twoSign_coefficient_support_of_phase n j z Q scale o Lnorm Ψ hδ hO hSphere hΨ hflat hinv hodd HΦ hK hends hunit
  refine ⟨ε,hε,hεδ,hΨ',hflat',N,h,cpos,cneg,Hroot,Hphys,Hsupport,Hcoef,U,hU,B,hB,?_⟩
  intro p hpC hp1 hp2 a ha V S q hV hfreq hS hq hcontr hj
  let D := actualAffineIntrinsicZoomDistance Q scale z o Lnorm p
  have hD : 0<D := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hV.le hn
    have hh := le_max_left (1:ℝ) U
    dsimp [D] at hn h
    linarith
  let F := fun r : ℝ => ∫ w : sphere (0:E) 1,
       realPhaseExp (r*(p.1*p.2.2.1)) (zoomInversePhase Ψ p (w:E)) * a w ∂(volume : Measure E).toSphere
  have HF : ∀ r, 0<r → max 1 U≤r*D →
      ‖F r - ∑ i : Fin N, ((realPhaseExp (r*D) 1 *
        ∑ k ∈ Finset.range (j+1), (((r*D)^(-((((n+1:ℕ):ℝ))/2+k)) : ℝ):ℂ)*cpos i p a k) +
        (realPhaseExp (r*D) (-1) *
        ∑ k ∈ Finset.range (j+1), (((r*D)^(-((((n+1:ℕ):ℝ))/2+k)) : ℝ):ℂ)*cneg i p a k))‖ ≤
        B*((r*D)^(-((((n+1:ℕ):ℝ))/2)-(j+1:ℕ))*S^(2*(j+1)+(n+1)+3)) := by
    intro r hr hf
    simpa only [F,D,Nat.cast_add,Nat.cast_one] using HB p hpC hp1 hp2 a ha r S hr hf hS hj
  exact far_stationary_shell_error_from_frequency (n+1) j N D V S U B q F
    (fun i k => cpos i p a k) (fun i k => cneg i p a k)
    hD hV hS hB hfreq hq hcontr HF
end
end Falconer
