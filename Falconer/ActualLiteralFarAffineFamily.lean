import Falconer.ActualAffineSamePhaseFarPolynomial
import Falconer.ActualLiteralBorelRoot
import Falconer.ActualLiteralFarCriticalSwap
import Falconer.ActualLiteralDirectConversion
import Falconer.ActualLiteralFarAllNumeric
import Falconer.IntrinsicPathAlgebra

open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators Nat Topology Manifold
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]

/-- Exact stationary family required by the global literal far
payment. It uses the same signed geometric phase and Borel distance
frequency, with constants independent of N, the current symbol and
its current derivative scale. -/
structure ActualLiteralFarStationaryFamily
    (Ψ : ℝ×(E×E)→ℝ) (n j Kstat : ℕ)
    (C : Set (FixedFrameMorseParameter E)) (D : FixedFrameMorseParameter E→ℝ)
    (cpos cneg : Fin Kstat→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ) (Bc Ustat Tstat : ℝ) : Prop where
  support : ∀ k p',p'∈C→∀ A l,∃ w:E,‖w‖=1∧
    zoomAngularGradient Ψ p'.1 ((w,p'.2.1),p'.2.2)=0∧
    (cpos k p' A l≠0→ w∈tsupport A)∧(cneg k p' A l≠0→ -w∈tsupport A)
  coefficient : ∀ W≥(1:ℝ),∀ p'∈C,∀ A:E→ℂ,ContDiff ℝ ∞ A→
    (∀ w:E,‖w‖=1→∀ k≤j+j,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
    ∀ l k,k≤j→‖cpos l p' A k‖≤Bc*(2*W)^(k+k) ∧ ‖cneg l p' A k‖≤Bc*(2*W)^(k+k)
  polynomial : ∀ W≥(1:ℝ),∀ p'∈C,0<p'.1→0<p'.2.2.1→∀ A:E→ℂ,ContDiff ℝ ∞ A→∀ R q:ℝ,
    0<R→4*max 1 Ustat≤R*D p'→0≤q→4*(2*W)^2/(R*D p')≤q→
    (∀ w:E,‖w‖=1→∀ k≤2*(j+1)+n+3,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
    ∀ t∈Icc (1/4:ℝ) 4,
    ‖(∫ w : DirectionSphere E,realPhaseExp (R*t*(p'.1*p'.2.2.1)) (zoomInversePhase Ψ p' w)*A w
        ∂(volume:Measure E).toSphere)-
      ∑ l:FarStationaryIndex Kstat j,farStationaryTerm n (farStationaryOrder l) R (D p')
        (farStationarySign l) t (farStationaryCoeff (fun l k=>cpos l p' A k) (fun l k=>cneg l p' A k) l)‖≤Tstat*(2*W)^(n+3)*q^(j+1)

/-- The actual named affine normalized phase itself supplies a
uniform stationary family. Restrict its fixed order coefficients to
any subsequent sufficiently small positive physical zoom, and
replace only the distance parameter by the exact Borel physical
representative. No independent stationary-phase assumption remains. -/
theorem actualLiteralFar_affine_stationary_family
    (n j : ℕ) [Fact (Module.finrank ℝ E=n+2)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    (z : M) (Q : M→E→ℝ) (scale : ℝ) (o:E) (Lnorm:E≃L[ℝ] E)
    (Ψ : ℝ×(E×E)→ℝ) {O : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hSphere : ∀ w:E,‖w‖=1→ w∈O)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢball (0:E) (1/4))))
    (hflat : ∀ q∈O,∀ z∈ball (0:E) (1/4),Ψ (0,(q,z))=⟪z,radialNormalize q⟫_ℝ)
    (hinv : ∀ e∈Ioo (-δ) δ,∀ q q' z,q∈O→q'∈O→z∈ball (0:E) (1/4)→
      radialNormalize q'=radialNormalize q→ Ψ (e,(q',z))=Ψ (e,(q,z)))
    (hodd : ∀ e∈Ioo (-δ) δ,∀ q z,q∈O→-q∈O→z∈ball (0:E) (1/4)→ Ψ (e,(-q,z))= -Ψ (e,(q,z)))
    (HΦ : ∀ e∈Ioo 0 δ,∃ r>(0:ℝ),r=e/80∧
      ∃ Φ : E×E→ℝ,ContDiffOn ℝ ∞ Φ (O×ˢball (0:E) (9*r)) ∧
      (∀ q x,q∈O→x∈ball (0:E) (9*r)→ Φ (q,x)=e*Ψ (e,(q,e⁻¹ • x))) ∧
      (∀ q q' x,q∈O→q'∈O→x∈ball (0:E) (9*r)→ radialNormalize q'=radialNormalize q→ Φ (q',x)=Φ (q,x)) ∧
      (∀ q x,q∈O→-q∈O→x∈ball (0:E) (9*r)→ Φ (-q,x)= -Φ (q,x)) ∧
      ∀ q∈O,‖q‖=1→∀ x∈closedBall (0:E) r,∀ y∈closedBall (0:E) r,
        fderiv ℝ (fun u=>Φ (u,y)-Φ (u,x)) q=0→
        sInf ((fun p:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y))=>scale*p.length) '' univ)=|Φ (q,y)-Φ (q,x)|) :
    ∃ εfar>(0:ℝ),εfar≤δ ∧
      ∃ Kstat : ℕ,∃ (cpos cneg : Fin Kstat→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ),
      ∃ Bc≥(0:ℝ),∃ Ustat>(0:ℝ),∃ Tstat≥(0:ℝ),
        ∀ e r:ℝ,0 < e → e≤εfar/2 → 0≤ r → r≤1/80 →
        ∀ (D:E×E→ℝ) (Z:Set E),
          closedBall (0:E) (e*r)⊆Z→
          (∀ x∈Z,∀ y∈Z,D (x,y)=sInf ((fun path:IntrinsicPiecewisePath Q
            ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ))→
          ActualLiteralFarStationaryFamily Ψ (n+1) j Kstat
            ({e}×ˢretainedCompactSegments (closedBall (0:E) r) (2*r))
            (actualLiteralBorelFrameDistance D) cpos cneg Bc Ustat Tstat := by
  let K := retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  have hK := retainedCompactSegments_compact (isCompact_closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  have hends : ∀ p∈K,p.1∈closedBall (0:E) (1/80) ∧ p.1+p.2.1 • p.2.2∈closedBall (0:E) (1/80) :=
    fun p hp=>⟨hp.1.1,hp.2⟩
  have hunit : ∀ p∈K,‖p.2.2‖=1 := fun p hp=>by simpa [mem_sphere,dist_zero_right] using hp.1.2.2
  obtain ⟨ε,hε,hεδ,_,_,Kstat,height,cpos,cneg,Hroot,Hphys,Hsupport,Hcoef,Ustat,hUstat,Tstat,hTstat,Hpoly⟩ :=
    actual_affine_far_shell_polynomial_of_phase n j z Q scale o Lnorm Ψ hδ hO hSphere hΨ hflat hinv hodd HΦ hK hends hunit
  obtain ⟨Bc,hBc,Hc⟩ := Hcoef
  refine ⟨ε,hε,hεδ,Kstat,cpos,cneg,Bc,hBc,Ustat,hUstat,Tstat,hTstat,?_⟩
  intro e r he heε hr hr80 D Z hZ hD
  let C := {e}×ˢretainedCompactSegments (closedBall (0:E) r) (2*r)
  have hsub : C⊆Icc (-(ε/2)) (ε/2)×ˢK := by
    intro p hp
    have heq : p.1=e := hp.1
    refine ⟨⟨by rw [heq]; linarith,heq.symm ▸ heε⟩,?_⟩
    have hball := closedBall_subset_closedBall (x:=(0:E)) hr80
    exact ⟨⟨hball hp.2.1.1,⟨⟨hp.2.1.2.1.1,hp.2.1.2.1.2.trans (by linarith)⟩,hp.2.1.2.2⟩⟩,hball hp.2.2⟩
  have hD' (p:FixedFrameMorseParameter E) (hp:p∈C) :
      actualLiteralBorelFrameDistance D p=actualAffineIntrinsicZoomDistance Q scale z o Lnorm p := by
    have heq : p.1=e := hp.1
    have hpoint (v:E) (hv:v∈closedBall (0:E) r) : p.1 • v∈Z := by
      apply hZ
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,heq,abs_of_pos he]
      exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hv) he.le
    exact hD _ (hpoint _ hp.2.1.1) _ (hpoint _ hp.2.2)
  refine ⟨?_,?_,?_⟩
  · intro k p hp A l
    obtain ⟨w,hw,hcrit,_,hp',hn'⟩ := Hsupport k p (hsub hp) A l
    exact ⟨w,hw,hcrit,hp',hn'⟩
  · intro W hW p hp A hA hJets i k hk
    have H := Hc p (hsub hp) A (2*W) 1 hA (by linarith) zero_le_one
      (fun w hw l hl=>by simpa only [one_mul] using hJets w hw l hl) i k hk
    simpa only [mul_one] using H
  · intro W hW p hp hp₁ hp₂ A hA R q hR hfreq hq hcontr hJets t ht
    rw [hD' p hp] at hfreq hcontr ⊢
    exact Hpoly p (hsub hp) hp₁ hp₂ A hA R (2*W) q hR hfreq (by linarith) hq hcontr hJets t ht

end
end Falconer
