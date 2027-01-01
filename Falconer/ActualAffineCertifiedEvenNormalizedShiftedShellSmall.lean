import Falconer.ActualAffineCertifiedEvenCompactAvailable
import Falconer.ActualSharedSprayCompactPairLaw
import Falconer.ActualShiftedPositivePreparedFullCaps
import Falconer.NormalizedLocalPreparedOfActualRoots
open Set Metric MeasureTheory ChartedSpace Filter
open scoped NNReal ENNReal ContDiff InnerProductSpace Manifold
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
/-- Actual even directional preparation on the exact certified shared
affine spray. One literal complete half-open rectangle is retained,
and the genuine Log bootstrap is transported to the very same A
angular parameter at both endpoints. -/
theorem actual_affine_certified_even_normalized_shifted_shell_small
    (coord : E≃L[ℝ] (Fin d→ℝ)) (hd : 0<d) (k : ℕ) (hk : 1≤k) (hde : d=2*k)
    {G : E→E→L[ℝ] E} {U : Set E} {Q : M→E→ℝ} (z:M) (o:E) (Lnorm:E≃L[ℝ] E)
    {scale δ : ℝ} (hδ : 0<δ) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x∈U,∀ v≠0,0<⟪G x v,v⟫_ℝ)
    (hsy : ∀ x∈U,∀ v w,⟪G x v,w⟫_ℝ=⟪G x w,v⟫_ℝ)
    (Dlaw : E×E→ℝ) (Exp Log : E×E→E) (S T : Set (E×E)) (Ray : ℝ×(E×E)→E×E)
    (hCert : ActualSharedSprayCertificate G U Exp Log S T Ray δ Dlaw)
    (hLogBall : ball (0:E×E) δ⊆T) (hLaw : Measurable Dlaw)
    (hS : IsOpen S) (hT : IsOpen T) (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hr : ∀ p∈T,(p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)
    (hl : ∀ p∈S,(p.1,Exp p)∈T ∧ Log (p.1,Exp p)=p.2)
    (hIntrinsic : ∀ p:E×E,p.1∈U→p.2∈U→
      Dlaw p=sInf ((fun P:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm p.2))
        ((chartAt E z).symm (o+Lnorm p.1))=>scale*P.length) '' univ))
    (ε a : ℝ) (ha : 0<a) (haε : a≤ε/2)
    (O : Set E) (hO : IsOpen O) (hSphere : ∀ q:E,‖q‖=1→q∈O)
    (Φ : E×E→ℝ) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢball (0:E) (9*(a/80))))
    (w₀ : FixedFrameMorseParameter E→E)
    (hExt : ∀ x∈closedBall (0:E) (a/80),∀ y∈closedBall (0:E) (a/80),
        let d := sInf ((fun path:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ)
        let f := fun w=>Φ (w,y)-Φ (w,x)
        ∃ w:E,‖w‖=1 ∧ f w=d ∧ f (-w)= -d ∧ ∀ w:E,‖w‖=1→ -d≤f w ∧ f w≤d)
    (hTouch : ∀ p∈Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      p.1=a → 0<p.2.2.1 → ‖w₀ p‖=1 ∧ Φ (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w₀ p,a • p.2.1)=
        actualAffineIntrinsicZoomDistance Q scale z o Lnorm p)
    (rShell:ℝ) (hrShell:0<rShell) (hShellA:rShell≤a/80) :
    ∃ rLocal>0, ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (rel : Set (E×E)) (hrel : MeasurableSet rel) (hR : rel⊆{p | p.1∈ball (0:E) rLocal ∧ p.2∈ball (0:E) rLocal ∧ p.1≠p.2})
      (hpos : 0 < (μ.prod ν) rel)
      (vol : Measure E) [vol.IsAddHaarMeasure]
      (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
      (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
      (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
      (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
      (s t : ℝ)
      (hFμ : FrostmanBound μ s) (hFν : FrostmanBound ν s)
      (hs : (k:ℝ)<s) (hst : (k:ℝ)≤t) (hts : t<s) (hsd : s≤d) (hsmall : s<(k:ℝ)+1/2)
      (hdeep : ∀ q, s-1≤q → q<(k:ℝ) →
        ∃ t' εRen : ℝ,0≤t' ∧ t'≤t ∧ 0<εRen ∧
         ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n k q t' (q-((k-1:ℕ):ℝ)) εRen 1 M)
      (σ : ℝ) (hσ : 0<σ) (nθ : ℕ)
      (hShell : IntrinsicChargedLocalShellShifted Dlaw
        (fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))) (min δ rShell) s k σ nθ),
      NormalizedLocalPreparedShell μ ν (shiftedPhysicalDistance Dlaw) rel := by
  obtain ⟨r,hrpos,hprep⟩ := actual_affine_certified_even_compact_available coord hd k hk hde z o Lnorm hδ hU hG hp hsy Dlaw Exp Log S T Ray hCert hS hT hExp hLog hr hl hIntrinsic
    ε a ha haε O hO hSphere Φ hΦ w₀ hExt hTouch
  let r₀ := min δ rShell
  have hr₀ : 0<r₀ := lt_min hδ hrShell
  let rLocal := min r (r₀/2)
  have hrLocal : 0<rLocal := lt_min hrpos (half_pos hr₀)
  refine ⟨rLocal,hrLocal,?_⟩
  intro μ ν iμ iν rel hrel hR hpos vol ivol iso basis volE ivolE volP ivolP s t hFμ hFν hs hst hts hsd hsmall hdeep σ hσ nθ hShell
  apply normalized_local_prepared_shell_of_actual_positive_roots coord μ ν s hFμ hFν 0 rLocal hrLocal (shiftedPhysicalDistance Dlaw) rel hrel hpos hR
  intro C D P Z A B hP hZ hcP hcZ hsep hPs hZs hC hD hAm hBm hApos hBpos μ' ν' hμ'p hν'p hμ'P hν'Z hμ'C hν'D hμ'F hν'F hpos'
  letI : IsProbabilityMeasure μ' := hμ'p
  letI : IsProbabilityMeasure ν' := hν'p
  obtain ⟨Kμ,hKμ,hμF⟩ := hμ'F
  obtain ⟨Kν,hKν,hνF⟩ := hν'F
  let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
  have hAvail : radialAvailable (μ'.prod ν') (radialOriginalPinTest μ' ν' w (fun y x=>w x y)) (P×ˢZ) k :=
    hprep C D Z P hZ hP hcZ hcP hsep.symm
      (hZs.trans (closedBall_subset_closedBall (min_le_left _ _)))
      (hPs.trans (closedBall_subset_closedBall (min_le_left _ _))) hD hC
      μ' ν' hμ'C hν'D rel hpos' vol iso basis volE volP hKμ hKν hμF hνF hs hst hts hsd hsmall hdeep
  have hAr : P⊆ball (0:E) r₀ := hPs.trans (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₀)))
  have hBr : Z⊆ball (0:E) r₀ := hZs.trans (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₀)))
  obtain ⟨hDc,hDp⟩ := actual_shared_spray_compact_pair_law hCert hG.continuousOn hLog.continuousOn hLogBall
    P Z (hAr.trans (ball_subset_ball (min_le_left _ _))) (hBr.trans (ball_subset_ball (min_le_left _ _))) hsep
  exact actual_shifted_positive_prepared_of_full_caps μ' ν' P Z hP hZ hsep hμ'P hν'Z rel hpos' Dlaw hLaw hDc hDp
    w r₀ s k σ hAr hBr ⟨Kμ,hKμ,hμF⟩ ⟨Kν,hKν,hνF⟩ hσ nθ hAvail hShell
end
end FrostmanCube
end Falconer
