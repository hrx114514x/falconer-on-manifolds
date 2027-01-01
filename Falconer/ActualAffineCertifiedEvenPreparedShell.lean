import Falconer.ActualAffineCertifiedEvenCompactAvailable
import Falconer.ActualSharedSprayCompactPairLaw
import Falconer.ActualPositivePreparedFullCaps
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
theorem actual_affine_certified_even_prepared_shell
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
        actualAffineIntrinsicZoomDistance Q scale z o Lnorm p) :
    ∃ rLocal>0, ∀ (C D : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z →
      Disjoint P Z → P⊆closedBall (0:E) rLocal → Z⊆closedBall (0:E) rLocal →
      (∀ y∈D.carrier,coord.symm y∈P) → (∀ x∈C.carrier,coord.symm x∈Z) →
      ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hroot : (μ.map coord) C.carrier=1) (hroot' : (ν.map coord) D.carrier=1)
      (hμZ : μ Zᶜ=0) (hνP : ν Pᶜ=0)
      (rel : Set (E×E)) (hrel : 0<(μ.prod ν) rel)
      (vol : Measure E) [vol.IsAddHaarMeasure]
      (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
      (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
      (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
      (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
      {Kμ Kν s t : ℝ}
      (hKμ : 0≤Kμ) (hKν : 0≤Kν)
      (hFμ : ∀ y r,0<r → μ (closedBall y r)≤ENNReal.ofReal (Kμ*r^s))
      (hFν : ∀ y r,0<r → ν (closedBall y r)≤ENNReal.ofReal (Kν*r^s))
      (hs : (k:ℝ)<s) (hst : (k:ℝ)≤t) (hts : t<s) (hsd : s≤d) (hsmall : s<(k:ℝ)+1/2)
      (hdeep : ∀ q, s-1≤q → q<(k:ℝ) →
        ∃ t' εRen : ℝ,0≤t' ∧ t'≤t ∧ 0<εRen ∧
         ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n k q t' (q-((k-1:ℕ):ℝ)) εRen 1 M)
      (σ : ℝ) (hσ : 0<σ) (nθ : ℕ)
      (hShell : IntrinsicChargedLocalShell Dlaw
        (fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))) δ s k σ nθ),
      ActualPositivePreparedShell (μ.prod ν) Dlaw rel := by
  obtain ⟨r,hrpos,hprep⟩ := actual_affine_certified_even_compact_available coord hd k hk hde z o Lnorm hδ hU hG hp hsy Dlaw Exp Log S T Ray hCert hS hT hExp hLog hr hl hIntrinsic
    ε a ha haε O hO hSphere Φ hΦ w₀ hExt hTouch
  refine ⟨min r (δ/2),lt_min hrpos (half_pos hδ),?_⟩
  intro C D P Z hP hZ hcP hcZ hsep hPs hZs hD hC μ ν iμ iν hroot hroot' hμZ hνP rel hrel
    vol ivol iso basis volE ivolE volP ivolP Kμ Kν s t hKμ hKν hFμ hFν hs hst hts hsd hsmall hdeep σ hσ nθ hShell
  let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
  have hAvail : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν w (fun y x=>w x y)) (Z×ˢP) k :=
    hprep C D P Z hP hZ hcP hcZ hsep
      (hPs.trans (closedBall_subset_closedBall (min_le_left _ _)))
      (hZs.trans (closedBall_subset_closedBall (min_le_left _ _))) hD hC
      μ ν hroot hroot' rel hrel vol iso basis volE volP hKμ hKν hFμ hFν hs hst hts hsd hsmall hdeep
  have hAr : Z⊆ball (0:E) δ := hZs.trans (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ)))
  have hBr : P⊆ball (0:E) δ := hPs.trans (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ)))
  obtain ⟨hDc,hDp⟩ := actual_shared_spray_compact_pair_law hCert hG.continuousOn hLog.continuousOn hLogBall Z P hAr hBr hsep.symm
  exact actual_positive_prepared_of_full_caps μ ν Z P hZ hP hsep.symm hμZ hνP rel hrel Dlaw hLaw hDc hDp
    w δ s k σ hAr hBr ⟨Kμ,hKμ,hFμ⟩ ⟨Kν,hKν,hFν⟩ hσ nθ hAvail hShell
end
end FrostmanCube
end Falconer
