import Falconer.IntrinsicAffineCommonPositiveNormalizedShiftedPreparedRelationRaySmall
import Falconer.ActualAffineCertifiedEvenNormalizedShiftedShellSmall
import Falconer.ActualAffineCertifiedOddDiffuseNormalizedShiftedShellSmall

namespace Falconer
open FrostmanCube
open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff InnerProductSpace Manifold NNReal ENNReal
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_affine_common_positive_actual_shifted_relation_small
    {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    {Gorig : E→E→L[ℝ] E} {U : Set E} {Q : M→E→ℝ} (z : M) (o : E) (Lnorm : E≃L[ℝ] E)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : (0:E)∈U)
    (hchart : (fun u:E=>o+Lnorm u) '' U ⊆ (chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x∈U,∀ v≠0,0<⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsy : ∀ x∈U,∀ v w,⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ =
      ⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (hpull : ∀ u∈(fun u:E=>o+Lnorm u) '' U,∀ v:E,
      ⟪Gorig u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (distLaw : E×E→ℝ) (hLaw : Measurable distLaw)
    (hIntrinsic : ∀ p:E×E,p.1∈U→p.2∈U→
      distLaw p=sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm p.2))
        ((chartAt E z).symm (o+Lnorm p.1))=>scale*P.length) '' univ)) :
    ∃ δ₁>0, ∃ δ₂>0, ∃ Log Exp : E×E→E, ∃ ExpS ExpT : Set (E×E), ∃ Ray : ℝ×(E×E)→E×E,
      ActualSharedSprayCertificate (actualMetricAffinePullback Gorig o Lnorm) U Exp Log ExpS ExpT Ray δ₁ distLaw ∧ IsOpen ExpS ∧ IsOpen ExpT ∧ ContDiffOn ℝ ∞ Exp ExpS ∧ ContDiffOn ℝ ∞ Log ExpT ∧
      (∀ p∈ExpT,(p.1,Log p)∈ExpS ∧ Exp (p.1,Log p)=p.2) ∧
      (∀ p∈ExpS,(p.1,Exp p)∈ExpT ∧ Log (p.1,Exp p)=p.2) ∧ ball (0:E×E) δ₁⊆ExpT ∧
      ∀ (ε a : ℝ) (ha : 0<a) (haε : a≤ε/2)
        (O : Set E) (hO : IsOpen O) (hSphere : ∀ q:E, ‖q‖=1 → q∈O)
        (Φraw : E×E→ℝ) (hΦ : ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*(a/80))))
        (w₀ : FixedFrameMorseParameter E→E) (hWm : Measurable w₀),
      (∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
        let d := sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y)) => scale * path.length) '' univ)
        let f := fun w => Φraw (w,y)-Φraw (w,x)
        ∃ w:E, ‖w‖=1 ∧ f w=d ∧ f (-w)= -d ∧ ∀ w:E, ‖w‖=1 → -d≤f w ∧ f w≤d) →
      (∀ p ∈ Icc (-(ε/2)) (ε/2) ×ˢ retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
        p.1=a → 0<p.2.2.1 →
        ‖w₀ p‖=1 ∧ Φraw (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φraw (w₀ p,a • p.2.1) =
          actualAffineIntrinsicZoomDistance Q scale z o Lnorm p) →
      ∀ (rShell:ℝ) (hrShell:0<rShell) (hShellA:rShell≤a/80),
      let w := fun x y : E => w₀ (smoothPatchPhysicalMorseParameter a (x,y))
      let C := {p : E×E | p∈ball (0:E×E) (min (min δ₁ δ₂) rShell) ∧ p.1≠p.2}
      ∀ (d : ℕ) (hd : 2≤d) (coord : E≃L[ℝ] (Fin d→ℝ)),
      ∃ r>0,∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (s : ℝ≥0) (t : ℝ) (hs : (d:ℝ)/2<(s:ℝ)) (hsUpper : (s:ℝ)<(d:ℝ)/2+1/2)
      (hst : (d:ℝ)/2≤t) (hts : t<(s:ℝ)) (hsd : (s:ℝ)≤d) (hsdim : (s:ℝ)≤(Module.finrank ℝ E:ℝ))
      (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
      (rel : Set (E×E)) (hrel : MeasurableSet rel)
      (hrelR : rel⊆{p : E×E | p∈ball (0:E×E) r ∧ p.1≠p.2}) (hpos : 0 < (μ.prod ν) rel)
      (vol : Measure E) [vol.IsAddHaarMeasure]
      (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
      (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
      (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
      (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
      (σ : ℝ) (hσ : 0<σ) (rectBudget : ℝ) (hrect : 0<rectBudget)
      (hRenEven : Even d → ∀ q, (s:ℝ)-1≤q → q<((d/2:ℕ):ℝ) →
          ∃ t' εRen : ℝ,0≤t' ∧ t'≤t ∧ 0<εRen ∧
          ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n (d/2) q t' (q-((d/2-1:ℕ):ℝ)) εRen 1 M)
      (hRenOdd : ¬Even d → ∀ omegaVal b : ℝ, 0<omegaVal → omegaVal≤1 → 0<b →
          ∀ q, (s:ℝ)-1≤q → q<(d:ℝ)/2 →
          ∃ t' εRen : ℝ,0≤t' ∧ t'≤t ∧ 0<εRen ∧
          ((∃ κ : ℝ,0≤κ ∧ κ≤q ∧ κ≤omegaVal*b ∧
            ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n ((d+1)/2) q t' κ εRen 1 M) ∨
          (∃ ℓ : ℕ,(ℓ:ℝ)<q ∧ q<(ℓ+1:ℕ) ∧
            ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n (ℓ+1) q t' (q-(ℓ:ℝ)) εRen 1 M)))
      (hShell : IntrinsicChargedLocalShellShifted distLaw w rShell s ((d:ℝ)/2) σ ((d:ℝ)-1))
      (hOddMask : ¬Even d → ∀ (μ' ν' : Measure E) [IsFiniteMeasure μ'] [IsFiniteMeasure ν'],
        FrostmanBound μ' s → FrostmanBound ν' s →
        (∀ x:E,∀ H:Submodule ℝ E,Module.finrank ℝ H=(d+1)/2 →
          μ' ((fun v=>Exp (x,v)) '' ({v | (x,v)∈ExpS}∩H))=0) →
        (∀ x:E,∀ H:Submodule ℝ E,Module.finrank ℝ H=(d+1)/2 →
          ν' ((fun v=>Exp (x,v)) '' ({v | (x,v)∈ExpS}∩H))=0) →
        0 < (μ'.prod ν') rel →
        ActualOddNormalizedRootMaskInput coord μ' ν' Log rel ((d+1)/2)
          (min δ₁ rShell) rectBudget s ((d:ℝ)/2) σ (d-1) (shiftedPhysicalDistance distLaw) w),
      ∃ Γ⊆rel,MeasurableSet Γ ∧ 0 < (μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map distLaw≪volume := by
  obtain ⟨δ₁,hδ₁,δ₂,hδ₂,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,hCommon⟩ :=
    exists_intrinsic_affine_common_positive_normalized_shifted_prepared_relation_with_ray_small z o Lnorm hs hU h0 hchart hGorig hG hp hsy hpull distLaw hLaw hIntrinsic
  refine ⟨δ₁,hδ₁,δ₂,hδ₂,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,?_⟩
  intro ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA w C d hd coord
  let rC := min (min δ₁ δ₂) rShell
  have hrC : 0<rC := lt_min (lt_min hδ₁ hδ₂) hrShell
  have hdpos : 0<d := by omega
  have hθ : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by simpa using (Nat.cast_sub (R:=ℝ) (by omega : 1≤d))
  have hSym : ∀ p∈C,distLaw p=distLaw p.swap := fun p hp=>
    hCert.symmetric p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp.1)
  by_cases he : Even d
  · let k := d/2
    have hde : d=2*k := by
      have hn := Nat.even_iff.mp he
      dsimp [k]
      omega
    have hk : 1≤k := by omega
    have hkr : (d:ℝ)/2=k := by
      have H : (d:ℝ)=2*(k:ℝ) := by exact_mod_cast hde
      linarith
    obtain ⟨r,hrpos,hprep⟩ := actual_affine_certified_even_normalized_shifted_shell_small coord hdpos k hk hde z o Lnorm hδ₁ hU hG hp hsy
      distLaw Exp Log ExpS ExpT Ray hCert hV hLaw hES hET hExp hLog hr hl hIntrinsic ε a ha haε O hO hSphere Φraw hΦ w₀ hExt hTouch rShell hrShell hShellA
    refine ⟨min r rC,lt_min hrpos hrC,?_⟩
    intro μ ν iμ iν s t hs' hsUpper hst hts hsd hsdim hμ hν rel hrel hrelR hpos vol ivol iso basis volE ivolE volP ivolP σ hσ rectBudget hrect hRenEven hRenOdd hShell hOddMask
    have hR : rel⊆{p | p.1∈ball (0:E) r ∧ p.2∈ball (0:E) r ∧ p.1≠p.2} := by
      intro p hp
      have hh := ball_subset_ball (min_le_left _ _) (hrelR hp).1
      have h₀ : p.1∈ball (0:E) r ∧ p.2∈ball (0:E) r := by
        simpa [mem_ball,Prod.norm_def,max_lt_iff] using hh
      exact ⟨h₀.1,h₀.2,(hrelR hp).2⟩
    have hsh : IntrinsicChargedLocalShellShifted distLaw w (min δ₁ rShell) s k σ (d-1:ℕ) := by
      rw [←hkr,hθ]
      exact intrinsicChargedLocalShellShifted_mono _ _ (min_le_right _ _) hShell
    have hprep' := hprep μ ν rel hrel hR hpos vol iso basis volE volP s t hμ hν
      (by rwa [←hkr]) (by rwa [←hkr]) hts hsd (by rwa [←hkr]) (hRenEven he) σ hσ (d-1) hsh
    exact normalized_local_prepared_positive_original_shifted μ ν distLaw hLaw rel hrel hprep'
  · let k := (d+1)/2
    have hde : d=2*k-1 := by
      have hn : d%2=1 := by rw [Nat.even_iff] at he; omega
      dsimp [k]
      omega
    have hk : 2≤k := by omega
    obtain ⟨r,hrpos,hr₁,hprep⟩ := actual_affine_certified_odd_diffuse_normalized_shifted_shell_small coord hdpos k hk hde z o Lnorm hδ₁ hU hG hp hsy
      distLaw Exp Log ExpS ExpT Ray hCert hV hLaw hES hET hExp hLog hr hl hIntrinsic ε a ha haε O hO hSphere Φraw hΦ w₀ hExt hTouch rShell hrShell hShellA
    refine ⟨min r rC,lt_min hrpos hrC,?_⟩
    intro μ ν iμ iν s t hs' hsUpper hst hts hsd hsdim hμ hν rel hrel hrelR hpos vol ivol iso basis volE ivolE volP ivolP σ hσ rectBudget hrect hRenEven hRenOdd hShell hOddMask
    have hR : rel⊆{p | p.1∈ball (0:E) r ∧ p.2∈ball (0:E) r ∧ p.1≠p.2} := by
      intro p hp
      have hh := ball_subset_ball (min_le_left _ _) (hrelR hp).1
      have h₀ : p.1∈ball (0:E) r ∧ p.2∈ball (0:E) r := by
        simpa [mem_ball,Prod.norm_def,max_lt_iff] using hh
      exact ⟨h₀.1,h₀.2,(hrelR hp).2⟩
    have hrelC : rel⊆C := fun p hp=>⟨ball_subset_ball (min_le_right _ _) (hrelR hp).1,(hrelR hp).2⟩
    apply hCommon ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA d hd μ ν s hs' hsUpper hμ hν rel hrel hrelC hpos hSym σ hσ
      (fun hn=>(he hn).elim) (fun _=>intrinsicChargedLocalShellShifted_mono _ _ (max_le (min_le_right _ _) (min_le_right _ _)) hShell)
    intro _ μ' ν' iμ' iν' hμ' hν' hdμ hdν hpos'
    have hMask := actualOddNormalizedRootMaskInput_mono coord μ' ν' Log rel k rectBudget s ((d:ℝ)/2) σ (d-1) (shiftedPhysicalDistance distLaw) w
      hr₁ (hOddMask he μ' ν' hμ' hν' hdμ hdν hpos')
    exact hprep μ' ν' rel hrel hR hpos' rectBudget hrect vol iso basis volE volP s t hμ' hν' hs' hsdim hsUpper hst hts hsd hdμ hdν
      (hRenOdd he) σ hσ (d-1) hMask
end Falconer
