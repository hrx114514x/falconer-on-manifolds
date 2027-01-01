import Falconer.IntrinsicAffineOddPositiveNormalizedShiftedPreparedRelationRaySmall

namespace Falconer
open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff InnerProductSpace Manifold NNReal ENNReal
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_affine_common_positive_normalized_shifted_prepared_relation_with_ray_small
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
      ∀ (d : ℕ) (hd : 2≤d) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (s : ℝ≥0) (hs : (d:ℝ)/2<(s:ℝ)) (hsUpper : (s:ℝ)<(d:ℝ)/2+1/2)
      (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
      (rel : Set (E×E)) (hrel : MeasurableSet rel) (hrelC : rel⊆C) (hpos : 0<(μ.prod ν) rel)
      (hSym : ∀ p∈C,distLaw p=distLaw p.swap)
      (σ : ℝ) (hσ : 0<σ)
      (hEven : Even d → NormalizedLocalPreparedShell μ ν (shiftedPhysicalDistance distLaw) rel)
      (hOddShell : ¬Even d → IntrinsicChargedLocalShellShifted distLaw w
        (max (min δ₁ rShell) (min δ₂ rShell)) s ((d:ℝ)/2) σ ((d:ℝ)-1))
      (hOddDiffuse : ¬Even d →
        ∀ (μ' ν' : Measure E) [IsFiniteMeasure μ'] [IsFiniteMeasure ν'],
        FrostmanBound μ' s → FrostmanBound ν' s →
        (∀ y : E,∀ H : Submodule ℝ E,Module.finrank ℝ H=(d+1)/2 →
          μ' ((fun v=>Exp (y,v)) '' ({v | (y,v)∈ExpS}∩H))=0) →
        (∀ y : E,∀ H : Submodule ℝ E,Module.finrank ℝ H=(d+1)/2 →
          ν' ((fun v=>Exp (y,v)) '' ({v | (y,v)∈ExpS}∩H))=0) →
        0<(μ'.prod ν') rel → NormalizedLocalPreparedShell μ' ν' (shiftedPhysicalDistance distLaw) rel),
      ∃ Γ⊆rel,MeasurableSet Γ ∧ 0<(μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map distLaw≪volume := by
  obtain ⟨δ₁,hδ₁,δ₂,hδ₂,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,hOdd⟩ :=
    exists_intrinsic_affine_odd_positive_normalized_shifted_prepared_relation_with_ray_small z o Lnorm hs hU h0 hchart hGorig hG hp hsy hpull distLaw hLaw hIntrinsic
  refine ⟨δ₁,hδ₁,δ₂,hδ₂,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,?_⟩
  intro ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA w C d hd μ ν iμ iν s hs' hsUpper hμ hν rel hrel hrelC hpos hSym
    σ hσ hEven hOddShell hOddDiffuse
  by_cases he : Even d
  · exact normalized_local_prepared_positive_original_shifted μ ν distLaw hLaw rel hrel (hEven he)
  · let k := (d+1)/2
    have hde : d+1=2*k := by
      have hn : d%2=1 := by rw [Nat.even_iff] at he; omega
      dsimp [k]
      omega
    have hk : 2≤k := by omega
    have hder : (d:ℝ)+1=2*(k:ℝ) := by exact_mod_cast hde
    have hss : (k:ℝ)*2-1<2*(s:ℝ) := by linarith
    have hd' : (2:ℝ)≤d := by exact_mod_cast hd
    exact hOdd ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA k hk μ ν s hss hμ hν rel hrel hrelC hpos hSym
      ((d:ℝ)/2) σ ((d:ℝ)-1) (by positivity) hs' hσ (by linarith) (hOddShell he) (hOddDiffuse he)
end Falconer
