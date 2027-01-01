import Falconer.SmoothPatchIntrinsicChargedAffineSpectralRaySmall
import Falconer.SmoothPatchMixedDiffuseChargedTangentNull
import Falconer.PlateAmbientSwap
import Falconer.SmoothPatchPreparedMaskShell
import Falconer.SmoothPatchShiftedMaskCompactAC
import Falconer.SmoothPatchParameterRectangleAC

namespace Falconer
open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff InnerProductSpace Manifold NNReal ENNReal
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_affine_mixed_diffuse_charged_shifted_AC_with_ray_small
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
    ∃ δ > 0, ∃ Log Exp : E×E→E, ∃ ExpS ExpT : Set (E×E), ∃ Ray : ℝ×(E×E)→E×E,
      ActualSharedSprayCertificate (actualMetricAffinePullback Gorig o Lnorm) U Exp Log ExpS ExpT Ray δ distLaw ∧ IsOpen ExpS ∧ IsOpen ExpT ∧ ContDiffOn ℝ ∞ Exp ExpS ∧ ContDiffOn ℝ ∞ Log ExpT ∧
      (∀ p∈ExpT,(p.1,Log p)∈ExpS ∧ Exp (p.1,Log p)=p.2) ∧
      (∀ p∈ExpS,(p.1,Exp p)∈ExpT ∧ Log (p.1,Exp p)=p.2) ∧ ball (0:E×E) δ⊆ExpT ∧      ∀ (ε a : ℝ) (ha : 0<a) (haε : a≤ε/2)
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
      ∀ {k : ℕ}
      (φ : EuclideanSpace ℝ (Fin k) → E)
      (Q' : Set (EuclideanSpace ℝ (Fin k)))
      (hQ : IsOpen Q') (hφ : ContDiffOn ℝ ∞ φ Q')
      (hiφ : InjOn φ Q') (hcφ : ∀ v∈Q',Function.Injective (fderiv ℝ φ v))
      (L : Set (EuclideanSpace ℝ (Fin k))) (hL : IsCompact L) (hLQ : L⊆Q')
      (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (s : ℝ≥0) (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
      (hDiffuse : ∀ y : E,∀ H : Submodule ℝ E,Module.finrank ℝ H=k →
        μ ((fun v=>Exp (y,v)) '' ({v | (y,v)∈ExpS}∩H))=0)
      (S σ nθ : ℝ) (hS : 0≤S) (hSs : S<s) (hσ : 0<σ) (hnθ : 0≤nθ)
      (hShell : ∀ (μ' ν' : Measure E) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
        (A B : Set E), IsCompact A → IsCompact B → Disjoint A B →
        A⊆ball (0:E) (min δ rShell) → B⊆ball (0:E) (min δ rShell) →
        ContinuousOn distLaw (A×ˢB) → (∀ p∈A×ˢB,0<distLaw p) →
        μ' Aᶜ=0 → ν' Bᶜ=0 → FrostmanBound μ' s → FrostmanBound ν' s →
        ∀ Gs : ℕ→Set (E×E),
        (∀ N,MeasurableSet (Gs N) ∧ Gs N⊆A×ˢB ∧
          radialCapEstimate (radialOriginalPinTest μ' ν' w (fun y x=>w x y)) (Gs N) S σ N) →
        ∀ (α : Measure ℝ) [hαf : IsFiniteMeasure α] (β : ℕ→Measure ℝ)
          [hβf : ∀ N,IsFiniteMeasure (β N)],
        α=(((μ'.prod ν').restrict (A×ˢB)).withDensity
              (fun p=>ENNReal.ofReal ((distLaw p)^(-nθ/2)))).map distLaw →
        (∀ N,β N=(((μ'.prod ν').restrict (Gs N)).withDensity
              (fun p=>ENNReal.ofReal ((distLaw p)^(-nθ/2)))).map distLaw) →
        (∃ C e : ℝ,0≤C ∧ 0<e ∧ ∀ N,
            (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ≤
              ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) →
        SmoothPatchPreparedMaskShell
          (((μ'.prod ν').restrict (A×ˢB)).withDensity
            (fun p=>ENNReal.ofReal ((shiftedPhysicalDistance distLaw p)^(-nθ/2)))) (shiftedPhysicalDistance distLaw) Gs),
      ((μ.prod (ν.restrict (φ '' L))).restrict
        {p : E×E | p∈ball (0:E×E) (min δ rShell) ∧ p.1≠p.2}).map distLaw≪volume := by
  obtain ⟨δ,hδ,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,hTang,hTrans⟩ :=
    exists_intrinsic_charged_affine_same_A_positive_spectral_with_ray_small z o Lnorm hs hU h0 hchart hGorig hG hp hsy hpull distLaw hLaw hIntrinsic
  refine ⟨δ,hδ,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,?_⟩
  intro ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA
  obtain ⟨hw,hLocal⟩ := hTrans ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA
  intro w k φ Q' hQ hφ hiφ hcφ L hL hLQ μ ν iμ iν s hμ hν hDiffuse S σ nθ hS hSs hσ hnθ hShell
  let μK := μ
  let νL := ν.restrict (φ '' L)
  let C := {p : E×E | p∈ball (0:E×E) (min δ rShell) ∧ p.1≠p.2}
  let V := EuclideanSpace ℝ (Fin k)
  let T' := (fun p : V×E=>(φ p.1,p.2)) ''
    {p | p.1∈L ∧ (φ p.1,p.2)∈ExpT ∧ Log (φ p.1,p.2)∈LinearMap.range (fderiv ℝ φ p.1).toLinearMap}
  have hT : (νL.prod μK) T'=0 :=
    smoothPatch_diffuse_charged_tangent_null μK νL Exp Log ExpS ExpT hET hLog.continuousOn hr hDiffuse
      φ Q' L hQ (hφ.of_le (by simp)) hL hLQ (hiφ.mono hLQ) (fun v hv=>hcφ v (hLQ hv))
  have hTswap : (μK.prod νL) (Prod.swap ⁻¹' T')=0 := by
    exact (FrostmanCube.plateAmbient_swap_mass_original νL μK T').trans hT
  let Strans : Set (E×V) := {p | p.2∈L ∧ (p.1,φ p.2)∈C ∧
    Log (φ p.2,p.1)∉LinearMap.range (fderiv ℝ φ p.2).toLinearMap}
  have hTr : ((μK.prod νL).restrict ((fun p:E×V=>(p.1,φ p.2)) '' Strans)).map distLaw≪volume := by
    apply smoothPatch_parameter_rectangles_AC μK νL distLaw hLaw φ Strans
    intro p hp
    have hpL : p.2∈L := hp.1
    have hpC : (p.1,φ p.2)∈C := hp.2.1
    have hpTrans := hp.2.2
    have hpQ := hLQ hpL
    obtain ⟨R,hR,hRQ⟩ := Metric.isOpen_iff.mp hQ p.2 hpQ
    have hball : p.1∈ball (0:E) (min δ rShell) ∧ φ p.2∈ball (0:E) (min δ rShell) := by
      have h := hpC.1
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at h
      exact h
    obtain ⟨r,hr,hrR,hA,hB,hdisj,hAr,hBr,hDcont,hDpos,hSpec⟩ :=
      hLocal φ p.1 p.2 R hR (hφ.mono hRQ) (hcφ p.2 hpQ) hball.1 hball.2 hpC.2 hpTrans
    let A := closedBall p.1 r
    let B := φ '' closedBall p.2 r
    refine ⟨r,hr,hB.measurableSet,?_⟩
    apply smoothPatch_original_rectangle_AC_of_normalized μK νL A B hA.measurableSet hB.measurableSet distLaw hLaw
    intro hμA hνB
    let μ' := (μK A)⁻¹ • μK.restrict A
    let ν' := (νL B)⁻¹ • νL.restrict B
    obtain ⟨iμ',hμ',hFμ'⟩ := smoothPatch_normalized_restrict_frostman μK A hA.measurableSet hμA hμ
    obtain ⟨iν',hν',hFν'⟩ := smoothPatch_normalized_restrict_frostman νL B hB.measurableSet hνB (hν.restrict _)
    letI : IsProbabilityMeasure μ' := iμ'
    letI : IsProbabilityMeasure ν' := iν'
    obtain ⟨l,b,hl,hlb,e,he,C₁,hC₁,Gs,α,hαf,β,hβf,hα,hαpos,hSupp,hData⟩ :=
      hSpec μ' ν' hμ' hν' s S hS hSs hFμ' hFν' σ nθ hσ hnθ
    letI : IsFiniteMeasure α := hαf
    letI : ∀ N,IsFiniteMeasure (β N) := hβf
    have hMask := hShell μ' ν' A B hA hB hdisj hAr hBr hDcont hDpos hμ' hν' hFμ' hFν' Gs
      (fun N=>⟨(hData N).1,(hData N).2.1,(hData N).2.2.1⟩) α β hα
      (fun N=>(hData N).2.2.2.1) ⟨C₁,e,hC₁,he,fun N=>(hData N).2.2.2.2⟩
    exact smoothPatch_shifted_mask_original_AC_of_compact μ' ν' A B hA hB hμ' hν' distLaw hLaw hDcont hDpos nθ hnθ Gs hMask
  have hνL : νL (φ '' L)ᶜ = 0 := by
    rw [Measure.restrict_apply' ((hL.image_of_continuousOn (hφ.continuousOn.mono hLQ)).measurableSet),compl_inter_self,measure_empty]
  have hProd : (μK.prod νL) ((univ:Set E)×ˢ (φ '' L))ᶜ=0 :=
    Measure.measure_prod_compl_eq_zero (by simp) hνL
  refine Measure.AbsolutelyContinuous.mk ?_
  intro t ht ht0
  rw [Measure.map_apply hLaw ht,Measure.restrict_apply (hLaw ht)]
  have hNullT : (μK.prod νL) (distLaw ⁻¹' t ∩ (Prod.swap ⁻¹' T'))=0 :=
    measure_mono_null inter_subset_right hTswap
  have hNullTr := hTr ht0
  rw [Measure.map_apply hLaw ht,Measure.restrict_apply (hLaw ht)] at hNullTr
  apply measure_mono_null _ (measure_union_null (measure_union_null hNullT hNullTr) hProd)
  rintro p ⟨hpt,hpc⟩
  obtain ⟨x,y⟩ := p
  by_cases hp : (x,y)∈(univ:Set E)×ˢ(φ '' L)
  · change x∈(univ:Set E) ∧ y∈φ '' L at hp
    obtain ⟨_,⟨v,hv,rfl⟩⟩ := hp
    left
    by_cases hTan : Log (φ v,x)∈LinearMap.range (fderiv ℝ φ v).toLinearMap
    · left
      have hswap : (φ v,x)∈ball (0:E×E) δ := by
        have h : (x,φ v)∈ball (0:E×E) δ := ball_subset_ball (min_le_left _ _) hpc.1
        rw [mem_ball,Prod.dist_eq,max_lt_iff] at h ⊢
        exact ⟨h.2,h.1⟩
      exact ⟨hpt,⟨(v,x),⟨hv,hV hswap,hTan⟩,rfl⟩⟩
    · right
      exact ⟨hpt,⟨(x,v),⟨hv,hpc,hTan⟩,rfl⟩⟩
  · exact Or.inr hp
end Falconer
