import Falconer.IntrinsicAffineCommonPositiveActualRelation
import Falconer.ActualAffinePhaseWitness
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal
namespace Falconer
open FrostmanCube
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
/-- The actual hard Ren lower bounds, restricted to the exact narrow
dimension bands used by the common even/odd local proof. -/
def ActualRenNarrowInput {d : ℕ} (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d)) : Prop :=
  ∀ s t : ℝ,(d:ℝ)/2<s → s<(d:ℝ)/2+1/2 → (d:ℝ)/2 ≤ t → t<s →
    (Even d  →  ∀ q,s-1 ≤ q  →  q<((d/2:ℕ):ℝ)  →
      ∃ t' εRen : ℝ,0 ≤ t' ∧ t' ≤ t ∧ 0<εRen ∧
        ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,
          renGraphDualNiceLowerAt basis n (d/2) q t' (q-((d/2-1:ℕ):ℝ)) εRen 1 M) ∧
    (¬Even d  →  ∀ omegaVal b : ℝ,0<omegaVal → omegaVal ≤ 1 → 0<b →
      ∀ q,s-1 ≤ q → q<(d:ℝ)/2 → ∃ t' εRen : ℝ,0 ≤ t' ∧ t' ≤ t ∧ 0<εRen ∧
        ((∃ κ : ℝ,0 ≤ κ ∧ κ ≤ q ∧ κ ≤ omegaVal*b ∧
          ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n ((d+1)/2) q t' κ εRen 1 M) ∨
        (∃ ℓ : ℕ,(ℓ:ℝ)<q ∧ q<(ℓ+1:ℕ) ∧
          ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n (ℓ+1) q t' (q-(ℓ:ℝ)) εRen 1 M)))
/-- The only remaining masked analytic input refers to the actual
normalized metric, the exact shared spray and the same intrinsic phase
constructed above. The even and charged estimates use the full-product
weighted shell, while the diffuse odd case uses the genuine varying
coarse rectangle shell. No prepared relation or AC conclusion is assumed. -/
def ActualAffineMaskedAnalyticInput {d : ℕ} (coord : E≃L[ℝ] (Fin d → ℝ))
    (Gorig : E → E→L[ℝ] E) (U : Set E) (Q : M → E → ℝ) (scale : ℝ)
    (z : M) (o:E) (L:E≃L[ℝ] E) (distLaw:E×E → ℝ) : Prop :=
  ∀ (δ : ℝ) (Exp Log:E×E → E) (S T:Set (E×E)) (Ray : ℝ×(E×E) → E×E),
    ActualSharedSprayCertificate (actualMetricAffinePullback Gorig o L) U Exp Log S T Ray δ distLaw  →
    IsOpen S  →  IsOpen T  →  ContDiffOn ℝ ∞ Exp S  →  ContDiffOn ℝ ∞ Log T  →
    (∀ p∈T,(p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)  →
    (∀ p∈S,(p.1,Exp p)∈T ∧ Log (p.1,Exp p)=p.2)  →
    ball (0:E×E) δ⊆T  →
    ∀ (ε a:ℝ) (O:Set E) (Φ:E×E → ℝ) (w₀:FixedFrameMorseParameter E → E),
      ActualAffinePhaseWitness Q scale z o L ε a O Φ w₀  →
    ∀ s:ℝ,(d:ℝ)/2<s → s<(d:ℝ)/2+1/2 →
      ∃ σ>0,∃ rectBudget>0,
      let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
      IntrinsicChargedLocalShell distLaw w (a/80) s ((d:ℝ)/2) σ ((d:ℝ)-1) ∧
      (¬Even d → ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        FrostmanBound μ s  →  FrostmanBound ν s  →
        (∀ x:E,∀ H:Submodule ℝ E,Module.finrank ℝ H=(d+1)/2  →
          μ ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0)  →
        (∀ x:E,∀ H:Submodule ℝ E,Module.finrank ℝ H=(d+1)/2  →
          ν ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0)  →
        ∀ rel : Set (E×E),MeasurableSet rel  →
        rel⊆{p : E×E | p∈ball (0:E×E) (min δ (a/80)) ∧ p.1≠p.2}  →
        0 < (μ.prod ν) rel  →
        ActualOddNormalizedRootMaskInput coord μ ν Log rel ((d+1)/2)
          (min δ (a/80)) rectBudget s ((d:ℝ)/2) σ (d-1) distLaw w)

theorem exists_actual_affine_positive_local_ac_radius
    (d : ℕ) (hd : 2 ≤ d) (coord : E≃L[ℝ] (Fin d → ℝ))
    [Fact (Module.finrank ℝ E=d)]
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (d-1)))]
    (vol : Measure E) [vol.IsAddHaarMeasure]
    (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
    (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
    (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
    (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
    (hRen : ActualRenNarrowInput basis)
    {Gorig : E → E→L[ℝ] E} {U : Set E} {z : M} {Q : M → E → ℝ} {scale : ℝ}
    (o:E) (L:E≃L[ℝ] E) (hs : 0<scale) (hU : IsOpen U) (h0 : (0:E)∈U)
    (hUchart : (fun u:E=>o+L u) '' U⊆(chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+L u) '' U))
    (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o L) U)
    (hp : ∀ x∈U,∀ v≠0,0<⟪actualMetricAffinePullback Gorig o L x v,v⟫_ℝ)
    (hsy : ∀ x∈U,∀ v w,⟪actualMetricAffinePullback Gorig o L x v,w⟫_ℝ=⟪actualMetricAffinePullback Gorig o L x w,v⟫_ℝ)
    (hG0 : actualMetricAffinePullback Gorig o L 0=ContinuousLinearMap.id ℝ E)
    (hpull : ∀ u∈(fun u:E=>o+L u) '' U,∀ v:E,
      ⟪Gorig u v,v⟫_ℝ=scale^2*Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm (range (𝓘(ℝ,E))) u v))
    (hnz : ∃ x:E,‖x‖≠0)
    (distLaw : E×E → ℝ) (hLaw : Measurable distLaw)
    (hIntrinsic : ∀ p:E×E,p.1∈U → p.2∈U →
      distLaw p=sInf ((fun P:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+L p.2))
        ((chartAt E z).symm (o+L p.1))=>scale*P.length) '' univ))
    (hAnalytic : ActualAffineMaskedAnalyticInput coord Gorig U Q scale z o L distLaw) :
    ∃ r>0,ball (0:E) r⊆U ∧
      ∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s:ℝ),(d:ℝ)/2<s → s<(d:ℝ)/2+1/2 →
      FrostmanBound μ s → FrostmanBound ν s →
      ∀ R : Set (E×E),MeasurableSet R  →
        R⊆{p : E×E | p∈ball (0:E×E) r ∧ p.1≠p.2}  →
        0 < (μ.prod ν) R  →
        ∃ Γ⊆R,MeasurableSet Γ ∧ 0 < (μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map distLaw ≪ volume := by
  letI : Fact (Module.finrank ℝ E=(d-1)+1) := ⟨by rw [Fact.out (p:=Module.finrank ℝ E=d)]; omega⟩
  obtain ⟨ε,a,O,Φ,w₀,hPhase⟩ := exists_actual_affine_phase_witness (d-1) o L hs hUchart hGorig hpull hU hG hp hsy h0 hG0 hnz
  obtain ⟨δ₁,hδ₁,δ₂,hδ₂,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,hCommon⟩ :=
    exists_intrinsic_affine_common_positive_actual_relation z o L hs hU h0 hUchart hGorig hG hp hsy hpull distLaw hLaw hIntrinsic
  obtain ⟨r,hrpos,hlocal⟩ := hCommon ε a hPhase.a_pos hPhase.a_small O hPhase.open_angle hPhase.sphere_angle
    Φ hPhase.smooth_phase w₀ hPhase.measurable_angle hPhase.extrema hPhase.touch d hd coord
  let ρ := min r (min δ₁ (a/80))
  have hρ : 0<ρ := lt_min hrpos (lt_min hδ₁ (div_pos hPhase.a_pos (by norm_num)))
  refine ⟨ρ,hρ,(ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hCert.ball_U,?_⟩
  intro μ ν iμ iν s hsd hsUpper hμ hν R hRm hR hpos
  have hspos : 0<s := (by positivity : 0 ≤ (d:ℝ)/2).trans_lt hsd
  let s' : ℝ≥0 := ⟨s,hspos.le⟩
  let t := (s+(d:ℝ)/2)/2
  have ht : (d:ℝ)/2 ≤ t := by dsimp [t]; linarith
  have hts : t<s := by dsimp [t]; linarith
  have hsdim := FrostmanBound.le_finrank_of_probability μ hspos hμ
  have hsd' : s ≤ d := by simpa [Fact.out (p:=Module.finrank ℝ E=d)] using hsdim
  obtain ⟨hRenE,hRenO⟩ := hRen s t hsd hsUpper ht hts
  obtain ⟨σ,hσ,rectBudget,hrect,hShell,hOddMask⟩ :=
    hAnalytic δ₁ Exp Log ExpS ExpT Ray hCert hES hET hExp hLog hr hl hV ε a O Φ w₀ hPhase s hsd hsUpper
  let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
  have hShell' : IntrinsicChargedLocalShell distLaw w
      (max (min δ₁ (a/80)) (min δ₂ (a/80))) s ((d:ℝ)/2) σ ((d:ℝ)-1) :=
    intrinsicChargedLocalShell_mono _ _ (max_le (min_le_right _ _) (min_le_right _ _)) hShell
  have hRr : R⊆{p : E×E | p∈ball (0:E×E) r ∧ p.1≠p.2} := fun p hp=>⟨ball_subset_ball (min_le_left _ _) (hR hp).1,(hR hp).2⟩
  have hRδ : R⊆{p : E×E | p∈ball (0:E×E) (min δ₁ (a/80)) ∧ p.1≠p.2} := fun p hp=>⟨ball_subset_ball (min_le_right _ _) (hR hp).1,(hR hp).2⟩
  apply hlocal μ ν s' t hsd hsUpper ht hts hsd' hsdim hμ hν R hRm hRr hpos vol iso basis volE volP σ hσ rectBudget hrect hRenE hRenO hShell'
  intro he μ' ν' iμ' iν' hμ' hν' hdμ hdν hpos'
  exact hOddMask he μ' ν' hμ' hν' hdμ hdν R hRm hRδ hpos'
end
end Falconer
