import Falconer.PlateGenuineCoordinateGainDual
import Falconer.PlateGenuineCoordinateGainNoninteger
import Falconer.RadialActualIndependentEndpoint
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
/-- From the same genuine metric spray collar, one-sided prepared
radial data at the integer/plate-assisted exponent require only the
original Frostman upper law, explicit numerical loss choices, and
the actual Ren lower estimate. The entire coordinate geometry is
instantiated before selecting any finite scale or retained relation. -/
theorem plateGenuine_coordinate_endpoint
    (coord : E≃L[ℝ] (Fin d→ℝ)) (hd : 0<d)
    {G : E→E→L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪G x v,v⟫_ℝ)
    (hsym : ∀ x∈U, ∀ v w, ⟪G x v,w⟫_ℝ=⟪G x w,v⟫_ℝ)
    (x₀ : E) (hx₀ : x₀∈U) (S T : Set (E×E)) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0)∈S) (hT0 : (x₀,x₀)∈T)
    (Exp Log : E×E→E) (Ray : ℝ×(E×E)→E×E)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hr : ∀ p∈T, (p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)
    (hl : ∀ z∈S, (z.1,Exp z)∈T ∧ Log (z.1,Exp z)=z.2)
    (hzero : ∀ x, (x,0)∈S → Exp (x,0)=x)
    (hscale : ∀ z∈S, ∀ t, |t|≤1 → (Ray (t,z)).1=Exp (scaleSprayVelocity t z))
    (hFlow : ∀ z∈S, Ray (0,z)=z ∧
      ∀ t∈Ioo (-2:ℝ) 2, (Ray (t,z)).1∈U ∧
        HasDerivAt (fun s=>(Ray (s,z)).1) (Ray (t,z)).2 t ∧
        HasDerivAt (fun s=>(Ray (s,z)).2)
          (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ>0, ∀ (C D : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z →
      Disjoint P Z → P⊆closedBall x₀ δ → Z⊆closedBall x₀ δ →
      (∀ y∈D.carrier,coord.symm y∈P) → (∀ x∈C.carrier,coord.symm x∈Z) →
      ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hroot : (μ.map coord) C.carrier=1) (hroot' : (ν.map coord) D.carrier=1)
      (rel : Set (E×E)) (m : ℕ) (omegaVal bandExp : ℝ)
      (Fam : PlateAmbientFamily C D coord μ ν Log rel m omegaVal bandExp)
      (hω : 0≤omegaVal) (hω1 : omegaVal≤1)
      (vol : Measure E) [vol.IsAddHaarMeasure]
      (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
      (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
      (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
      (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
      {Kμ Kν s t s₀ τ : ℝ}
      (hKμ : 0≤Kμ) (hKν : 0≤Kν)
      (hFμ : ∀ y r,0<r → μ (closedBall y r)≤ENNReal.ofReal (Kμ*r^s))
      (hFν : ∀ y r,0<r → ν (closedBall y r)≤ENNReal.ofReal (Kν*r^s))
      (hs₀ : 0≤s₀) (hsτ : s₀≤τ) (hτt : τ≤t) (hts : t<s) (hsd : s≤d)
      (C₀ : ℝ)
      (hinit : ∀ N : ℕ,∀ p r, radialDepthRadius N≤r → r≤1 →
        radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)
          (Fam.ΓN N) p r≤ENNReal.ofReal (C₀*r^s₀))
      (hdeep : ∀ q, s₀≤q → q<τ →
        ∃ t' εRen : ℝ, 0≤t' ∧ t'≤t ∧ 0<εRen ∧
        ((∃ κ : ℝ,0≤κ ∧ κ≤q ∧ κ≤omegaVal*bandExp ∧
          ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n m q t' κ εRen 1 M) ∨
        (∃ ℓ : ℕ,(ℓ:ℝ)<q ∧ q<(ℓ+1:ℕ) ∧
          ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n (ℓ+1) q t' (q-(ℓ:ℝ)) εRen 1 M))),
      radialAvailableFamily (μ.prod ν)
        (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) Fam.ΓN τ := by
  obtain ⟨δ₁,hδ₁,hgain₁⟩ := plateGenuine_coordinate_gain_dual coord hd hU hG hp hsym x₀ hx₀ S T hS hT hS0 hT0
      Exp Log Ray hExp hLog hRay hr hl hzero hscale hFlow
  obtain ⟨δ₂,hδ₂,hgain₂⟩ := plateGenuine_coordinate_gain_noninteger coord hd hU hG hp hsym x₀ hx₀ S T hS hT hS0 hT0
      Exp Log Ray hExp hLog hRay hr hl hzero hscale hFlow
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro C D P Z hP hZ hcP hcZ hsep hPs hZs hD hC μ ν iμ iν hroot hroot' rel m omegaVal bandExp Fam hω hω1
    vol ivol iso basis volE ivolE volP ivolP Kμ Kν s t s₀ τ hKμ hKν hFμ hFν hs₀ hsτ hτt hts hsd C₀ hinit hdeep
  let π := radialLogDirection Log
  apply radialAvailableFamily_endpoint (μ.prod ν) (radialOriginalPinTest μ ν π π) Fam.ΓN Fam.antitone_N
    (radialOriginalPinTest_relation_mono μ ν π π)
    (radialOriginalPinTest_mass_le_one μ ν π π)
    (radialOriginalPinTest_radius_mono μ ν π π) hs₀ hsτ
    (radialPreparedFamily_start μ ν π π Fam.ΓN Fam.measurable_N hinit)
  intro q hq hqτ
  have hq0 := hs₀.trans hq
  have hqt := hqτ.trans_le hτt
  obtain ⟨t',εRen,ht',htt',hεRen,hcase⟩ := hdeep q hq hqτ
  let uLoss := εRen/20
  let c := uLoss/2
  let η := c/2000
  let η' := η*2
  have huLoss : 0<uLoss := by dsimp [uLoss]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  have hηc : η≤c/1000 := by dsimp [η]; linarith
  have hηu : η≤uLoss := by dsimp [η,c]; linarith
  have hηgap : η<η' := by dsimp [η']; linarith
  have hηu' : η'≤uLoss := by dsimp [η',η,c]; linarith
  have hcu : c≤uLoss := by dsimp [c]; linarith
  have hε : 10*uLoss<εRen := by dsimp [uLoss]; linarith
  rcases hcase with ⟨κ,hκ,hκq,hκband,hdeep1⟩ | ⟨ℓ,hqlo,hqhi,hdeep2⟩
  · obtain ⟨h,ε,hh,hε',hg⟩ := hgain₁ C D P Z hP hZ hcP hcZ hsep
      (hPs.trans (closedBall_subset_closedBall (min_le_left _ _)))
      (hZs.trans (closedBall_subset_closedBall (min_le_left _ _))) hD hC
      μ ν hroot hroot' rel m omegaVal bandExp Fam hω hω1 vol iso basis volE volP
      hKμ hKν hFμ hFν hq0 hqt hts hsd ht' htt' hκ hκq hκband hc hη hηc hηu hcu huLoss hε hdeep1
    exact ⟨_,by positivity,ε,hε',hg⟩
  · obtain ⟨h,ε,hh,hε',hg⟩ := hgain₂ C D P Z hP hZ hcP hcZ hsep
      (hPs.trans (closedBall_subset_closedBall (min_le_right _ _)))
      (hZs.trans (closedBall_subset_closedBall (min_le_right _ _))) hD hC
      μ ν hroot hroot' rel m omegaVal bandExp Fam hω hω1 vol iso basis volE volP
      hKμ hKν hFμ hFν hq0 hqt hts hsd ht' htt' ℓ hqlo hqhi hc hη hηc hηgap hηu' hcu huLoss hε hdeep2
    exact ⟨_,by positivity,ε,hε',hg⟩
end
end FrostmanCube
end Falconer
