import Falconer.PlateGenuineCoordinateEndpoint
import Falconer.PlateGenuineAmbientStart
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  [MeasurableSpace (E→L[ℝ] E)] [BorelSpace (E→L[ℝ] E)]
/-- From the same genuine metric spray collar, one-sided prepared
radial data at the integer/plate-assisted exponent require only the
original Frostman upper law, explicit numerical loss choices, and
the actual Ren lower estimate. The entire coordinate geometry is
instantiated before selecting any finite scale or retained relation. -/
theorem plateGenuine_diffuse_radial_endpoint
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
      (hμZ : μ Zᶜ=0) (hνP : ν Pᶜ=0)
      (rel : Set (E×E)) (hrel : 0 < (μ.prod ν) rel) (m : ℕ) (hm : 1 ≤ m)
      (rectBudget : ℝ) (hrect : 0<rectBudget)
      (vol : Measure E) [vol.IsAddHaarMeasure]
      (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
      (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
      (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
      (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
      {Kμ Kν s t τ : ℝ}
      (hKμ : 0≤Kμ) (hKν : 0≤Kν)
      (hFμ : ∀ y r,0≤r → μ (closedBall y r)≤ENNReal.ofReal (Kμ*r^s))
      (hFν : ∀ y r,0≤r → ν (closedBall y r)≤ENNReal.ofReal (Kν*r^s))
      (hs : 1≤s) (hsdim : s≤(Module.finrank ℝ E:ℝ))
      (hgap : 0<s-(m:ℝ)+1)
      (hsτ : s-1≤τ) (hτt : τ≤t) (hts : t<s) (hsd : s≤d)
      (hdiff : ∀ x∈P, ∀ H : Submodule ℝ E, Module.finrank ℝ H=m →
         μ ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0)
      (hdiff' : ∀ x∈Z, ∀ H : Submodule ℝ E, Module.finrank ℝ H=m →
         ν ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0)
      (hdeep : ∀ omegaVal b : ℝ, 0<omegaVal → omegaVal≤1 → 0<b → ∀ q, s-1≤q → q<τ →
        ∃ t' εRen : ℝ, 0≤t' ∧ t'≤t ∧ 0<εRen ∧
        ((∃ κ : ℝ,0≤κ ∧ κ≤q ∧ κ≤omegaVal*b ∧
          ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n m q t' κ εRen 1 M) ∨
        (∃ ℓ : ℕ,(ℓ:ℝ)<q ∧ q<(ℓ+1:ℕ) ∧
          ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n (ℓ+1) q t' (q-(ℓ:ℝ)) εRen 1 M))),
      ∃ omegaVal b : ℝ, 0<omegaVal ∧ omegaVal≤1 ∧ 0<b ∧ (d:ℝ)*omegaVal<rectBudget ∧
      ∃ Fam : PlateAmbientFamily C D coord μ ν Log rel m omegaVal b,
      (∀ N, ∃ I : Finset (PlateAddr d), (I.card:ℝ)≤((2:ℝ)^N)^rectBudget ∧
        ∃ A B : PlateAddr d→Set E, (∀ j∈I,MeasurableSet (A j) ∧ MeasurableSet (B j)) ∧
          Fam.ΓN N=⋃ j∈I,A j×ˢB j) ∧
      radialAvailableFamily (μ.prod ν)
        (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) Fam.ΓN τ := by
  obtain ⟨δ₁,hδ₁,hstart⟩ := plateActualDiffuse_genuine_ambient_start (d:=d) hU hG hp x₀ S T hS hT hS0 hT0
      Exp Log Ray hExp hLog hRay hr hl hzero hscale hFlow
  obtain ⟨δ₂,hδ₂,hend⟩ := plateGenuine_coordinate_endpoint coord hd hU hG hp hsym x₀ hx₀ S T hS hT hS0 hT0
      Exp Log Ray hExp hLog hRay hr hl hzero hscale hFlow
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro C D P Z hP hZ hcP hcZ hsep hPs hZs hD hC μ ν iμ iν hroot hroot' hμZ hνP rel hrel m hm rectBudget hrect
    vol ivol iso basis volE ivolE volP ivolP Kμ Kν s t τ hKμ hKν hFμ hFν hs hsdim hgap hsτ hτt hts hsd hdiff hdiff' hdeep
  obtain ⟨omegaVal,b,homegaVal,homegaVal1,hb,homegaVald,Fam,hrects,Cinit,hCinit,hinit⟩ :=
    hstart C D coord Z P hZ hP hcZ hcP hsep.symm
      (hZs.trans (closedBall_subset_closedBall (min_le_left _ _)))
      (hPs.trans (closedBall_subset_closedBall (min_le_left _ _))) hC hD μ ν hroot hroot' hμZ hνP
      m hm s Kμ Kν hs hsdim hgap hKμ hKν hFμ hFν hdiff hdiff' rel hrel rectBudget hrect
  refine ⟨omegaVal,b,homegaVal,homegaVal1,hb,homegaVald,Fam,hrects,?_⟩
  exact hend C D P Z hP hZ hcP hcZ hsep
      (hPs.trans (closedBall_subset_closedBall (min_le_right _ _)))
      (hZs.trans (closedBall_subset_closedBall (min_le_right _ _))) hD hC
      μ ν hroot hroot' rel m omegaVal b Fam homegaVal.le homegaVal1 vol iso basis volE volP
      hKμ hKν (fun y r hr => hFμ y r hr.le) (fun y r hr => hFν y r hr.le)
      (by linarith : 0≤s-1) hsτ hτt hts hsd Cinit
      (fun N p r hr hr1 => hinit N p r ((radialDepthRadius_pos N).trans_le hr) hr1)
      (hdeep omegaVal b homegaVal homegaVal1 hb)
end
end FrostmanCube
end Falconer
