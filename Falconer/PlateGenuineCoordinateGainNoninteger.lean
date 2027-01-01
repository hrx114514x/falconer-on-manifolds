import Falconer.PlateGenuineCoordinatePreparedNoninteger
import Falconer.PlateAmbientCoordinateGain
import Falconer.RadialActualLossParameters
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
theorem plateGenuine_coordinate_gain_noninteger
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
      {Kμ Kν q s t t' c η η' uLoss εRen : ℝ}
      (hKμ : 0≤Kμ) (hKν : 0≤Kν)
      (hFμ : ∀ y r,0<r → μ (closedBall y r)≤ENNReal.ofReal (Kμ*r^s))
      (hFν : ∀ y r,0<r → ν (closedBall y r)≤ENNReal.ofReal (Kν*r^s))
      (hq : 0≤q) (hqt : q<t) (hts : t<s) (hsd : s≤d)
      (ht' : 0≤t') (htt' : t'≤t) (ℓ : ℕ) (hqlo : (ℓ:ℝ)<q) (hqhi : q<(ℓ+1:ℕ))
      (hc : 0<c) (hη : 0<η) (hηc : η≤c/1000)
      (hηgap : η<η') (hηu : η'≤uLoss) (hcu : c≤uLoss) (huLoss : 0<uLoss)
      (hεRen : 10*uLoss<εRen)
      (hdeep : ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n (ℓ+1) q t' (q-(ℓ:ℝ)) εRen 1 M),
      ∃ h ε : ℝ,0<h ∧ 0<ε ∧
      radialOneScaleFamilyGain (μ.prod ν)
        (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) Fam.ΓN q (2*c*h/5) ε := by
  obtain ⟨δ,hδ,O,hO,hLO,hn,hprep⟩ :=
    plateGenuine_coordinate_prepared_noninteger_dual coord hd hU hG hp hsym x₀ hx₀ S T hS hT hS0 hT0
      Exp Log Ray hExp hLog hRay hr hl hzero hscale hFlow
  refine ⟨δ,hδ,?_⟩
  intro C D P Z hP hZ hcP hcZ hsep hPs hZs hD hC μ ν iμ iν hroot hroot' rel m omegaVal bandExp Fam hω hω1
    vol ivol iso basis volE ivolE volP ivolP Kμ Kν q s t t' c η η' uLoss εRen hKμ hKν hFμ hFν
    hq hqt hts hsd ht' htt' ℓ hqlo hqhi hc hη hηc hηgap hηu hcu huLoss hεRen hdeep
  obtain ⟨h,lam,ε,β,err,hh,hhH,hA,hlam,hε,hβ,herr0,hβtrim,hloss1,hloss2,hβloss,hlamθ,hεθ,herr,herr'⟩ :=
    radialActual_common_loss_parameters hq hqt hts hsd hc hη hηc
  obtain ⟨hPZ,hZP,Ldir,hLdir,u,hu,H,hH,h₁⟩ :=
    hprep C D P Z hP hZ hcP hcZ hsep hPs hZs hD hC
  obtain ⟨_,_,Ldir',hLdir',u',hu',H',hH',h₂⟩ :=
    hprep D C Z P hZ hP hcZ hcP hsep.symm hZs hPs hC hD
  obtain ⟨ND,hdeep1⟩ := hdeep (2*(4*((2+Ldir*C.side+2*(H*(‖coord.symm.toContinuousLinearMap‖*C.side)^2))/u)+2)+5)
  obtain ⟨ND',hdeep2⟩ := hdeep (2*(4*((2+Ldir'*D.side+2*(H'*(‖coord.symm.toContinuousLinearMap‖*D.side)^2))/u')+2)+5)
  obtain ⟨N₁,hpre₁⟩ := h₁ μ ν hroot rel m omegaVal bandExp Fam hc hh hlam hlamθ herr hε.le hεθ hq
      vol iso basis volE volP hKμ hFμ hqt hts hsd herr0 herr' hhH ht' htt' ℓ hqlo hqhi hη hηgap hηu hcu huLoss hεRen hβ hβtrim hloss1 hloss2 ND hdeep1
  obtain ⟨N₂,hpre₂⟩ := h₂ ν μ hroot' (Prod.swap ⁻¹' rel) m omegaVal bandExp
      (Fam.swap C D coord μ ν Log rel m omegaVal bandExp hω hω1) hc hh hlam hlamθ herr hε.le hεθ hq
      vol iso basis volE volP hKν hFν hqt hts hsd herr0 herr' hhH ht' htt' ℓ hqlo hqhi hη hηgap hηu hcu huLoss hεRen hβ hβtrim hloss1 hloss2 ND' hdeep2
  exact ⟨h,ε,hh,hε,Fam.coordinate_gain_of_sided C D coord μ ν Log rel m omegaVal bandExp hω hω1
    O O P Z hO hO hLO hLO hn hn hP.measurableSet hZ.measurableSet hPZ hZP hC hD hc hh hβ N₁ N₂ hpre₁ hpre₂⟩
end
end FrostmanCube
end Falconer
