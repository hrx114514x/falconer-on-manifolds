import Falconer.ActualLiteralOuterPacketEventualPhysical
import Falconer.ActualLiteralOuterFixedBudgets
import Falconer.ActualLiteralOuterVaryingBudget
import Falconer.ActualLiteralOuterOccupiedBall
import Falconer.ActualLiteralOuterPacketContext
import Falconer.ActualLiteralOuterClassGeometryPacketVarying
import Falconer.ActualLiteralOuterNumericGeometryPacket
import Falconer.ActualLiteralOuterNonunitNumeric
import Falconer.ActualLiteralOuterEndpointUniform
import Falconer.ActualLiteralOuterMixedAdmissUniform
import Falconer.ActualLiteralOuterRootMass
import Falconer.ActualLiteralOuterRawMaskJets
import Falconer.ActualLiteralOuterDistinctModel
import Falconer.ActualLiteralOuterGlobalStart
import Falconer.ActualLiteralOuterPaidGain
import Falconer.ActualLiteralOuterNonunitPaid
import Falconer.ActualLiteralOuterNormalizedBudgetTest
import Falconer.ActualLiteralOuterBChildEq
import Falconer.ActualLiteralOuterTargetTransport
import Falconer.ActualLiteralOuterNonunitScale
import Falconer.ActualHighACharge
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (FixedFrameMorseParameter E)] {N:ℕ}
/-- Genuine two-class outer A+B on the actual half-open original
depth-c children. The only named H input is the literal original
mixed lifted child energy, proved from duplicated admissible
starting states. Actual B symbols and tests are transported from
the exact outer lift carrier, not assumed independently. -/
theorem actualLiteralOuter_packet_eventual_physical_phase_eq (n j JB mOrder Ncap:ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume:Measure E).toSphere)]
    (ε d₀ Cinv Cgeom MB εB CB Ccap:ℝ) (hε:0<ε)
    (pole:Fin Ncap→E) (T:Fin Ncap→EuclideanSpace ℝ (Fin (n+1))→ₗᵢ[ℝ] E)
    (S:Fin Ncap→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin (n+1)))))
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×EuclideanSpace ℝ (Fin (n+1)))≃L[ℝ] E)
    (hη:∀ k,ContDiff ℝ ∞ (η k)) (hηc:∀ k,HasCompactSupport (η k))
    (hpole:∀ k,‖pole k‖=1) (ho:∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hL:∀ k t z,L k (t,z)=t • pole k+T k z)
    (hsupp:∀ k,tsupport (η k)⊆{q|0<((L k).symm q).1})
    (Md:ℝ) (w₀:FixedFrameMorseParameter E→E) (Φ:ℝ→E×E→ℝ) (Ψ:ℝ×(E×E)→ℝ)
    (D:FixedFrameMorseParameter E→ℝ) (Ptest:Set (ℝ×ℝ×E×E)) (K:Set (FixedFrameSegment E)) (Rloc:ℝ)
    (O:Set E) (hSphere:∀ w:E,‖w‖=1→w∈O)
    (hphys:∀ a∈Ioo 0 ε,Measurable (Φ a) ∧
      ∃ Φraw:E×E→ℝ,EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
        (∀ w x,w∈O→x∈ball (0:E) (9*(a/80))→Φraw (w,x)=a*Ψ (a,(w,a⁻¹ • x))))
    (HA:ActualNamedAHighRule (n+1) j ε d₀ Cinv Cgeom Ncap pole T S η L Md w₀ Φ D Ptest K Rloc)
    (HB:ActualBRuleOnACollar n JB Ψ ε MB εB CB Ccap)
    {U:Set (ℝ×(E×E))} (hU:IsOpen U) (hΨ:ContDiffOn ℝ ∞ Ψ U)
    (hd₀:0<d₀) (hMB:0≤MB) (hCB:0≤CB) (hCcap:0≤Ccap)
    (hWords:∀ tag:ShellWordTag S (j+1),
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].1.length ≤ mOrder ∧
      (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].2.length ≤ mOrder)
    (CM₀ CA₀ CW₀:ℝ)
    (b:OrthonormalBasis (Fin (n+2)) ℝ E) (o:E) (C:FrostmanCube (n+2))
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p:ℝ×ℝ×E×E) (hp:p∈Ptest) (hp₁:0<p.1) (hpε:p.1≤ε/2) (hpB:p.1<εB) (hp₂:0<p.2.1)
    (hgeom:∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,(shellCellFrame p (u,v)).2∈K)
    (e0:ℝ) (he0:p.1=e0) (Φorig:E×E→ℝ) (hΦorig:Φ e0=Φorig)
    (x₀ y₀:E) (r δ:ℝ) (hδ:0<δ)
    (hμ:∀ᵐ x ∂μ,x∈closedBall x₀ r) (hν:∀ᵐ x ∂ν,x∈closedBall y₀ r)
    (hWide₁:∀ x∈closedBall x₀ (r+δ), (actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne').symm x∈closedBall (0:E) Rloc ∧
      p.1⁻¹ • x∈closedBall (0:E) (1/10))
    (hWide₂:∀ x∈closedBall y₀ (r+δ), (actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne').symm x∈closedBall (0:E) Rloc ∧
      p.1⁻¹ • x∈closedBall (0:E) (1/10))
    (hdom:∀ w∈sphere (0:E) 1,∀ x∈closedBall (0:E) (1/10),(p.1,(w,x))∈U)
    (Dphys:E×E→ℝ) (wphys:E×E→DirectionSphere E) (hDM:Measurable D) (hwM:Measurable w₀)
    (hDpos:∀ᵐ z ∂μ.prod ν,0≤Dphys z)
    (hGeomAE:∀ᵐ z ∂μ.prod ν,
      let f:=shellCellFrame p ((actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne').symm z.1,
        (actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne').symm z.2)
      D f=Dphys z ∧ w₀ f=(wphys z:E))
    (pole0:DirectionSphere E) (cutoff frost err lam κ β ctest aperture Aw σ₀ target sep dmin dmax:ℝ)
    (hctest:0<ctest) (hctest₁:ctest≤1/2) (hap:0<aperture) (hap₁:aperture≤1)
    (hAw:1≤Aw) (hcapAw:Ccap≤Aw) (hdiamAw:3*(Real.sqrt ((n+2:ℕ):ℝ)*C.side)≤Aw)
    (herr:0≤err) (hβ:0<β) (hTarget:3*β/4≤target) (hσ₀:0<σ₀) (hσ₁:σ₀≤1)
    (hOrders:∀ σ err:ℝ,σ₀≤σ→σ≤1→0≤err→err≤σ→
      (target+2)+σ≤target+3 ∧ (target+2)+4*err+σ≤target+7 ∧
      target+2*σ≤target+2 ∧ target+2*σ≤target+2 ∧
      ((3*(n+2)+1:ℕ):ℝ)+(target+7)≤(26*σ)*(JB:ℝ) ∧
      2*(n+3:ℕ)+2+4*err+σ+(target+3)≤32*σ*(j+1:ℕ))
    (qDepth sDepth:ℕ→ℕ) (hq:∀ N,0<qDepth N)
    (Γ Gs:ℕ→Set (E×E))
    (Pkt:ActualLiteralOuterGeometryPacketVarying b o C μ ν Ψ e0 Φorig
      (Real.sqrt ((n+2:ℕ):ℝ)*C.side) frost err lam κ β ctest (fun N=>2*(N:ℝ)+4) hctest qDepth
      (fun N=>(sDepth N:ℝ)/N) Γ Gs wphys)
    (loss:ℕ→ℝ) (Nnumeric:ℕ)
    (hNumeric:∀ N≥Nnumeric,
      let R:ℝ:=(2:ℝ)^N
      let σ:ℝ:=(sDepth N:ℝ)/N
      0<N ∧ 0<sDepth N ∧ 20*sDepth N≤N ∧ σ₀≤σ ∧ σ≤1 ∧ err≤σ ∧
      ((n+2:ℕ):ℝ)/N≤σ ∧ err+lam+κ≤σ ∧
      3*σ+4*err+σ*((32*(n+2)+Pkt.loss+4:ℕ):ℝ)+loss N≤β/4 ∧ 2≤R^(β/4)) :
    ∃ CM≥max 1 CM₀,∃ CA≥max 1 CA₀,∃ CW≥max 0 CW₀,
    ∀ Nrec:ℕ,
    (∀ N≥Nrec,∀ i∈(Pkt.P N).ids,∀ j∈(Pkt.Q N).ids,
      let ctx₁:=actualLiteralOuterClassContext b o C μ (Pkt.P N) i (Pkt.F N i) (qDepth N) (sDepth N) pole0
        Dphys Φorig wphys cutoff
      let ctx₂:=actualLiteralOuterClassContext b o C ν (Pkt.Q N) j (Pkt.F' N j) (qDepth N) (sDepth N) pole0
        Dphys Φorig wphys cutoff
      let c:=Pkt.cut N i j
      let R:ℝ:=(2:ℝ)^N
      (∀ x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2)
        (ActualLiteralGlobalGood ctx₁ c sep dmin dmax CM CA ctest mOrder Ncap η L pole T),
        ctx₁.fullEnergy x.val≤R^(2*ctx₁.profile x.val.frame.start-
          actualFramePotential ctx₁.profile (((n+2:ℕ):ℝ)/N) ctx₁.q x.val.frame+loss N)) ∧
      (∀ x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2)
        (ActualLiteralGlobalGood ctx₂ c sep dmin dmax CM CA ctest mOrder Ncap η L pole T),
        ctx₂.fullEnergy x.val≤R^(2*ctx₂.profile x.val.frame.start-
          actualFramePotential ctx₂.profile (((n+2:ℕ):ℝ)/N) ctx₂.q x.val.frame+loss N))) →
    ∃ Nphysical:ℕ,∀ N≥Nphysical,∀ i∈(Pkt.P N).ids,∀ j∈(Pkt.Q N).ids,
      ∀ Srect Trect:Set E,MeasurableSet Srect→MeasurableSet Trect→
      let R:ℝ:=(2:ℝ)^N
      let A:=actualDyadicCenteredProfile N (n+2) ((Pkt.P N).m i)
      let A':=actualDyadicCenteredProfile N (n+2) ((Pkt.Q N).m j)
      let amp:=actualOuterRectangleAmplitude N b o C A A' (qDepth N) (Pkt.cut N i j)
        (Pkt.F N i) (Pkt.F' N j) pole0 wphys Srect Trect
      (∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate
        (chargedOriginalClassLaw μ ((Pkt.P N).X i))
        (chargedOriginalClassLaw ν ((Pkt.Q N).X j)) Dphys (fun p=>(amp p:ℂ)) (n+1) 1 r‖ₑ^2)≤
          ENNReal.ofReal (R^(-β/2)) := by
  subst e0
  subst Φorig
  exact actualLiteralOuter_packet_eventual_physical n j JB mOrder Ncap ε d₀ Cinv Cgeom MB εB CB Ccap hε
    pole T S η L hη hηc hpole ho hL hsupp Md w₀ Φ Ψ D Ptest K Rloc O hSphere hphys HA HB hU hΨ hd₀ hMB hCB hCcap hWords
    CM₀ CA₀ CW₀ b o C μ ν p hp hp₁ hpε hpB hp₂ hgeom x₀ y₀ r δ hδ hμ hν hWide₁ hWide₂ hdom
    Dphys wphys hDM hwM hDpos hGeomAE pole0 cutoff frost err lam κ β ctest aperture Aw σ₀ target sep dmin dmax
    hctest hctest₁ hap hap₁ hAw hcapAw hdiamAw herr hβ hTarget hσ₀ hσ₁ hOrders qDepth sDepth hq Γ Gs Pkt loss Nnumeric hNumeric
end
end Falconer
