import Falconer.ActualLiteralOuterUniformClassShell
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
theorem actualLiteralOuter_packet_eventual_physical (n j JB mOrder Ncap:ℕ)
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
    (Pkt:ActualLiteralOuterGeometryPacketVarying b o C μ ν Ψ p.1 (Φ p.1)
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
        Dphys (Φ p.1) wphys cutoff
      let ctx₂:=actualLiteralOuterClassContext b o C ν (Pkt.Q N) j (Pkt.F' N j) (qDepth N) (sDepth N) pole0
        Dphys (Φ p.1) wphys cutoff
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
  classical
  haveI : Fact (Module.finrank ℝ E=(n+1)+1) := ⟨by simpa [Nat.add_assoc] using (Fact.out : Module.finrank ℝ E=n+2)⟩
  obtain ⟨CM,hCM,CA,hCA,CW,hCW,Hshell⟩ := actualLiteralOuter_uniform_class_shell n j JB mOrder Ncap
    ε d₀ Cinv Cgeom MB εB CB Ccap hε pole T S η L hη hηc hpole ho hL hsupp Md w₀ Φ Ψ D Ptest K Rloc O
    hSphere hphys HA HB hU hΨ hd₀ hMB hCB hCcap hWords CM₀ CA₀ CW₀
  refine ⟨CM,hCM,CA,hCA,CW,hCW,?_⟩
  intro Nrec hRec
  let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*C.side
  let phys := p.1*p.2.1
  let lead := 2*(actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag S (j+1)))
        (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
        (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (CA*CA))).toReal
  have hBdiam : 0≤Bdiam := mul_nonneg (Real.sqrt_nonneg _) C.pos.le
  obtain ⟨Nfix,Hfix⟩ := actualLiteral_outer_fixed_budgets n j JB mOrder σ₀ C.side Bdiam MB ctest aperture Aw 1 CM CW
    phys d₀ CB Cinv lead hσ₀ hσ₁ C.pos hctest hap (zero_le_one.trans (le_max_left _ _ |>.trans hCM)) (mul_pos hp₁ hp₂) hd₀
  obtain ⟨Nvary,Hvary⟩ := actualLiteral_outer_varying_test_budget σ₀ MB Bdiam ctest hσ₀ hMB hBdiam hctest.le
  let lamDepth := min 1 (β/(2*((n+2:ℕ):ℝ)))
  have hLam:0<lamDepth := lt_min zero_lt_one (by positivity)
  obtain ⟨Ndiam,Hdiam⟩ := actualLiteral_occupied_diameter_eventual b C δ lamDepth hδ hLam
  refine ⟨max Nrec (max Nnumeric (max Pkt.N₀ (max Nfix (max Nvary Ndiam)))),?_⟩
  intro N hN i hi j' hj Srect Trect hSrect hTrect
  dsimp only
  let R:ℝ:=(2:ℝ)^N
  let σ:ℝ:=(sDepth N:ℝ)/N
  let c:=Pkt.cut N i j'
  let ctx₁:=actualLiteralOuterClassContext b o C μ (Pkt.P N) i (Pkt.F N i) (qDepth N) (sDepth N) pole0
    Dphys (Φ p.1) wphys cutoff
  let ctx₂:=actualLiteralOuterClassContext b o C ν (Pkt.Q N) j' (Pkt.F' N j') (qDepth N) (sDepth N) pole0
    Dphys (Φ p.1) wphys cutoff
  let m₁:=Srect.indicator (fun _=>(1:ℂ))
  let m₂:=Trect.indicator (fun _=>(1:ℂ))
  obtain ⟨hNp,hsp,h20,hσlo,hσhi,herrσ,hprof,hcostσ,hMargin,hPayβ⟩ := hNumeric N (by omega)
  obtain ⟨_,hP,hQ,hCut⟩ := Pkt.actual_class N (by omega)
  obtain ⟨hcpos,hc4,hc,_,_,hclo,hpost,hcost,_⟩ := hCut i hi j' hj
  obtain ⟨hProb₁,hZero₁,hAE₁,hRoot₁,hLower₁,hUpper₁⟩ :=
    actualLiteral_outer_class_context_data b o C μ (Pkt.P N) i (Pkt.F N i) (qDepth N) (sDepth N) pole0
      Dphys (Φ p.1) wphys cutoff frost err lam κ hP hi herr
  obtain ⟨hProb₂,hZero₂,hAE₂,hRoot₂,hLower₂,hUpper₂⟩ :=
    actualLiteral_outer_class_context_data b o C ν (Pkt.Q N) j' (Pkt.F' N j') (qDepth N) (sDepth N) pole0
      Dphys (Φ p.1) wphys cutoff frost err lam κ hQ hj herr
  haveI : IsProbabilityMeasure ctx₁.measure := hProb₁
  haveI : IsProbabilityMeasure ctx₂.measure := hProb₂
  have hLamN : lamDepth*(N:ℝ)≤N := by
    calc
      _ ≤ 1*(N:ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ = _ := one_mul _
  have hLamc : lamDepth*(N:ℝ)≤c := by
    calc
      _ ≤ (β/(2*((n+2:ℕ):ℝ)))*(N:ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ = β*(N:ℝ)/(2*((n+2:ℕ):ℝ)) := by ring
      _ ≤ _ := hclo
  obtain ⟨hBall₁,hCentre₁⟩ := actualLiteral_class_occupied_ball (Pkt.P N) b o x₀ C μ frost err lam κ hP i hi
    hμ c hc (Hdiam N (by omega) N hLamN) (Hdiam N (by omega) c hLamc)
  obtain ⟨hBall₂,hCentre₂⟩ := actualLiteral_class_occupied_ball (Pkt.Q N) b o y₀ C ν frost err lam κ hQ j' hj
    hν c hc (Hdiam N (by omega) N hLamN) (Hdiam N (by omega) c hLamc)
  let K₁ := literalCanonicalClassSupport b o C ((Pkt.P N).leaves i)
  let K₂ := literalCanonicalClassSupport b o C ((Pkt.Q N).leaves j')
  let Nrm : E≃ᵐ E := literalPhysicalNormalize p.1 hp₁.ne'
  have hNorm₁ : ∀ x∈K₁,Nrm x∈closedBall (0:E) (1/10) := by
    intro x hx
    change (0:E)+p.1⁻¹ • x∈_
    rw [zero_add]
    exact (hWide₁ x (hBall₁ hx)).2
  have hNorm₂ : ∀ x∈K₂,Nrm x∈closedBall (0:E) (1/10) := by
    intro x hx
    change (0:E)+p.1⁻¹ • x∈_
    rw [zero_add]
    exact (hWide₂ x (hBall₂ hx)).2
  have hPhase (w:DirectionSphere E) (x:E) (hx:p.1⁻¹ • x∈closedBall (0:E) (1/10)) :
      Φ p.1 (w,x)=p.1*Ψ (p.1,(w,Nrm x)) := by
    have hx' : x∈ball (0:E) (9*(p.1/80)) := by
      have hn : ‖p.1⁻¹ • x‖≤1/10 := by simpa [mem_closedBall,dist_zero_right] using hx
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp₁)] at hn
      have hn' : ‖x‖≤p.1/10 := by
        have H := (mul_le_mul_of_nonneg_left hn hp₁.le)
        rw [←mul_assoc,mul_inv_cancel₀ hp₁.ne',one_mul] at H
        linarith
      simpa [mem_ball,dist_zero_right] using (show ‖x‖<9*(p.1/80) by linarith)
    obtain ⟨_,Φraw,hEq,hraw⟩ := hphys p.1 ⟨hp₁,by linarith only [hpε,hε]⟩
    have hw : (w:E)∈O := hSphere w (by simpa only [mem_sphere,dist_zero_right] using w.property)
    rw [hEq ⟨hw,hx'⟩,hraw w x hw hx']
    change p.1*Ψ (p.1,(w,p.1⁻¹ • x))=p.1*Ψ (p.1,(w,(0:E)+p.1⁻¹ • x))
    rw [zero_add]
  obtain ⟨hm₁,hmB₁⟩ := actualLiteral_outer_rectangle_spatial Srect hSrect
  obtain ⟨hm₂,hmB₂⟩ := actualLiteral_outer_rectangle_spatial Trect hTrect
  have hPos₁ := (hP.2.2.2 i hi).2.2.1
  have hPos₂ := (hQ.2.2.2 j' hj).2.2.1
  have hDpos' := chargedOriginalClassLaw_prod_ae μ ν ((Pkt.P N).X i) ((Pkt.Q N).X j') hPos₁ hPos₂ hDpos
  have hGeom' := chargedOriginalClassLaw_prod_ae μ ν ((Pkt.P N).X i) ((Pkt.Q N).X j') hPos₁ hPos₂ hGeomAE
  obtain ⟨hpayCount,_,hpayGeom,hpayWidth,hpayTol,hpayCap,hpayWord,hBfixed,hAfixed,hPhysPay,hpayA,hdPay,hLead⟩ :=
    Hfix N (by omega) (sDepth N) hNp hσlo hσhi
  have hsmall := Hvary N (by omega) (sDepth N) hNp hσlo
  obtain ⟨hTA,hTB,hTAp,hTBp,hpayTB,hOrder⟩ := hOrders σ err hσlo hσhi herr herrσ
  have hTest₁ := Pkt.actual_tests_left N (by omega)
  have hTest₂ := Pkt.actual_tests_right N (by omega)
  have hGood₁ := actualLiteral_outer_class_full_test (Pkt.P N) μ b o C Ψ p.1 (Φ p.1) err σ (2*(N:ℝ)+4) ctest hctest Pkt.loss
    (Pkt.F N) hTest₁ i hi c hc
  have hGood₂ := actualLiteral_outer_class_full_test (Pkt.Q N) ν b o C Ψ p.1 (Φ p.1) err σ (2*(N:ℝ)+4) ctest hctest Pkt.loss
    (Pkt.F' N) hTest₂ j' hj c hc
  obtain ⟨hRec₁,hRec₂⟩ := hRec N (by omega) i hi j' hj
  have hpost' : ∀ a,c≤a→a≤N→β-σ≤ctx₁.profile a ∧ β-σ≤ctx₂.profile a := by
    intro a ha haN
    have H := hpost a ha haN
    exact ⟨(by linarith only [hprof] : β-σ≤β-((n+2:ℕ):ℝ)/N).trans H.1,
      (by linarith only [hprof] : β-σ≤β-((n+2:ℕ):ℝ)/N).trans H.2⟩
  have hcost' : min (profileIntervalCost ctx₁.profile c 0 c) (profileIntervalCost ctx₂.profile c 0 c)≤β+σ :=
    hcost.trans (by linarith only [hcostσ])
  have hMargin' : 3*σ+4*err+σ*((32*(n+2)+Pkt.loss+4:ℕ):ℝ)+(loss N+loss N)/2≤β/4 := by
    linarith only [hMargin]
  change (∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate ctx₁.measure ctx₂.measure Dphys
    (fun p=>(actualOuterRectangleAmplitude N b o C ctx₁.profile ctx₂.profile (qDepth N) c (Pkt.F N i) (Pkt.F' N j') pole0 wphys Srect Trect p:ℂ))
    (n+1) 1 r‖ₑ^2)≤_
  have Hsym : (fun z:E×E=>(actualOuterRectangleAmplitude N b o C ctx₁.profile ctx₂.profile (qDepth N) c
      (Pkt.F N i) (Pkt.F' N j') pole0 wphys Srect Trect z:ℂ)) =
      (fun z:E×E=>m₁ z.1*star (m₂ z.2)*
        ((actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube ctx₁.profile ctx₁.q c 0 ctx₁.tests ctx₁.pole (z.1,wphys z):ℂ)*
          (actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube ctx₂.profile ctx₂.q c 0 ctx₂.tests ctx₂.pole (z.2,wphys z):ℂ))) := by
    funext z
    exact (actualLiteral_outer_rectangle_symbol N b o C ctx₁.profile ctx₂.profile (qDepth N) c
      (Pkt.F N i) (Pkt.F' N j') pole0 wphys Srect Trect z).symm
  rw [Hsym]
  exact @Hshell N hNp ctx₁ ctx₂ (inferInstance) (inferInstance) rfl rfl rfl (hq N) (hq N) rfl hsp rfl
    ((Pkt.P N).m i) ((Pkt.Q N).m j') (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
    hZero₁ hZero₂ c hc4.le h20 ((Pkt.P N).leaves i) ((Pkt.Q N).leaves j') hAE₁ hAE₂
    p hp hp₁ hpε hpB hp₂ hgeom
    (fun x hx=>(hWide₁ x (hBall₁ hx)).1) (fun x hx=>(hWide₂ x (hBall₂ hx)).1)
    hNorm₁ hNorm₂ (fun l=>(hWide₁ _ (hCentre₁ l)).2) (fun l=>(hWide₂ _ (hCentre₂ l)).2) hdom
    (fun w x hx=>hPhase w x (hWide₁ x (hBall₁ hx)).2) (fun w x hx=>hPhase w x (hWide₂ x (hBall₂ hx)).2)
    rfl rfl m₁ m₂ hm₁ hm₂ hmB₁ hmB₂ Dphys wphys hDM hwM hDpos' hGeom'
    Pkt.loss err ctest aperture Aw (2*(N:ℝ)+4) (target+3) (target+7) (target+2) (target+2) target β σ
      (loss N) (loss N) sep dmin dmax
    herr hctest hctest₁ hap hap₁ hAw hcapAw hdiamAw (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
    hpayCount hsmall hpayGeom hpayWidth hpayTol hpayCap hpayWord hBfixed hAfixed
    hTA hTB hTAp hTBp hpayTB hPhysPay hpayA hdPay hOrder hLead
    (hTest₁.1 i hi) (hTest₂.1 j' hj) hGood₁ hGood₂ hRoot₁ hRoot₂ hLower₁ hLower₂ hUpper₁ hUpper₂
    hRec₁ hRec₂ hpost' hcost' hβ hMargin' hTarget hPayβ
end
end Falconer
