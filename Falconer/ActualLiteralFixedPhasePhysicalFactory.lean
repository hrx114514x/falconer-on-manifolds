import Falconer.ActualLiteralOuterPacketPhaseEq
import Falconer.ActualLiteralOuterNumericTail
import Falconer.ActualLiteralOuterFixedPhaseExtension
import Falconer.ActualLiteralFixedAffineInnerRecurrence
import Falconer.ActualLiteralFixedPhaseTinyOuterGeometry
import Falconer.ActualHighWordOrder
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [IsFiniteMeasure ((volume:Measure E).toSphere)]
  {n j JB Jstat Jrad:ℕ} [Fact (Module.finrank ℝ E=n+2)] {D:E×E→ℝ} {U:Set E}

/-- The exact factory of the genuine outer physical shell for every
actual tiny separated prepared original pair. The global recurrence
and outer A+B bound use one fixed phase and common enlarged
symbol envelope. All cut, class, and test data are the actual packet. -/
theorem ActualLiteralFixedAffineAnalytic.physical_factory
    (P:ActualLiteralFixedAffineAnalytic n j JB Jstat D U)
    (b:OrthonormalBasis (Fin (n+2)) ℝ E)
    (rShell:ℝ) (hrShell:0<rShell) (hr160:rShell≤P.e/160) (hrTiny:rShell≤P.e*P.sep/320)
    (hRoot:4*Real.sqrt ((n+2:ℕ):ℝ)*rShell≤P.e/160)
    (hRloc:4*Real.sqrt ((n+2:ℕ):ℝ)*rShell≤P.Rloc)
    (hThin:2*(4*Real.sqrt ((n+2:ℕ):ℝ)*rShell)≤P.sep)
    (hHalf:4*Real.sqrt ((n+2:ℕ):ℝ)*rShell≤1/2)
    (frost err lam κclass β κinner σ₀ ηloss common:ℝ)
    (hsd:((n+2:ℕ):ℝ)/2<frost) (herr:0<err) (hlam:0<lam) (hκclass:0<κclass)
    (hβ:0<β) (hκ:0<κinner) (hσ₀:0<σ₀) (hσ₀1:σ₀≤1) (hηloss:0<ηloss) (hcommon:0<common)
    (herrσ:err≤σ₀) (hclass:err+lam+κclass≤σ₀) (hlamBase:lam≤β/(2*((n+2:ℕ):ℝ)))
    (hσκ:σ₀≤κinner/10) (hκmax:κinner≤1/1000)
    (Nbase:ℕ)
    (Hround:∀ N≥ Nbase,
      let R := (2:ℝ)^N
      let q := ⌈κinner*(N:ℝ)⌉₊
      let s := ⌈σ₀*(N:ℝ)⌉₊
      let σ := (s:ℝ)/N
      let M := 4*(N/q)+5
      let K := M+N/s
      let B : ℝ := 32*((n+2:ℕ):ℝ)+(250*(n+2)+6:ℕ)+520
      let expensive := B*σ
      let T := β+ηloss+1
      let target := T+1
      let termLoss := ηloss+((n+2:ℕ):ℝ)*(100*q)/N+4*σ
      let loss := (K:ℝ)*common+(M:ℝ)*expensive+(((n+2:ℕ):ℝ)/N)*(10*q)+termLoss+ηloss
      0< N ∧ 0< q ∧ 0< s ∧ s≤ q ∧ κinner*(N:ℝ)≤ q ∧ (q:ℝ)≤κinner*N+1 ∧
      σ₀≤σ ∧ σ≤2*σ₀ ∧ σ≤1 ∧
      (K:ℝ)≤ R^ηloss ∧ 2≤ R^ηloss ∧ 2≤ R^(common/2) ∧ 2≤ R^σ ∧
      2≤ R^(β/4) ∧ ηloss≤ T ∧ 3*β/4≤ target ∧
      0≤ expensive ∧ 0≤ termLoss ∧ 0≤ loss ∧ loss≤β/8 ∧
      ∀ err e:ℝ, 0≤ err→err≤σ→0≤ e→e≤σ →
        let lossH := 4*err+σ*((32*(n+2)+(250*(n+2)+6:ℕ)+5:ℕ):ℝ)
        let lossD := 4*err+σ*((32*(n+2)+(250*(n+2)+6:ℕ)+3:ℕ):ℝ)
        let lossF := 4*err+2*σ
        let lossSuffix := 507*σ
        (common/2)+(common/2)≤ common ∧
        0≤ lossH ∧ lossH+common/2≤ common+expensive ∧
        0≤ lossD ∧ lossD≤ common+expensive ∧
        4*err+σ+common/2≤ common+expensive ∧
        0≤ lossF ∧ lossF+common/2≤ common+expensive ∧
        0≤ lossSuffix ∧ lossSuffix≤ common+expensive ∧
        2*err+504*σ≤506*σ ∧
        3*e+4*err+σ*((32*(n+2)+(250*(n+2)+6:ℕ)+4:ℕ):ℝ)+loss≤β/4 ∧
        σ≤ target-T)
    (HinnerOrders:∀ σ err:ℝ,σ₀≤σ→σ≤2*σ₀→σ≤1→0≤ err→err≤σ→
      let target:=β+ηloss+2
      let TA:=target+4*σ₀
      let TB:=target+4*σ₀
      let TlossB:=target+14*σ₀
      ((3*(n+2)+1:ℕ):ℝ)+TlossB≤(26*σ)*(JB:ℝ) ∧
      TB+4*err+σ≤ TlossB ∧ target+2*σ≤ TA ∧ target+2*σ≤ TB ∧
      2*(n+3:ℕ)+2+4*err+TA≤32*σ*(j+1:ℕ))
    (HouterOrders:∀ σ err:ℝ,σ₀≤σ→σ≤1→0≤err→err≤σ→
      let target:=β+ηloss+2
      (target+2)+σ≤target+3 ∧ (target+2)+4*err+σ≤target+7 ∧
      target+2*σ≤target+2 ∧ target+2*σ≤target+2 ∧
      ((3*(n+2)+1:ℕ):ℝ)+(target+7)≤(26*σ)*(JB:ℝ) ∧
      2*(n+3:ℕ)+2+4*err+σ+(target+3)≤32*σ*(j+1:ℕ))
    (HfarNumeric:      ∀ (K C Bc T α Ustat c : ℝ) (hK : 0≤ K) (hC : 0≤ C) (hBc : 0≤ Bc) (hT : 0≤ T) (hα : 0≤α) (hc : 0< c)
        (Kdeg : ℕ),
      ∃ N₀ : ℕ,∀ N≥ N₀,∀ s : ℕ,σ₀*(N:ℝ)≤ s→∀ S:ℝ,0≤ S→S≤(2:ℝ)^N→
        let R := (2:ℝ)^N
        let E := T*S^((n+1)+3)*((2:ℝ)^(-(s:ℝ)))^(Jstat+1)
        let Ebad := C*Bc*(2:ℝ)^(-((s:ℝ)*Jrad))*α+(15/4)*E*α
        let Cerr := (15/4)*(E*α+(α+E)*E)+Ebad
        (2:ℝ)^(-(s:ℝ))≤ c ∧ 4*max 1 Ustat≤(2:ℝ)^(19*s) ∧
        K*(Bc*Bc)*c^(-((n+1:ℕ):ℝ))*(((2*Kdeg+1)^(2*(n+2)):ℕ):ℝ)≤ R^σ₀ ∧
        (N:ℝ)+1≤ R^σ₀ ∧ 2≤ R^σ₀ ∧ Cerr*R^(((n+2:ℕ):ℝ)+4*err)≤ R^(-(β+ηloss+1))) :
    let q:ℕ→ℕ:=fun N=>max 1 ⌈κinner*(N:ℝ)⌉₊
    let σ:ℕ→ℝ:=fun N=>(⌈σ₀*(N:ℝ)⌉₊:ℝ)/N
      ∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (A B:Set E) (x y:E) (R:ℝ),0<R→ x∈A→ y∈B→
      A⊆closedBall x R→B⊆closedBall y R→16*R≤dist x y→
      IsCompact A→IsCompact B→Disjoint A B→
      A⊆ball (0:E) rShell→B⊆ball (0:E) rShell→
      ContinuousOn D (A×ˢB)→(∀ p∈A×ˢB,0<D p)→
      μ Aᶜ=0→ν Bᶜ=0→ FrostmanBound μ frost→ FrostmanBound ν frost→
      ∀ (ΓN Gs:ℕ→Set (E×E)),
      ∀ C:FrostmanCube (n+2),C.side=4*rShell→suffixPhysicalCentre b 0 C=0→
      suffixPhysicalCube b 0 C⊆closedBall (0:E) (P.e/160)→
      μ (suffixPhysicalCube b 0 C)=1→ν (suffixPhysicalCube b 0 C)=1→
      ∀ Pkt:ActualLiteralOuterGeometryPacketVarying b 0 C μ ν P.Ψ P.e (P.Φ P.e)
        (Real.sqrt (n+2:ℕ)*C.side) frost err lam κclass β P.c (fun N=>2*(N:ℝ)+4) P.c_pos q σ
        ΓN Gs (actualLiteralBorelRoot P.e P.w₀ P.pole),
      Pkt.loss=(250*(n+2)+6:ℕ)→ Nbase≤Pkt.N₀→
      ∃ Nphysical:ℕ,∀ N≥Nphysical,∀ i∈(Pkt.P N).ids,∀ j∈(Pkt.Q N).ids,
        ∀ X Y:Set E,MeasurableSet X→MeasurableSet Y→
        let R:ℝ:=(2:ℝ)^N
        let A':=actualDyadicCenteredProfile N (n+2) ((Pkt.P N).m i)
        let B':=actualDyadicCenteredProfile N (n+2) ((Pkt.Q N).m j)
        let amp:=actualOuterRectangleAmplitude N b 0 C A' B' (q N) (Pkt.cut N i j)
          (Pkt.F N i) (Pkt.F' N j) P.pole (actualLiteralBorelRoot P.e P.w₀ P.pole) X Y
        (∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate
          (chargedOriginalClassLaw μ ((Pkt.P N).X i))
          (chargedOriginalClassLaw ν ((Pkt.Q N).X j)) D (fun p=>(amp p:ℂ)) (n+1) 1 r‖ₑ^2)≤
            ENNReal.ofReal (R^(-β/2)) := by
  classical
  dsimp only
  intro μ ν iμ iν A B x y Rpair hRpair hx hy hAx hBy hsep hA hB hdis hAr hBr hDc hDp hμA hνB hμ hν ΓN Gs C hside hcentre hroot hμroot hνroot Pkt hPktLoss hPktN
  let lossThreshold:ℕ:=250*(n+2)+6
  let qDepth:ℕ→ℕ:=fun N=>max 1 ⌈κinner*(N:ℝ)⌉₊
  let sDepth:ℕ→ℕ:=fun N=>⌈σ₀*(N:ℝ)⌉₊
  let lossFun:ℕ→ℝ:=fun N=>
    let q:=⌈κinner*(N:ℝ)⌉₊
    let s:=sDepth N
    let σ:ℝ:=(s:ℝ)/N
    let M:=4*(N/q)+5
    let K:=M+N/s
    let expensive:ℝ:=(32*((n+2:ℕ):ℝ)+lossThreshold+520)*σ
    (K:ℝ)*common+(M:ℝ)*expensive+(((n+2:ℕ):ℝ)/N)*(10*q)+
      (ηloss+((n+2:ℕ):ℝ)*(100*q)/N+4*σ)+ηloss
  have hq:∀ N,0<qDepth N:=fun N=>lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hqeq (N:ℕ) (hN:0<N):qDepth N=⌈κinner*(N:ℝ)⌉₊:=actualLiteral_total_rounded_q_eq κinner hκ N hN
  have hBase : ∀ N≥Nbase, let R:ℝ:=(2:ℝ)^N; let σ:ℝ:=(sDepth N:ℝ)/N
      0<N ∧ 0<sDepth N ∧ σ₀≤σ ∧ σ≤2*σ₀ ∧
      3*σ+4*err+σ*((32*(n+2)+lossThreshold+4:ℕ):ℝ)+lossFun N≤β/4 ∧ 2≤R^(β/4) := by
    intro N hN
    dsimp only
    obtain ⟨hNp,hqp,hsp,hsq,hqlo,hqhi,hσlo,hσhi,hσone,hK,htwo,hcommon2,hσ2,hβ2,hηT,hTarget,hexp,hterm,hloss,hLoss8,Hloss⟩ :=
      Hround N hN
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hMargin,_⟩ :=
      Hloss err ((sDepth N:ℝ)/N) herr.le (herrσ.trans hσlo) ((hσ₀.le).trans hσlo) le_rfl
    exact ⟨hNp,hsp,hσlo,hσhi,hMargin,hβ2⟩
  obtain ⟨Nnum,hNnum,Hnum⟩ := actualLiteral_outer_numeric_tail (n+2) lossThreshold σ₀ κinner err lam κclass β
    sDepth lossFun hσ₀ hσκ hκmax herrσ hclass Nbase hBase
  have hNumeric : ∀ N≥Nnum,let R:ℝ:=(2:ℝ)^N;let σ:ℝ:=(sDepth N:ℝ)/N
      0<N ∧ 0<sDepth N ∧ 20*sDepth N≤N ∧ σ₀≤σ ∧ σ≤1 ∧ err≤σ ∧
      ((n+2:ℕ):ℝ)/N≤σ ∧ err+lam+κclass≤σ ∧
      3*σ+4*err+σ*((32*(n+2)+Pkt.loss+4:ℕ):ℝ)+lossFun N≤β/4 ∧ 2≤R^(β/4) := by
    simpa only [hPktLoss] using Hnum
  let target:=β+ηloss+2
  obtain ⟨mOrder,hWords⟩ := actualHighWordOrder_exists (J:=j+1) P.words
  have hBdiam : Real.sqrt ((n+2:ℕ):ℝ)*C.side=4*Real.sqrt ((n+2:ℕ):ℝ)*rShell := by rw [hside];ring
  obtain ⟨Ctest,hCt,hCt1,hCtStop,CM₀,hCM₀,CA₀,hCA₀,CW₀,hCW₀,Hrec⟩ :=
    P.inner_recurrence mOrder hWords b 0 C hroot ((by rw [hBdiam]; exact hRloc))
      (by rwa [hBdiam]) ((by rw [hBdiam]; exact hHalf))
      β κinner σ₀ ηloss common err lam κclass hβ hκ hσ₀ hσ₀1 hηloss hcommon herr.le herrσ hlam
      lossThreshold Nbase Hround HinnerOrders HfarNumeric 1 (by norm_num) le_rfl
  obtain ⟨p,hp₁,hp₂,hpe,hpε,hpB,hPhysTest,hphys,hGeo,hμball,hνball,hWide₁,hWide₂,hdom,hDpos,hGeomAE⟩ :=
    actualLiteral_fixed_phase_tiny_outer_geometry n j JB Jstat P rShell hrShell hrTiny hr160 μ ν A B x y Rpair
      hRpair hx hy hAx hBy hsep hdis hAr hBr hμA hνB hDp
  let Φext := actualLiteralOuterFixedPhaseExtension P.e (P.Φ P.e) P.Ψ P.O
  have hΦext : Φext P.e=P.Φ P.e := actualLiteralOuterFixedPhaseExtension_at _ _ _ _
  let Ptest := actualLiteralPhysicalPtest (actualLiteralHighPtest (E:=E) P.Rloc P.γ P.Bmax) P.e P.Rloc (closedBall (0:E) (P.e/80))
  let Kgeom := retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  let UΨ := Ioo (-P.ε) P.ε×ˢ(P.O×ˢball (0:E) (1/4))
  let Aw := max 1 (max P.Ccap (3*(Real.sqrt ((n+2:ℕ):ℝ)*C.side)))
  have hAext := ActualNamedAHighRule.congr_phase (n+1) j P.ε P.d₀ P.Cinv P.Cgeom P.Ncap
    P.capPole P.tangent P.words P.cap P.Lchart P.Md P.w₀ P.Φ Φext (actualLiteralBorelFrameDistance D) Ptest Kgeom P.Rloc
    (fun z hz=>by rw [show z.1=P.e from hz.2.1,hΦext]) P.A
  have hΦfamily := actualLiteralOuterFixedPhaseExtension_family P.e P.ε (P.Φ P.e) P.Ψ P.O P.O_open P.Ψ_smooth P.phase_meas P.phase_norm
  have HF := actualLiteralOuter_packet_eventual_physical_phase_eq n j JB mOrder P.Ncap P.ε P.d₀ P.Cinv P.Cgeom P.MB P.εB P.CB P.Ccap
    P.ε_pos P.capPole P.tangent P.words P.cap P.Lchart (fun i=>(P.cap_smooth i).1) (fun i=>(P.cap_smooth i).2)
    (fun i=>(P.cap_unit i).1) (fun i=>(P.cap_unit i).2) P.Lchart_eq P.cap_support P.Md P.w₀ Φext P.Ψ
    (actualLiteralBorelFrameDistance D) Ptest Kgeom P.Rloc P.O P.sphere_O hΦfamily hAext P.B
    (isOpen_Ioo.prod (P.O_open.prod isOpen_ball)) P.Ψ_smooth P.d₀_pos P.MB_nonneg P.CB_nonneg
    (zero_le_one.trans P.Ccap_one) hWords CM₀ CA₀ CW₀ b 0 C μ ν p hPhysTest hp₁ hpε hpB hp₂ hGeo P.e hpe (P.Φ P.e) hΦext
    x y Rpair Rpair hRpair hμball hνball hWide₁ hWide₂ hdom D (actualLiteralBorelRoot P.e P.w₀ P.pole)
    P.frame_meas P.w₀_meas hDpos hGeomAE P.pole Ctest frost err lam κclass β P.c 1 Aw σ₀ target P.sep P.dmin P.dmax
    P.c_pos P.c_half (by norm_num) le_rfl (le_max_left _ _) (le_max_left _ _ |>.trans (le_max_right _ _))
    (le_max_right _ _ |>.trans (le_max_right _ _)) herr.le hβ (by dsimp [target];linarith) hσ₀ hσ₀1 HouterOrders
    qDepth sDepth hq ΓN Gs Pkt lossFun Nnum hNumeric
  obtain ⟨CM,hCM,CA,hCA,CW,hCW,HH⟩ := HF
  obtain ⟨Ninner,HI⟩ := Hrec CM CA CW ((le_max_right _ _).trans hCM) ((le_max_right _ _).trans hCA) ((le_max_right _ _).trans hCW)
  refine HH (max Ninner (max Pkt.N₀ Nbase)) ?_
  intro N hN i hi j' hj
  dsimp only
  obtain ⟨hNp,hP,hQ,hCut⟩ := Pkt.actual_class N (by omega)
  obtain ⟨_,_,_,_,_,hclo,_,_,_⟩ := hCut i hi j' hj
  have hbase : lam*(N:ℝ)≤Pkt.cut N i j' := by
    calc
      _ ≤ (β/(2*((n+2:ℕ):ℝ)))*(N:ℝ) := mul_le_mul_of_nonneg_right hlamBase (Nat.cast_nonneg _)
      _ = β*(N:ℝ)/(2*((n+2:ℕ):ℝ)) := by ring
      _ ≤ _ := hclo
  have hTL := Pkt.actual_tests_left N (by omega)
  have hTR := Pkt.actual_tests_right N (by omega)
  rw [hPktLoss] at hTL hTR
  have H₁ := HI N (by omega) μ (Pkt.P N) i frost hP hi (Pkt.F N) hTL (Pkt.cut N i j') hbase
  have H₂ := HI N (by omega) ν (Pkt.Q N) j' frost hQ hj (Pkt.F' N) hTR (Pkt.cut N i j') hbase
  rw [hqeq N hNp]
  exact ⟨H₁,H₂⟩
end
end Falconer
