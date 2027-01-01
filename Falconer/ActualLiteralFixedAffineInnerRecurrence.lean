import Falconer.ActualLiteralActualInnerRecurrence
import Falconer.ActualLiteralParallelRadiusExact
import Falconer.ActualLiteralFixedAffineGeometry
import Falconer.ActualLiteralOuterPacketContext
import Falconer.ActualLiteralGlobalPaymentNumeric
import Falconer.ActualLiteralJointOrders
import Falconer.ActualLiteralFarAllNumeric
import Falconer.ActualLiteralHighDepthBudget
import Falconer.ActualLiteralLocalPaymentCoefficients
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (FixedFrameMorseParameter E)] [IsFiniteMeasure ((volume:Measure E).toSphere)]
  {n j JB Jstat Jrad:ℕ} [Fact (Module.finrank ℝ E=n+2)] {D:E×E→ℝ} {U:Set E}

/-- The actual affine analytic packet and chosen rounded global
orders determine one genuine uniform inner recurrence for every
later original class. All geometric and analytic premises are
from the same fixed packet, and every cost is absorbed before N. -/
theorem ActualLiteralFixedAffineAnalytic.inner_recurrence
    (P:ActualLiteralFixedAffineAnalytic n j JB Jstat D U)
    (mOrder:ℕ)
    (hWords:∀ tag:ShellWordTag P.words (j+1),
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).1.length≤ mOrder∧
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).2.length≤ mOrder)
    (b:OrthonormalBasis (Fin (n+2)) ℝ E) (o:E) (cube:FrostmanCube (n+2))
    (hroot:suffixPhysicalCube b o cube⊆closedBall (0:E) (P.e/160))
    (hRloc:Real.sqrt ((n+2:ℕ):ℝ)*cube.side≤ P.Rloc)
    (hThin:2*(Real.sqrt ((n+2:ℕ):ℝ)*cube.side)≤ P.sep)
    (hDiamHalf:Real.sqrt ((n+2:ℕ):ℝ)*cube.side≤1/2)
    (β κ σ₀ ηloss common err lam κclass:ℝ) (hβ:0<β) (hκ:0<κ) (hσ₀:0<σ₀) (hσ₀1:σ₀≤1)
    (hηloss:0<ηloss) (hcommon:0< common) (herr:0≤ err) (herrσ₀:err≤σ₀) (hlam:0< lam)
    (lossThreshold Nparam:ℕ)
    (Hround:∀ N≥ Nparam,
      let R := (2:ℝ)^N
      let q := ⌈κ*(N:ℝ)⌉₊
      let s := ⌈σ₀*(N:ℝ)⌉₊
      let σ := (s:ℝ)/N
      let M := 4*(N/q)+5
      let K := M+N/s
      let B : ℝ := 32*((n+2:ℕ):ℝ)+lossThreshold+520
      let expensive := B*σ
      let T := β+ηloss+1
      let target := T+1
      let termLoss := ηloss+((n+2:ℕ):ℝ)*(100*q)/N+4*σ
      let loss := (K:ℝ)*common+(M:ℝ)*expensive+(((n+2:ℕ):ℝ)/N)*(10*q)+termLoss+ηloss
      0< N ∧ 0< q ∧ 0< s ∧ s≤ q ∧ κ*(N:ℝ)≤ q ∧ (q:ℝ)≤κ*N+1 ∧
      σ₀≤σ ∧ σ≤2*σ₀ ∧ σ≤1 ∧
      (K:ℝ)≤ R^ηloss ∧ 2≤ R^ηloss ∧ 2≤ R^(common/2) ∧ 2≤ R^σ ∧
      2≤ R^(β/4) ∧ ηloss≤ T ∧ 3*β/4≤ target ∧
      0≤ expensive ∧ 0≤ termLoss ∧ 0≤ loss ∧ loss≤β/8 ∧
      ∀ err e:ℝ, 0≤ err→err≤σ→0≤ e→e≤σ →
        let lossH := 4*err+σ*((32*(n+2)+lossThreshold+5:ℕ):ℝ)
        let lossD := 4*err+σ*((32*(n+2)+lossThreshold+3:ℕ):ℝ)
        let lossF := 4*err+2*σ
        let lossSuffix := 507*σ
        (common/2)+(common/2)≤ common ∧
        0≤ lossH ∧ lossH+common/2≤ common+expensive ∧
        0≤ lossD ∧ lossD≤ common+expensive ∧
        4*err+σ+common/2≤ common+expensive ∧
        0≤ lossF ∧ lossF+common/2≤ common+expensive ∧
        0≤ lossSuffix ∧ lossSuffix≤ common+expensive ∧
        2*err+504*σ≤506*σ ∧
        3*e+4*err+σ*((32*(n+2)+lossThreshold+4:ℕ):ℝ)+loss≤β/4 ∧
        σ≤ target-T)
    (Horders:∀ σ err:ℝ,σ₀≤σ→σ≤2*σ₀→σ≤1→0≤ err→err≤σ→
      let target:=β+ηloss+2
      let TA:=target+4*σ₀
      let TB:=target+4*σ₀
      let TlossB:=target+14*σ₀
      ((3*(n+2)+1:ℕ):ℝ)+TlossB≤(26*σ)*(JB:ℝ) ∧
      TB+4*err+σ≤ TlossB ∧ target+2*σ≤ TA ∧ target+2*σ≤ TB ∧
      2*(n+3:ℕ)+2+4*err+TA≤32*σ*(j+1:ℕ))
    (HfarNumeric:      ∀ (K C Bc T α Ustat c : ℝ) (hK : 0≤ K) (hC : 0≤ C) (hBc : 0≤ Bc) (hT : 0≤ T) (hα : 0≤α) (hc : 0< c)
        (Kdeg : ℕ),
      ∃ N₀ : ℕ,∀ N≥ N₀,∀ s : ℕ,σ₀*(N:ℝ)≤ s→∀ S:ℝ,0≤ S→S≤(2:ℝ)^N→
        let R := (2:ℝ)^N
        let E := T*S^((n+1)+3)*((2:ℝ)^(-(s:ℝ)))^(Jstat+1)
        let Ebad := C*Bc*(2:ℝ)^(-((s:ℝ)*Jrad))*α+(15/4)*E*α
        let Cerr := (15/4)*(E*α+(α+E)*E)+Ebad
        (2:ℝ)^(-(s:ℝ))≤ c ∧ 4*max 1 Ustat≤(2:ℝ)^(19*s) ∧
        K*(Bc*Bc)*c^(-((n+1:ℕ):ℝ))*(((2*Kdeg+1)^(2*(n+2)):ℕ):ℝ)≤ R^σ₀ ∧
        (N:ℝ)+1≤ R^σ₀ ∧ 2≤ R^σ₀ ∧ Cerr*R^(((n+2:ℕ):ℝ)+4*err)≤ R^(-(β+ηloss+1)))
    (aperture:ℝ) (hap:0< aperture) (hap₁:aperture≤1) :
    ∃ Ctest:ℝ,2*Real.pi≤ Ctest∧1≤ Ctest∧P.dmax-P.dmin≤ Ctest∧
    ∃ CM≥(1:ℝ),∃ CA≥(1:ℝ),∃ CW≥(0:ℝ),
      ∀ (Cmask Camp Cword:ℝ),CM≤ Cmask→CA≤ Camp→CW≤ Cword→
      ∃ N₀:ℕ,∀ N≥ N₀,
        let R:ℝ := (2:ℝ)^N
        let q := ⌈κ*(N:ℝ)⌉₊
        let s := ⌈σ₀*(N:ℝ)⌉₊
        let σ := (s:ℝ)/N
        let M := 4*(N/q)+5
        let K := M+N/s
        let B : ℝ := 32*((n+2:ℕ):ℝ)+lossThreshold+520
        let expensive := B*σ
        let loss := (K:ℝ)*common+(M:ℝ)*expensive+(((n+2:ℕ):ℝ)/N)*(10*q)+
          (ηloss+((n+2:ℕ):ℝ)*(100*q)/N+4*σ)+ηloss
        let Jtest := 2*(N:ℝ)+4
        ∀ (μ:Measure E) (C:ActualLiteralOuterClasses E (n+2) N) (t:List ℕ)
          (frost:ℝ) (hClass:C.Good b o cube μ frost err lam κclass) (ht:t∈C.ids)
          (F:List ℕ→FullAnchorTests (SuffixAnchorIndex (n+2)) E)
          (hTest:ActualLiteralOuterTestsRealization C μ b o cube P.Ψ P.e (P.Φ P.e)
            (Real.sqrt ((n+2:ℕ):ℝ)*cube.side) err σ Jtest P.c P.c_pos lossThreshold F)
          (base:ℕ) (hbase:lam*(N:ℝ)≤ base),
          let ctx := actualLiteralOuterClassContext b o cube μ C t (F t) q s P.pole D (P.Φ P.e)
            (actualLiteralBorelRoot P.e P.w₀ P.pole) Ctest
          ∀ x:ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2)
            (ActualLiteralGlobalGood ctx base P.sep P.dmin P.dmax Cmask Camp P.c mOrder P.Ncap P.cap P.Lchart P.capPole P.tangent),
            ctx.fullEnergy x.val≤ R^(2*ctx.profile x.val.frame.start-
              actualFramePotential ctx.profile (((n+2:ℕ):ℝ)/N) q x.val.frame+loss) := by
  classical
  letI := P.tags_nonempty
  let Zphys := closedBall (0:E) (P.e/80)
  let Uphys := ball (0:E) (9*(P.e/80))
  let UΨ := Ioo (-P.ε) P.ε×ˢ(P.O×ˢball (0:E) (1/4))
  let Kgeom := retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))
  let Cdir := {P.e}×ˢKgeom
  let Ptest := actualLiteralPhysicalPtest (actualLiteralHighPtest (E:=E) P.Rloc P.γ P.Bmax) P.e P.Rloc Zphys
  let w := actualLiteralBorelRoot P.e P.w₀ P.pole
  let Dframe := actualLiteralBorelFrameDistance D
  let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*cube.side
  have hrootZ : suffixPhysicalCube b o cube⊆Zphys := hroot.trans (closedBall_subset_closedBall (by linarith only [P.e_pos]))
  have hZU : Zphys⊆Uphys := closedBall_subset_ball (by linarith only [P.e_pos])
  have hUΨ : IsOpen UΨ := isOpen_Ioo.prod (P.O_open.prod isOpen_ball)
  obtain ⟨hmax,htouch⟩ := P.suffix_max_touch
  obtain ⟨_,hMetric,hDiag,hSym⟩ := P.phase_metric
  obtain ⟨Kdir,hKd,Kdist,hKdt,Kloc,hKl,KF,hKF,CF,hCF,CM,hCM,CA,hCA,CW,hCW,Cstar,hCs,Hinner⟩ :=
    actualLiteral_actual_inner_recurrence (E:=E) n j JB mOrder Jstat Jrad P.Kstat hUΨ P.Ψ_smooth
      P.ε P.MB P.εB P.CB P.Ccap P.MB_nonneg P.CB_nonneg (by linarith only [P.Ccap_one]) P.B
      P.Ncap P.cap (fun i=>(P.cap_smooth i).1) (fun i=>(P.cap_smooth i).2) P.Lchart P.capPole P.tangent
      (fun i=>(P.cap_unit i).1) (fun i=>(P.cap_unit i).2) P.Lchart_eq P.cap_support P.words hWords P.d₀ P.Cinv P.Cgeom P.Md P.d₀_pos
      P.w₀ P.Φ Dframe Ptest Kgeom P.Rloc P.A b o cube P.e P.e_pos P.e_phase P.e_B P.e_one D w P.O Uphys Zphys
      P.O_open isOpen_ball (isCompact_closedBall _ _) hZU (convex_closedBall _ _) P.sphere_O P.phase_smooth P.sep P.rootLip P.sep_pos P.rootLip_pos.le Cdir
      P.D_meas P.dir_meas P.phase_meas (fun x hx y hy hne=>(P.root_touch x hx y hy hne).1)
      P.root_lipschitz hmax htouch hrootZ (fun x hx y hy hne=>(P.root_touch x hx y hy hne).2.1)
  let rSuffix := ⌈Kdist+2⌉₊+1
  have hrs : 1≤ rSuffix := by dsimp [rSuffix]; omega
  have hrs' : Kdist+1≤(rSuffix:ℝ)-1 := by
    have H := Nat.le_ceil (Kdist+2)
    dsimp [rSuffix]; push_cast; linarith only [H]
  let Ctest := max (2*Real.pi) (max 1 (max (P.dmax-P.dmin) (2*(rSuffix:ℝ))))
  have hCut : 2*Real.pi≤ Ctest := le_max_left _ _
  have hCf : 1≤ Ctest := (le_max_left _ _).trans (le_max_right _ _)
  have hCutStop : P.dmax-P.dmin≤ Ctest := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCt : 2*(rSuffix:ℝ)≤ Ctest := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Ctest,hCut,hCf,hCutStop,CM,hCM,CA,hCA,CW,hCW,?_⟩
  intro Cmask Camp Cword hCM' hCA' hCW'
  obtain ⟨Ninner,HI⟩ := Hinner Cmask Camp Cword P.c σ₀ hCM' hCA' hCW' P.c_pos P.c_half hσ₀
  let k := ⌈1/cube.side+2*((n+2:ℕ):ℝ)⌉₊
  let Kdeg := ⌈2/cube.side+2*((n+2:ℕ):ℝ)⌉₊
  have hk : 1≤((k:ℝ)-2*((n+2:ℕ):ℝ))*cube.side := by
    have H : 1/cube.side≤(k:ℝ)-2*((n+2:ℕ):ℝ) := by dsimp [k]; linarith only [Nat.le_ceil (1/cube.side+2*((n+2:ℕ):ℝ))]
    exact (div_le_iff₀ cube.pos).mp H
  have hKdeg : 2/cube.side+2*((n+2:ℕ):ℝ)≤ Kdeg := Nat.le_ceil _
  let Aw := max 1 (max P.Ccap (3*Bdiam))
  have hAw : 1≤ Aw := le_max_left _ _
  have hcapAw : P.Ccap≤ Aw := (le_max_left _ _).trans (le_max_right _ _)
  have hdiamAw : 3*Bdiam≤ Aw := (le_max_right _ _).trans (le_max_right _ _)
  let WordCharge := ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2
  let LeadCharge := 2*(actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag P.words (j+1)))
        (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal P.Cgeom)
        (shellGnomonicEnergyCost (Module.finrank ℝ E) P.Md) (ENNReal.ofReal (Camp*Camp))).toReal
  let InvCharge := 2*((P.Cinv*P.d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2
  have hCmask0 : 0≤ Cmask := zero_le_one.trans (hCM.trans hCM')
  have hCword0 : 0≤ Cword := hCW.trans hCW'
  have hdiam0 : 0≤ Bdiam := mul_nonneg (Real.sqrt_nonneg _) cube.pos.le
  obtain ⟨Nhigh,Hhigh⟩ := actualLiteral_high_numeric_eventual (n+2) JB σ₀ P.c aperture Aw P.MB Bdiam P.CB P.d₀ Cmask cube.side
    WordCharge LeadCharge InvCharge hσ₀ hσ₀1 P.c_pos hap hAw P.MB_nonneg hdiam0 P.CB_nonneg P.d₀_pos hCmask0 cube.pos
    (by dsimp [WordCharge]; positivity) (by dsimp [LeadCharge]; positivity) (by dsimp [InvCharge]; positivity)
  let Ksuffix := (((2*⌈Ctest⌉+3).toNat:ℕ):ℝ)*((2*rSuffix+1:ℕ):ℝ)*Kloc
  obtain ⟨Ncoeff,Hcoeff⟩ := actualLiteral_local_payment_coefficients (n+2) (n+1) k mOrder Kdeg σ₀ common hσ₀ hcommon Cstar P.dmin P.dmax Ctest Cword KF P.Bc P.c Ksuffix
    hCs P.dmin_pos P.dmax_pos (zero_le_one.trans hCf) hCword0 hKF P.Bc_nonneg P.c_pos (by dsimp [Ksuffix]; positivity)
  obtain ⟨Ndir,Hdir⟩ := actualLiteral_suffix_direction_eventual κ Kdir P.c hκ hKd P.c_pos
  obtain ⟨Ndepth,Hdepth⟩ := actualLiteral_high_depth_budget P.e P.Rloc lam P.e_pos P.Rloc_pos hlam
  obtain ⟨Nsphere,Hsphere⟩ := actualLiteral_dyadic_poly_absorb (C:=4*((volume:Measure E).toSphere.real univ)^2) (by positivity) hηloss 0
  obtain ⟨Nfar,Hfar⟩ := HfarNumeric KF CF P.Bc P.Tstat ((volume:Measure E).toSphere univ).toReal P.Ustat P.c
    hKF hCF P.Bc_nonneg P.Tstat_nonneg (by positivity) P.c_pos Kdeg
  let N₀ := max Nparam (max Ninner (max Nhigh (max Ncoeff (max Ndir (max Ndepth (max Nsphere Nfar))))))
  refine ⟨N₀,?_⟩
  intro N hN₀
  dsimp only
  intro μ C t frost hClass ht F hTest base hbase x
  let R:ℝ := (2:ℝ)^N
  let q := ⌈κ*(N:ℝ)⌉₊
  let s := ⌈σ₀*(N:ℝ)⌉₊
  let σ := (s:ℝ)/N
  let expensive := (32*((n+2:ℕ):ℝ)+lossThreshold+520)*σ
  let Tpay := β+ηloss+1
  let Ttarget := β+ηloss+2
  let TA := Ttarget+4*σ₀
  let TB := Ttarget+4*σ₀
  let TlossB := Ttarget+14*σ₀
  let Jtest := 2*(N:ℝ)+4
  have hNparam : Nparam≤ N := by dsimp [N₀] at hN₀; omega
  obtain ⟨hN,hq,hs,hsq,hqlo,hqhi,hσlo,hσhi,hσ1,hKpath,htwo,hbranch,hσtwo,hβtwo,hTpay,hTgtβ,hexp,hterm,hloss,hloss8,Hloss⟩ := Hround N hNparam
  have hσ : 0≤σ := hσ₀.le.trans hσlo
  have herrσ : err≤σ := herrσ₀.trans hσlo
  obtain ⟨_,_,hExp,_,hDirect,hCostN,_,hCostF,_,hSuffix,_,_,hTarget⟩ := Hloss err 0 herr herrσ le_rfl hσ
  obtain ⟨hpayT,hpayResidual,hTA,hTB,hOrder⟩ := Horders σ err hσlo hσhi hσ1 herr herrσ
  have hs₀ : σ₀*(N:ℝ)≤ s := (le_div_iff₀ (by positivity : 0<(N:ℝ))).mp hσlo
  obtain ⟨hpayCount,hsmall,hpayGeom,hpayWidth,hpayTol,hpayCap,hpayWord,hpayIBP,hpayA,hdPay,hLead,hRes⟩ :=
    Hhigh N (by dsimp [N₀] at hN₀; omega) s hN hs₀
  obtain ⟨hLowCoef,hHighCoef,hLiftPoly,hRawPoly,hpoly,hcount,hSuffixCoef,_,_,_⟩ :=
    Hcoeff N (by dsimp [N₀] at hN₀; omega) s hN hs₀
  have hSphereConst : 4*((volume:Measure E).toSphere.real univ)^2≤ R^ηloss := by
    simpa [R] using Hsphere N (by dsimp [N₀] at hN₀; omega)
  have hR : 1≤ R := one_le_pow₀ (by norm_num)
  have hRσ : R^σ₀≤ R^σ := Real.rpow_le_rpow_of_exponent_le hR hσlo
  have hFarnum := Hfar N (by dsimp [N₀] at hN₀; omega) s hs₀ 0 le_rfl (by positivity)
  obtain ⟨hcN,hUstat,_,_,_,_⟩ := hFarnum
  have hError : ∀ W≥(1:ℝ),2*W≤ R→
      let α := (volume:Measure E).toSphere
      let Err := P.Tstat*(2*W)^((n+1)+3)*((2:ℝ)^(-(s:ℝ)))^(Jstat+1)
      let Ebad := CF*P.Bc*(2:ℝ)^(-((s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
      let Cerr := (15/4)*(Err*α.real univ+(α.real univ+Err)*Err)+Ebad
      Cerr*R^(((n+2:ℕ):ℝ)+4*err)≤ R^(-Tpay) := by
    intro W hW hWR
    exact (Hfar N (by dsimp [N₀] at hN₀; omega) s hs₀ (2*W) (by positivity) hWR).2.2.2.2.2
  let ρ := chargedOriginalClassLaw μ (C.X t)
  let A := actualDyadicCenteredProfile N (n+2) (C.m t)
  let prof := fun p t=>R^(profileIntervalCost A p p t+2*err+504*σ)
  obtain ⟨hFRad,hFMeas,Hreal⟩ := hTest
  obtain ⟨PT,odd,gap,hEq,hPar,_⟩ := Hreal t ht
  let T := suffixOriginalProjectionTests (P.Φ P.e) b o cube ρ R σ Jtest P.c P.c_pos prof odd gap
  obtain ⟨PT',hPT',hPTmix,hPTgood⟩ := suffixMixedTests_parallel_radius_exact PT T R σ P.c
    (fun j=>by rw [←hEq];exact hFRad t ht j) (fun _=>rfl)
  have hEq' : F t=suffixMixedTests PT' T := hEq.trans hPTmix.symm
  let ctx := actualLiteralOuterClassContext b o cube μ C t (F t) q s P.pole D (P.Φ P.e) w Ctest
  obtain ⟨hProb,_,hAE,_,hLower,hUpper⟩ :=
    actualLiteral_outer_class_context_data b o cube μ C t (F t) q s P.pole D (P.Φ P.e) w Ctest frost err lam κclass hClass ht herr
  letI : IsProbabilityMeasure ρ := hProb
  obtain ⟨hClassZ,hXS,hPoints,hPhase⟩ := P.class_geometry b o cube hroot (C.leaves t)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hLip,_⟩ := hClass.2.2.2 t ht
  have hGoodM : ∀ i j,MeasurableSet ((suffixMixedTests PT' T).good i j) := by
    intro i j;rw [←hEq'];exact hFMeas t ht i j
  have hGood : ∀ i p g (hp:p≤ N) (hg:g≤ p) (j:bCanonicalOccupiedPrefixes (C.leaves t) p),
      (suffixMixedTests PT' T).good (i+1) ((p,p-g,false),j.val)⊆
        retainedPhysicalParallelGood Finset.univ P.Ψ P.e
          (fun k:bCanonicalOccupiedPrefixes (C.leaves t) p=>P.e⁻¹ • suffixPhysicalCentre b o (cube.descend k.val))
          j (Bdiam/(2:ℝ)^g) (directionTestWidth R σ Jtest (i+1:ℕ) p)
          (actualParallelThreshold R σ lossThreshold (fun g p=>profileIntervalCost A p g p) g p:ℝ≥0∞) := by
    intro i p g hp hg j
    change PT'.good (i+1) ((p,p-g,false),j.val)⊆_
    rw [hPTgood _ _ rfl,hPar (i+1) p g hp hg j]
  have hProf : ∀ p t:ℕ,p≤ t→t≤ N→0≤ prof p t∧prof p t≤ R^(profileIntervalCost A p p t+506*σ) := by
    intro p t hpt ht
    refine ⟨by positivity,Real.rpow_le_rpow_of_exponent_le hR ?_⟩
    linarith only [herrσ]
  have hDist : ∀ x∈suffixPhysicalCube b o cube,∀ y∈suffixPhysicalCube b o cube,dist y x≤ P.m⁻¹*D (x,y) := by
    intro x hx y hy
    have H := (hMetric x (hrootZ hx) y (hrootZ hy)).1
    rw [dist_comm] at H
    exact (le_div_iff₀ P.m_pos).mpr (by simpa [mul_comm] using H) |>.trans_eq (by ring)
  have hBmax : P.m⁻¹*P.dmax≤ P.Bmax := by
    rw [P.Bmax_eq]
    calc
      _ = P.dmax/P.m := by ring
      _ ≤ _ := le_max_right _ _
  have hPtest : ∀ p∈actualLiteralHighPtest (E:=E) P.Rloc P.γ P.Bmax,∀ hp:p.1=P.e,∀ hp₂:0< p.2.1,
      let F := actualLowPhysicalLeftCoord p (by rw [hp];exact P.e_pos.ne') hp₂.ne'
      let G := actualLowPhysicalRightCoord p (by rw [hp];exact P.e_pos.ne') hp₂.ne'
      (∀ u∈closedBall (0:E) P.Rloc,∀ v∈closedBall (0:E) P.Rloc,F u∈Zphys∧G v∈Zphys∧F u≠G v)→p∈Ptest := by
    intro p hp hp₁ hp₂
    dsimp only
    intro h
    exact actualLiteralPhysicalPtest_mem _ _ _ _ _ hp hp₁ (hp₁.symm ▸ P.e_pos) hp₂ h
  have hFrame : ∀ x∈suffixPhysicalCube b o cube,∀ y∈suffixPhysicalCube b o cube,x≠y→
      Dframe (smoothPatchPhysicalMorseParameter P.e (x,y))=D (x,y)∧P.w₀ (smoothPatchPhysicalMorseParameter P.e (x,y))=(w (x,y):E) := by
    intro x hx y hy hne
    exact ⟨actualLiteralBorelFrameDistance_canonical D P.e P.e_pos _ _ hne,(P.root_touch x (hrootZ hx) y (hrootZ hy) hne).2.1.symm⟩
  have hDiamSmall : 2*Bdiam≤ P.c/(2*P.M) := by rw [←P.sep_eq];exact hThin
  have hDhalf : Bdiam≤1/2 := hDiamHalf
  have hMax : P.M*(2+2*Bdiam)≤ P.dmax := by rw [P.dmax_eq];nlinarith only [mul_le_mul_of_nonneg_left hDhalf P.M_pos.le]
  have hmin : P.dmin≤ P.m*P.c/(2*P.M) := by rw [P.dmin_eq,P.sep_eq];ring_nf <;> exact le_rfl
  have hlevel : ((2*N+2:ℕ):ℝ)≤ Jtest := by dsimp [Jtest];push_cast;linarith only []
  have hJtest : 0< Jtest := by dsimp [Jtest];positivity
  have hEε : P.e∈Ioo (-P.ε) P.ε := ⟨by linarith only [P.e_pos,P.ε_pos],by linarith only [P.e_phase,P.ε_pos]⟩
  have hTarget' : Tpay+σ≤ Ttarget := by dsimp [Tpay,Ttarget];linarith only [hσ1]
  have hmetric : ∀ x∈literalCanonicalClassSupport b o cube (C.leaves t),∀ y∈literalCanonicalClassSupport b o cube (C.leaves t),4*P.c*dist x y≤ D (x,y) :=
    fun x hx y hy=>(mul_le_mul_of_nonneg_right P.c_metric dist_nonneg).trans (hMetric x (hClassZ hx) y (hClassZ hy)).1
  let ctx' : ActualLiteralNamedContext E (n+2) N := ⟨b,o,cube,ρ,A,q,s,suffixMixedTests PT' T,P.pole,D,P.Φ P.e,w,Ctest,actualDyadicModelMass N (C.m t)⟩
  have hctx : ctx=ctx' := by dsimp [ctx,ctx',actualLiteralOuterClassContext];rw [hEq']
  let hx : ActualLiteralAdmissible E (EuclideanSpace ℝ (Fin (n+1))) (n+2)
      (ActualLiteralGlobalGood ctx' base P.sep P.dmin P.dmax Cmask Camp P.c mOrder P.Ncap P.cap P.Lchart P.capPole P.tangent) := ⟨x.val,x.property.1,by simpa only [←hctx] using x.property.2⟩
  have hpayGeom' : 16*P.MB*Bdiam*(((n+1:ℕ):ℝ)+1)≤((2:ℝ)^s)^20 := by
    convert hpayGeom using 1 <;> push_cast <;> ring
  have H := HI (show Ninner≤ N by dsimp [N₀] at hN₀;omega) hN ρ (C.m t) q s hq hs hsq hs₀ PT' prof P.pole Ctest Jtest hJtest odd gap
    hPT' hProf hGoodM (C.leaves t) hAE
    (fun x hx=>(closedBall_subset_closedBall (by norm_num : (1/80:ℝ)≤1/10)) (hXS x hx))
    (fun p hp l=>(closedBall_subset_closedBall (by norm_num : (1/80:ℝ)≤1/10)) (hPoints p hp l))
    P.normalized_graph_domain hPhase err herr herrσ hLower hUpper hLip lossThreshold hGood
    aperture Aw TlossB TB TA Ttarget Tpay hap hap₁ hAw hcapAw hdiamAw hpayCount hsmall hpayGeom' hpayWidth hpayTol hpayCap hpayWord hpayIBP
    hpayT hpayResidual hTA hTB hTarget' hpayA hdPay hOrder hLead hRes
    base P.dmin P.dmax P.γ P.Bmax P.m⁻¹ common expensive ηloss P.dmin_pos P.dmax_pos P.γ_pos P.separation_margin hRloc (inv_nonneg.mpr P.m_pos.le) hBmax
    hroot hPtest Subset.rfl (fun a ha=>Hdepth N (by dsimp [N₀] at hN₀;omega) a (hbase.trans (by exact_mod_cast ha)))
    hDist hFrame P.frame_meas P.w₀_meas hCut hCutStop hCf hlevel hcommon.le hexp hbranch hExp hDirect hCostN hCostF hSuffix hLowCoef hHighCoef
    (fun a p hap=>Hdir N (by dsimp [N₀] at hN₀;omega) hN q a p hqlo hap)
    rSuffix hrs hrs' hCt hSuffixCoef P.Bc P.Ustat P.Tstat hcN P.Bc_nonneg P.Tstat_nonneg hUstat k Kdeg hKdeg (hDiamHalf.trans (by norm_num)) hk hpoly hcount hError
    (ball (0:E) (1/4)) P.ε (1/80) P.ε_pos hEε isOpen_ball (convex_ball _ _) (closedBall_subset_ball (by norm_num)) P.Ψ_smooth P.Ψ_flat hXS
    (fun x hx=>hDiag x (hClassZ hx)) Cdir Subset.rfl Dframe
    (fun x hx y hy hne=>P.reversed_frame x (hClassZ hx) y (hClassZ hy) hne)
    (fun x hx y hy hne=>P.reversed_critical x (hClassZ hx) y (hClassZ hy) hne)
    P.cpos P.cneg P.far.support P.far.coefficient P.far.polynomial hmetric
    (fun x hx y hy=>P.phase_gap x (hClassZ hx) y (hClassZ hy)) P.m P.M P.m_pos P.M_pos hDiamSmall hMetric (le_of_eq P.sep_eq) hmin hMax
    hRawPoly hLiftPoly hηloss.le hTpay hSphereConst hKpath htwo hx
  let y := x.val
  have H' : ctx'.fullEnergy y≤R^(2*ctx'.profile y.frame.start-
      actualFramePotential ctx'.profile (((n+2:ℕ):ℝ)/N) q y.frame+
      (((4*(N/q)+5)+N/s:ℕ):ℝ)*common+((4*(N/q)+5:ℕ):ℝ)*expensive+
      (((n+2:ℕ):ℝ)/N)*(10*q)+(ηloss+((n+2:ℕ):ℝ)*(100*q)/N+4*σ)+ηloss) := H
  change ctx.fullEnergy y≤R^(2*ctx.profile y.frame.start-
    actualFramePotential ctx.profile (((n+2:ℕ):ℝ)/N) q y.frame+
    ((((4*(N/q)+5)+N/s:ℕ):ℝ)*common+((4*(N/q)+5:ℕ):ℝ)*expensive+
      (((n+2:ℕ):ℝ)/N)*(10*q)+(ηloss+((n+2:ℕ):ℝ)*(100*q)/N+4*σ)+ηloss))
  rw [hctx]
  exact H'.trans (Real.rpow_le_rpow_of_exponent_le hR (by ring_nf <;> exact le_rfl))
end
end Falconer
