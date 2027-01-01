import Falconer.ActualLiteralNearCanonicalLabelsMem
import Falconer.ActualLiteralNearPaidUniformNPositive
import Falconer.ActualLiteralNearFarOption
import Falconer.ActualLiteralNamedFarBandGeometry
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 2000000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

/-- The actual full near split on genuine occupied original floor
codes. Class-null complements are removed before evaluating the
phase, all occupied path/count identities and profile ratios are
actual, the same persistent global endpoint envelope is inherited,
and the remaining far graph is literally unchanged on the original
parent measure. All endpoint constants are fixed before N. -/
theorem actualLiteral_lifted_near_far_local_uniformN (dim J mOrder Ncap : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (η : Fin Ncap→E→ℝ) (hη : ∀ k,ContDiff ℝ ∞ (η k)) (hηc : ∀ k,HasCompactSupport (η k))
    (Lchart : Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole : Fin Ncap→E) (T : Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole : ∀ k,‖pole k‖=1) (ho : ∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hηsupp : ∀ k,tsupport (η k)⊆{q | 0<((Lchart k).symm q).1}) :
    ∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),∃ Cword≥(0:ℝ),
    ∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (hN : 0<N) (mProfile : ℕ→ℝ)
    (hModel : ctx.mass=actualDyadicModelMass N mProfile)
    (hProfile : ctx.profile=actualDyadicCenteredProfile N d mProfile)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (e : ℝ) (he : 0<e) (leaves : Finset (FrostmanCube.GridLeaf d N))
    (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
    (hXS : ∀ x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves,
      literalPhysicalNormalize e he.ne' x∈closedBall (0:E) (1/10))
    (hdom : ∀ w∈sphere (0:E) 1,∀ x∈closedBall (0:E) (1/10),(e,(w,x))∈U)
    (hΦ : Measurable ctx.phase)
    (hPhase : ∀ w : DirectionSphere E,∀ x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves,
      ctx.phase (w,x)=e*Ψ (e,(w,literalPhysicalNormalize e he.ne' x)))
    (c globalMask globalAmp err : ℝ) (hc : 0<c) (hc₁ : c≤1/2) (herr : 0≤err)
    (hglobalMask : Cmask≤globalMask) (hglobalAmp : Camp≤globalAmp)
    (hRadius : ∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) c j)
    (hLower : ∀ j≤N,∀ u:bCanonicalOccupiedPrefixes leaves j,
      ENNReal.ofReal (((2:ℝ)^N)^(-mProfile j-err))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val))
    (hUpper : ∀ j≤N,∀ P : List (Fin d→Bool),P.length=j→
      ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ENNReal.ofReal (((2:ℝ)^N)^(-mProfile j+err)))
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (u w : ActualLiteralLiftedEndpoint E V)
    (hP : P.length=a) (hQ : Q.length=a)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
    (hPosP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
    (hPosQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
    (hAdm : ActualLiteralPairAdmissible ctx a₀ t₀ a globalMask globalAmp c mOrder η Lchart pole T u w)
    (k : ℕ) (good : ActualLiteralFullState E V d→Prop) (errPay common expensive lossFar branchLoss : ℝ),
    let R := (2:ℝ)^N
    let σ := (ctx.s:ℝ)/N
    let b := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
    let S := closedBall (0:E) (1/10)
    let F := literalPhysicalNormalize e he.ne'
    let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
    let h := ctx.cube.side/(2:ℝ)^b
    let s₁ := actualLiteralOccupiedFloorCodes leaves a b P
    let s₂ := actualLiteralOccupiedFloorCodes leaves a b Q
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let B₁ := u.symbol ctx a₀ t₀ a i
    let B₂ := w.symbol ctx a₀ t₀ a i
    let Vfreq := (2:ℝ)^v
    let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
    let C := fun (j : NearShellGridPair d) z => actualGraphChild Ψ e Vfreq
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h X j.1))
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h Y j.2))
        (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S F B₂) z/
          ((ctx.mass b*ctx.mass b:ℝ):ℂ)
    let Far := (Vfreq/(2:ℝ)^a)^d*((ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a))^2*
            ‖∫ z,farShellTerm ctx.basis o o h k s₁ s₂ (fun j=>C j z) ∂ρ‖
    let Poly := (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*(actualLiteralLiftedSplitCost u w (ENNReal.ofReal Cword) (ENNReal.ofReal Cword)).toReal
    ∀ (hPayPoly : ((((2*k+1:ℕ)^(2*d):ℕ):ℝ)*((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤R^σ))
    (hs : 1≤ctx.s)
    (hParent : good (.lifted a₀ t₀ a v i P Q u w))
    (hNearGood : ∀ P' Q' (iu : Fin (endpointWordSplits u.word).length) (iw : Fin (endpointWordSplits w.word).length),
      P'.length=b→Q'.length=b→P'.take a=P→Q'.take a=Q→
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P')→
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q')→
      ActualLiteralPairAdmissible ctx a₀ t₀ b globalMask globalAmp c mOrder η Lchart pole T (u.childWord iu) (w.childWord iw)→
      good (.lifted a₀ t₀ b v i P' Q' (u.childWord iu) (w.childWord iw)))
    (hLossF : 0≤lossFar) (hbranch : 0≤branchLoss) (htwo : 2≤R^branchLoss)
    (hCostN : 2*err+2*err+σ+branchLoss≤common+expensive)
    (hCostF : lossFar+branchLoss≤common+expensive)
    (hFar : ∃ j∈Finset.Icc a b,∃ Z≥(0:ℝ),
      (Z=0∨∃ P' Q' : List (Fin d→Bool),
        P'.length=actualFarBandChildDepth a j ∧ Q'.length=actualFarBandChildDepth a j ∧
        good (.raw (.positive (actualFarBandChildDepth a j) v (i+1) P' Q')) ∧
        Z=ctx.positiveEnergy (actualFarBandChildDepth a j) v (i+1) P' Q') ∧
      Far≤R^(-2*(ctx.profile (actualFarBandChildDepth a j)-ctx.profile a)+lossFar)*Z+errPay),
    let x : ActualLiteralAdmissible E V d good := ⟨.lifted a₀ t₀ a v i P Q u w,⟨hP,hQ,show a≤v by omega⟩,hParent⟩
    Nonempty (ActualLiteralLocalWitness ctx good R errPay common expensive x) := by
  obtain ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,HK⟩ :=
    actualLiteral_near_paid_uniformN_positive (E:=E) (V:=V) (d:=d) dim J mOrder Ncap η hη hηc Lchart pole T hpole ho hηsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,?_⟩
  intro N ctx _ hN mProfile hModel hProfile Ψ U hU hΨ e he leaves hclass hXS hdom hΦ hPhase c globalMask globalAmp err hc hc₁ herr
    hglobalMask hglobalAmp hRadius hLower hUpper a₀ t₀ a v i P Q u w hP hQ hwidth hv ha₀ hvt hslack hsplit hPosP hPosQ hAdm k good errPay common expensive lossFar branchLoss
  dsimp only
  intro hPayPoly hs hParent hNearGood hLossF hbranch htwo hCostN hCostF hFar
  obtain ⟨P',Q',iu,iw,hvalid,hpreP,hpreQ,hpP,hpQ,hAdm',hstep,hPoly,hNear⟩ :=
    HK ctx hN mProfile hModel hProfile hU hΨ e he leaves hclass hXS hdom hΦ hPhase c globalMask globalAmp err hc hc₁ herr
      hglobalMask hglobalAmp hRadius hLower hUpper a₀ t₀ a v i P Q u w hP hQ hwidth hv ha₀ hvt hslack hsplit hPosP hPosQ hAdm k hPayPoly
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let b := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
  let S := closedBall (0:E) (1/10)
  let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^b
  let s₁ := actualLiteralOccupiedFloorCodes leaves a b P
  let s₂ := actualLiteralOccupiedFloorCodes leaves a b Q
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let B₁ := u.symbol ctx a₀ t₀ a i
  let B₂ := w.symbol ctx a₀ t₀ a i
  let Vfreq := (2:ℝ)^v
  let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
  let Cgraph := fun (j : NearShellGridPair d) z => actualGraphChild Ψ e Vfreq
      (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h X j.1))
      (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h Y j.2))
      (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S F B₂) z/
        ((ctx.mass b*ctx.mass b:ℝ):ℂ)
  let Far := (Vfreq/(2:ℝ)^a)^d*((ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a))^2*
          ‖∫ z,farShellTerm ctx.basis o o h k s₁ s₂ (fun j=>Cgraph j z) ∂ρ‖
  let Ncoef := (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R^(-2*(ctx.profile b-ctx.profile a)+2*err+2*err)*
        (actualLiteralLiftedSplitCost u w (ENNReal.ofReal Cword) (ENNReal.ofReal Cword)).toReal
  let x : ActualLiteralAdmissible E V d good := ⟨.lifted a₀ t₀ a v i P Q u w,⟨hP,hQ,show a≤v by omega⟩,hParent⟩
  have hGood := hNearGood P' Q' iu iw hvalid.1 hvalid.2.1 hpreP hpreQ hpP hpQ hAdm'
  let y : ActualLiteralAdmissible E V d good := ⟨.lifted a₀ t₀ b v i P' Q' (u.childWord iu) (w.childWord iw),hvalid,hGood⟩
  have hR : 0<R := by dsimp [R]; positivity
  have hNcoef := actualLiteralNear_raw_coefficient ctx a₀ t₀ a b v i P Q P' Q' u w (u.childWord iu) (w.childWord iw)
    (ENNReal.ofReal Cword) (ENNReal.ofReal Cword) k (R:=R) (loss₁:=2*err) (loss₂:=2*err) (η:=σ) hR hPoly
  have hNcoef' : Ncoef≤R^(-2*(ctx.profile y.val.frame.start-ctx.profile x.val.frame.start)+(2*err+2*err+σ)) := by
    simpa [Ncoef,actualLiteralRawExponent,actualNamedStepCost,x,y,ActualLiteralFullState.frame,ActualDescentFrame.start] using hNcoef
  have hFar' : Far≤errPay∨∃ z : ActualLiteralAdmissible E V d good,
      ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame z.val.frame .far ∧
        Far≤R^(-2*(ctx.profile z.val.frame.start-ctx.profile x.val.frame.start)+lossFar)*ctx.fullEnergy z.val+errPay := by
    obtain ⟨j,hj,Z,hZ0,hZ,hpay⟩ := hFar
    rcases hZ with hz|⟨P'',Q'',hP'',hQ'',hg,hZ⟩
    · left
      rw [hz,mul_zero,zero_add] at hpay
      exact hpay
    · right
      let depth := actualFarBandChildDepth a j
      have haD : a<depth := by dsimp [depth,actualFarBandChildDepth]; omega
      have hbv : b<v := by dsimp [b,actualDescentSplit]; omega
      have hbD : depth≤b := max_le (by omega) (Finset.mem_Icc.mp hj).2
      let z : ActualLiteralAdmissible E V d good := ⟨.raw (.positive depth v (i+1) P'' Q''),⟨hP'',hQ'',(hbD.trans_lt hbv).le⟩,hg⟩
      refine ⟨z,ActualNamedStep.far hwidth hv ha₀ hvt hslack hsplit haD (hbD.trans_lt hbv),?_⟩
      rw [hZ] at hpay
      exact hpay
  exact actualLiteralLocalWitness.near_far_shell_option ctx good R errPay common expensive Far Ncoef (2*err+2*err+σ) lossFar branchLoss
    hR x y hstep (by dsimp [σ]; positivity) hLossF hbranch htwo hCostN hCostF (by dsimp [Far]; positivity) (by dsimp [Ncoef]; positivity)
    hNcoef' _ rfl hNear hFar'

end
end Falconer
