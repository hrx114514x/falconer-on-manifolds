import Falconer.ActualLiteralFarSymbolChain
import Falconer.ActualLiteralFarSymbolShellClass
import Falconer.ActualLiteralFarErrorNormalizeSum
import Falconer.ActualLiteralNearCanonicalLabels
import Falconer.ActualLiteralDirectConversion

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d : ℕ}
  {I J : Type} [Fintype I] [Fintype J]

/-- Complete actual near-split far shell, with uniform-before-N
stationary constants, true occupied regular class counts at every
band, class-only phase hypotheses, actual model normalization, and
zero-or-admissible selection. The common geometry and endpoint
arrays are unchanged at every band. -/
theorem actualLiteral_far_shell_symbols_paid_uniformN
    (n Jstat Jrad : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K≥(0:ℝ),∃ C≥(0:ℝ),∀ {N : ℕ}
      (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      [IsFiniteMeasure ((volume:Measure E).toSphere)]
      (hN : 0<N) (hd : (n:ℝ)=(d:ℝ)-1)
      (mProf : ℕ→ℝ) (hModel : ctx.mass=actualDyadicModelMass N mProf)
      (hProfile : ctx.profile=actualDyadicCenteredProfile N d mProf)
      (a₀ t₀ a v i : ℕ)
      (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (sym₁ sym₂ : E×E→ℂ)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hq : 0<ctx.q) (hs : 1≤ctx.s) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable sym₁) (hm₂ : Measurable sym₂)
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖sym₁ (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖sym₂ (x,w)‖≤1)
      (leaves : Finset (FrostmanCube.GridLeaf d N))
      (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
      (herr : ℝ) (herr₀ : 0≤herr)
      (hLower : ∀ j≤N,∀ u:bCanonicalOccupiedPrefixes leaves j,
        ENNReal.ofReal (((2:ℝ)^N)^(-mProf j-herr))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val))
      (hUpper : ∀ j≤N,∀ P : List (Fin d→Bool),P.length=j→
        ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ENNReal.ofReal (((2:ℝ)^N)^(-mProf j+herr)))
      (hPosP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
      (hPosQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
      (c S Bc Ustat Tstat : ℝ) (hc : (2:ℝ)^(-(ctx.s:ℝ))≤c) (hS : 1≤S) (hBc : 0≤Bc) (hT : 0≤Tstat)
      (hUstat : 4*max 1 Ustat≤(2:ℝ)^(19*ctx.s))
      (hscale : S≤(2:ℝ)^ctx.s*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N)
        (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a))
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ l,s₁ l=1∨s₁ l= -1) (hs₂ : ∀ l,s₂ l=1∨s₂ l= -1)
      (k Kdeg : ℕ) (hKdeg : 2/ctx.cube.side+2*(d:ℝ)≤Kdeg)
      (hdiam : Real.sqrt d*ctx.cube.side≤1)
      (hk : 1≤((k:ℝ)-2*d)*ctx.cube.side)
      (lossPoly η target : ℝ) (hpoly : K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly)
      (hcount : ((N:ℝ)+1)≤((2:ℝ)^N)^η)
      {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
      (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
      (e : ℝ) (he : 0<e),
      let bsplit := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
      let Vfreq := (2:ℝ)^v
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
      let Sgeom := closedBall (0:E) (1/10)
      let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
      let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
      let h := ctx.cube.side/(2:ℝ)^bsplit
      let c₁ := actualLiteralOccupiedFloorCodes leaves a bsplit P
      let c₂ := actualLiteralOccupiedFloorCodes leaves a bsplit Q
      let α := (volume:Measure E).toSphere
      let Err := Tstat*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
      let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
      let Cerr := (15/4)*(Err*α.real univ+(α.real univ+Err)*Err)+Ebad
      ∀ (hError : Cerr*((2:ℝ)^N)^((d:ℝ)+4*herr)≤((2:ℝ)^N)^(-target))
      (hXS : ∀ x∈Class,F x∈Sgeom)
      (hdom : ∀ w∈sphere (0:E) 1,∀ x∈Sgeom,(e,(w,x))∈U)
      (hPhase : ∀ w : DirectionSphere E,∀ x∈Class,ctx.phase (w,x)=e*Ψ (e,(w,F x)))
      (hTest : ∀ b≤N,∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
      (hSupport₁ : ∀ b≤N,a<b→∀ P' Q' : List (Fin d→Bool),
        ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P'×SuffixParent ctx.basis ctx.origin ctx.cube Q',
        (∃ l,a₁ (xy.1,xy.2) l≠0)→xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
          (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q'))
      (hSupport₂ : ∀ b≤N,a<b→∀ P' Q' : List (Fin d→Bool),
        ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P'×SuffixParent ctx.basis ctx.origin ctx.cube Q',
        (∃ l,a₂ (xy.1,xy.2) l≠0)→xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
          (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q'))
      (hcoef₁ : ∀ x l,‖a₁ x l‖≤Bc*S^(ord₁ l+ord₁ l))
      (hcoef₂ : ∀ x l,‖a₂ x l‖≤Bc*S^(ord₂ l+ord₂ l))
      (hmetric : ∀ x∈Class,∀ y∈Class,4*c*dist x y≤ctx.distance (x,y))
      (hphasegap : ∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y))
      (hpoly₁ : ∀ x∈Class,∀ y∈Class,0<ctx.distance (x,y)→4*max 1 Ustat≤Vfreq*ctx.distance (x,y)→4*S^2/(Vfreq*ctx.distance (x,y))≤(2:ℝ)^(-(ctx.s:ℝ))→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase sym₁ Vfreq t α (x,y)-
          ∑ k,farStationaryTerm n (ord₁ k) Vfreq (ctx.distance (x,y)) (s₁ k) t (a₁ (x,y) k)‖≤Err)
      (hpoly₂ : ∀ x∈Class,∀ y∈Class,0<ctx.distance (x,y)→4*max 1 Ustat≤Vfreq*ctx.distance (x,y)→4*S^2/(Vfreq*ctx.distance (x,y))≤(2:ℝ)^(-(ctx.s:ℝ))→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase sym₂ Vfreq t α (x,y)-
          ∑ k,farStationaryTerm n (ord₂ k) Vfreq (ctx.distance (x,y)) (s₂ k) t (a₂ (x,y) k)‖≤Err)
      (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ b≤N,a<b→b<v→∀ (P' Q' : List (Fin d→Bool)), P'.length=b→Q'.length=b→
        ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q))→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
          p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/(2:ℝ)^b≤ctx.distance p)→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b))→ good P' Q'),
      let ρ := actualGraphParameterMeasure (α.prod α)
      let Cgraph := fun (j : NearShellGridPair d) z => actualGraphChild Ψ e Vfreq
        (shellGraphCellMeasure Sgeom F ctx.measure (nearShellCell ctx.basis o h X j.1))
        (shellGraphCellMeasure Sgeom F ctx.measure (nearShellCell ctx.basis o h Y j.2))
        (shellGraphCellSymbol Sgeom F sym₁) (shellGraphCellSymbol Sgeom F sym₂) z/
          ((ctx.mass bsplit*ctx.mass bsplit:ℝ):ℂ)
      ∃ j∈Finset.Icc a bsplit,∃ Z≥(0:ℝ),
        (Z=0∨∃ P' Q' : List (Fin d→Bool),
          P'.length=actualFarBandChildDepth a j ∧ Q'.length=actualFarBandChildDepth a j ∧
          good P' Q' ∧ ((P'.take a=P∧Q'.take a=P)∨(P'.take a=Q∧Q'.take a=Q)) ∧
          Z=ctx.positiveEnergy (actualFarBandChildDepth a j) v (i+1) P' Q') ∧
        (Vfreq/(2:ℝ)^a)^d*((ctx.mass bsplit*ctx.mass bsplit)/(ctx.mass a*ctx.mass a))^2*
            ‖∫ z,farShellTerm ctx.basis o o h k c₁ c₂ (fun j=>Cgraph j z) ∂ρ‖ ≤
          ((2:ℝ)^N)^(-2*(ctx.profile (actualFarBandChildDepth a j)-ctx.profile a)+(2*herr+2*herr+lossPoly)+η)*Z+
            ((2:ℝ)^N)^(-target) := by
  obtain ⟨K,hK,C,hC,HK⟩ := actualLiteralFar_band_symbols_stationary_active_paid_uniformN (E:=E) (d:=d) n Jstat Jrad ord₁ ord₂
  refine ⟨K,hK,C,hC,?_⟩
  intro N ctx _ _ hN hd mProf hModel hProfile a₀ t₀ a v i P Q hP hQ sym₁ sym₂ hwidth hv ha₀ hvt hslack hsplit hq hs hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass
    herr herr₀ hLower hUpper hPosP hPosQ c S Bc Ustat Tstat hc hS hBc hT hUstat hscale s₁ s₂ a₁ a₂ hs₁ hs₂ k Kdeg hKdeg hdiam hk lossPoly η target hpoly hcount Ψ U hU hΨ e he
  dsimp only
  intro hError hXS hdom hPhase hTest hSupport₁ hSupport₂ hcoef₁ hcoef₂ hmetric hphasegap hpoly₁ hpoly₂ good hgood
  let R := (2:ℝ)^N
  let l := actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a
  let bsplit := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
  let Vfreq := (2:ℝ)^v
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let Sgeom := closedBall (0:E) (1/10)
  let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^bsplit
  let c₁ := actualLiteralOccupiedFloorCodes leaves a bsplit P
  let c₂ := actualLiteralOccupiedFloorCodes leaves a bsplit Q
  let α := (volume:Measure E).toSphere
  let Err := Tstat*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
  let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
  let Cerr := (15/4)*(Err*α.real univ+(α.real univ+Err)*Err)+Ebad
  let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
  let Error := fun j :ℕ => ENNReal.ofReal Cerr*ρ ((((X×ˢX)×ˢ(Y×ˢY)))∩actualFarDyadicBand j)
  have hbv : bsplit<v := by dsimp [bsplit,actualDescentSplit]; omega
  have hbN : bsplit≤N := hbv.le.trans hv
  have haN : a≤N := hsplit.le.trans hbN
  have hh : 0<h := div_pos ctx.cube.pos (by positivity)
  have hR : 0<R := by dsimp [R]; positivity
  have hMa (q:ℕ) : 0<ctx.mass q := by rw [hModel]; unfold actualDyadicModelMass; positivity
  have hμP : ctx.measure X≠0 := by
    intro hzero
    rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hPosP
    exact (lt_irrefl (0:ℝ)) hPosP
  have hμQ : ctx.measure Y≠0 := by
    intro hzero
    rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hPosQ
    exact (lt_irrefl (0:ℝ)) hPosQ
  have hErr : 0≤Err := by dsimp [Err]; positivity
  have hEbad : 0≤Ebad := by dsimp [Ebad]; positivity
  have hCerr : 0≤Cerr := by dsimp [Cerr]; positivity
  have hBand (j:ℕ) (hj:j∈Finset.Icc a bsplit) :
      ∃ Z≥(0:ℝ),(Z=0∨∃ P' Q' : List (Fin d→Bool),P'.length=actualFarBandChildDepth a j∧Q'.length=actualFarBandChildDepth a j∧
        ((P'.take a=P∧Q'.take a=P)∨(P'.take a=Q∧Q'.take a=Q))∧good P' Q'∧Z=ctx.positiveEnergy (actualFarBandChildDepth a j) v (i+1) P' Q')∧
      actualLiteralFarSymbolBandKernel ctx a v sym₁ sym₂ P Q j≤actualLiteralFarBandLead ctx mProf a (actualFarBandChildDepth a j) v (2*herr+2*herr+lossPoly)*ENNReal.ofReal Z+Error j := by
    let b := actualFarBandChildDepth a j
    have hj' := Finset.mem_Icc.mp hj
    have hab : a<b := by dsimp [b,actualFarBandChildDepth]; omega
    have hbs : b≤bsplit := max_le (by omega) hj'.2
    have hbv' : b<v := hbs.trans_lt hbv
    have hbN' : b≤N := hbs.trans hbN
    have hsep' : b+2*max l (10*ctx.s)≤v := by
      have hbs' : b≤v-2*max l (10*ctx.s) := hbs
      have H : a<v-2*max l (10*ctx.s) := hsplit
      omega
    let z₁ := actualLiteralOccupiedFloorCodes leaves a b P
    let z₂ := actualLiteralOccupiedFloorCodes leaves a b Q
    have hn₁ : z₁.Nonempty := actualLiteralOccupiedFloorCodes_nonempty ctx leaves a b hab.le hbN' P hP hclass hμP
    have hn₂ : z₂.Nonempty := actualLiteralOccupiedFloorCodes_nonempty ctx leaves a b hab.le hbN' Q hQ hclass hμQ
    have hc₁ : (z₁.card:ℝ)≤R^(mProf b-mProf a+2*herr) := by
      refine (show (z₁.card:ℝ)≤(bCanonicalParentPrefixes leaves a b P).card by exact_mod_cast actualLiteralOccupiedFloorCodes_card leaves a b P).trans ?_
      exact literalCanonical_parent_count_profile ctx.measure ctx.basis ctx.origin ctx.cube leaves a b hbN' P mProf herr
        (fun p=>hLower b hbN' (bCanonicalParentEmbedding leaves a b P p)) (hUpper a haN P hP)
    have hc₂ : (z₂.card:ℝ)≤R^(mProf b-mProf a+2*herr) := by
      refine (show (z₂.card:ℝ)≤(bCanonicalParentPrefixes leaves a b Q).card by exact_mod_cast actualLiteralOccupiedFloorCodes_card leaves a b Q).trans ?_
      exact literalCanonical_parent_count_profile ctx.measure ctx.basis ctx.origin ctx.cube leaves a b hbN' Q mProf herr
        (fun p=>hLower b hbN' (bCanonicalParentEmbedding leaves a b Q p)) (hUpper a haN Q hQ)
    obtain ⟨Z,hZ0,hZ,hbound⟩ := HK ctx mProf a₀ t₀ a v i j P Q hP hQ sym₁ sym₂ hwidth hv ha₀ hvt hslack hsplit hj'.1 hbv'
      hN hd (hMa b) hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass l c S Bc Ustat Tstat hc hS hBc hT hs hsep' hUstat hscale
      s₁ s₂ a₁ a₂ hs₁ hs₂ Kdeg hKdeg (2*herr) (2*herr) lossPoly hpoly hn₁ hn₂ hc₁ hc₂ (hTest b hbN')
      (hSupport₁ b hbN' hab) (hSupport₂ b hbN' hab) hq hcoef₁ hcoef₂ hmetric hphasegap hpoly₁ hpoly₂ good (hgood b hbN' hab hbv')
    refine ⟨Z,hZ0,hZ,?_⟩
    dsimp [Error,Cerr] at *
    rw [←ENNReal.ofReal_add (by positivity : 0≤(15/4)*(Err*α.real univ+(α.real univ+Err)*Err)) hEbad] at hbound
    exact hbound
  have hmassEq : R^herr*ctx.mass a=R^(-mProf a+herr) := by
    rw [hModel]
    change R^herr*R^(-mProf a)=_
    rw [←Real.rpow_add hR]
    congr 1
    ring
  have hUpP : ctx.measure X≤ENNReal.ofReal (R^herr*ctx.mass a) := by
    rw [hmassEq]
    exact hUpper a haN P hP
  have hUpQ : ctx.measure Y≤ENNReal.ofReal (R^herr*ctx.mass a) := by
    rw [hmassEq]
    exact hUpper a haN Q hQ
  have hErrNorm := actualLiteralFar_error_normalize_sum ctx P Q a v hN (hMa a) hv herr (ENNReal.ofReal Cerr) hUpP hUpQ
    (Finset.Icc a bsplit)
  have hErrorNorm : ENNReal.ofReal (R^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))/(ctx.mass a)^4)*(∑ j∈Finset.Icc a bsplit,Error j)≤ENNReal.ofReal (R^(-target)) := by
    refine hErrNorm.trans ?_
    rw [←ENNReal.ofReal_mul hCerr]
    exact ENNReal.ofReal_le_ofReal hError
  have hcount' : ((Finset.Icc a bsplit).card:ℝ)≤R^η := by
    refine (show ((Finset.Icc a bsplit).card:ℝ)≤(N:ℝ)+1 by rw [Nat.card_Icc]; exact_mod_cast (show bsplit+1-a≤N+1 by omega)).trans hcount
  obtain ⟨hlo,hupper⟩ := actualFar_original_band_range ctx.basis ctx.origin ctx.cube P Q a bsplit hP hQ hdiam o o k hk c₁ c₂
  exact actualLiteralFar_shell_symbols_select_active_class ctx mProf hModel hProfile hN a₀ t₀ a v i P Q sym₁ sym₂ hwidth hv ha₀ hvt hslack hsplit
    hm₁ hm₂ hmb₁ hmb₂ Class (literalCanonicalClassSupport_measurable _ _ _ _) hclass measurableSet_closedBall F F hU hΨ e (ctx.mass bsplit*ctx.mass bsplit)
    (mul_pos (hMa _) (hMa _)) hdom o o hh k c₁ c₂ a bsplit hsplit.le hlo (actualFarBandChildDepth a)
    (fun j hj=>⟨by dsimp [actualFarBandChildDepth]; omega,(max_le (by omega) (Finset.mem_Icc.mp hj).2).trans_lt hbv⟩)
    good (2*herr+2*herr+lossPoly) η (R^(-target)) Error (by positivity) hcount' hErrorNorm
    (fun x hx=>hXS x hx.2) (fun y hy=>hXS y hy.2)
    (fun w x hx=>hPhase w x hx.2) (fun w y hy=>hPhase w y hy.2) hupper hBand

end
end Falconer
