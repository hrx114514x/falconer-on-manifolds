import Falconer.ActualLiteralFarBandActive
import Falconer.ActualLiteralFarBandPointwise

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d N : ℕ}
  {I J : Type} [Fintype I] [Fintype J]

/-- Whole actual far band from the genuine fixed stationary arrays,
with comparable and unbalanced pointwise estimates discharged by
the true current derivative scale and physical metric/phase law.
Occupation and energy remain literal original class restrictions. -/
theorem actualLiteralFar_band_stationary_active_paid
    (n Jstat Jrad : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K≥(0:ℝ),∃ C≥(0:ℝ),∀ (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      [IsFiniteMeasure ((volume:Measure E).toSphere)]
      (mProf : ℕ→ℝ) (a₀ t₀ a v i j : ℕ)
      (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (haj : a≤j) (hbv : actualFarBandChildDepth a j<v)
      (hN : 0<N) (hd : (n:ℝ)=(d:ℝ)-1)
      (hM : 0<ctx.mass (actualFarBandChildDepth a j)) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (leaves : Finset (FrostmanCube.GridLeaf d N))
      (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
      (l : ℕ) (c S Bc U T : ℝ) (hc : (2:ℝ)^(-(ctx.s:ℝ))≤c) (hS : 1≤S) (hBc : 0≤Bc) (hT : 0≤T)
      (hs : 1≤ctx.s) (hsep : actualFarBandChildDepth a j+2*max l (10*ctx.s)≤v)
      (hU : 4*max 1 U≤(2:ℝ)^(19*ctx.s))
      (hscale : S≤(2:ℝ)^ctx.s*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N) l)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ l,s₁ l=1∨s₁ l= -1) (hs₂ : ∀ l,s₂ l=1∨s₂ l= -1)
      (Kdeg : ℕ) (hKdeg : 2/ctx.cube.side+2*(d:ℝ)≤Kdeg)
      (loss₁ loss₂ lossPoly : ℝ) (hpoly : K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly),
      let b := actualFarBandChildDepth a j
      let R := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let c₁ := actualLiteralOccupiedFloorCodes leaves a b P
      let c₂ := actualLiteralOccupiedFloorCodes leaves a b Q
      let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
      let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
      let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
      let α := (volume:Measure E).toSphere
      let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
      ∀ (hne₁ : c₁.Nonempty) (hne₂ : c₂.Nonempty)
      (hcount₁ : (c₁.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₁))
      (hcount₂ : (c₂.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₂))
      (hTest : ∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
      (hSupport₁ : ∀ x:E×E,(∃ l,a₁ x l≠0)→
        let amp := fun w:E=>u₁.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₁.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hSupport₂ : ∀ x:E×E,(∃ l,a₂ x l≠0)→
        let amp := fun w:E=>u₂.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₂.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hcap₁ : HasCompactSupport u₁.cap) (he₁ : ‖u₁.pole‖=1)
      (ho₁ : ∀ z,⟪u₁.pole,u₁.tangent z⟫_ℝ=0)
      (hax₁ : ∀ t z,u₁.axial (t,z)=t • u₁.pole+u₁.tangent z)
      (hss₁ : tsupport u₁.cap⊆{q | 0<(u₁.axial.symm q).1})
      (hcap₂ : HasCompactSupport u₂.cap) (he₂ : ‖u₂.pole‖=1)
      (ho₂ : ∀ z,⟪u₂.pole,u₂.tangent z⟫_ℝ=0)
      (hax₂ : ∀ t z,u₂.axial (t,z)=t • u₂.pole+u₂.tangent z)
      (hss₂ : tsupport u₂.cap⊆{q | 0<(u₂.axial.symm q).1})
      (hq : 0<ctx.q)
      (hcoef₁ : ∀ x l,‖a₁ x l‖≤Bc*S^(ord₁ l+ord₁ l))
      (hcoef₂ : ∀ x l,‖a₂ x l‖≤Bc*S^(ord₂ l+ord₂ l))
      (hmetric : ∀ x∈Class,∀ y∈Class,4*c*dist x y≤ctx.distance (x,y))
      (hphasegap : ∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y))
      (hpoly₁ : ∀ x∈Class,∀ y∈Class,0<ctx.distance (x,y)→4*max 1 U≤R*ctx.distance (x,y)→4*S^2/(R*ctx.distance (x,y))≤(2:ℝ)^(-(ctx.s:ℝ))→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₁.symbol ctx a₀ t₀ a i) R t α (x,y)-
          ∑ k,farStationaryTerm n (ord₁ k) R (ctx.distance (x,y)) (s₁ k) t (a₁ (x,y) k)‖≤T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1))
      (hpoly₂ : ∀ x∈Class,∀ y∈Class,0<ctx.distance (x,y)→4*max 1 U≤R*ctx.distance (x,y)→4*S^2/(R*ctx.distance (x,y))≤(2:ℝ)^(-(ctx.s:ℝ))→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₂.symbol ctx a₀ t₀ a i) R t α (x,y)-
          ∑ k,farStationaryTerm n (ord₂ k) R (ctx.distance (x,y)) (s₂ k) t (a₂ (x,y) k)‖≤T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)),
      let Err := T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
      let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
      ∀ (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ (P' Q' : List (Fin d→Bool)), P'.length=b→Q'.length=b→
        ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q))→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
          p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/P₀≤ctx.distance p)→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b))→ good P' Q'),
      ∃ Z≥(0:ℝ),
        (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool), P'.length=b ∧ Q'.length=b ∧
          ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q)) ∧ good P' Q' ∧ Z=ctx.positiveEnergy b v (i+1) P' Q') ∧
        actualLiteralFarBandKernel ctx a₀ t₀ a v i u₁ u₂ P Q j≤
          actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*ENNReal.ofReal Z+
          (ENNReal.ofReal ((15/4)*(Err*α.real univ+(α.real univ+Err)*Err))+ENNReal.ofReal Ebad)*ρ B := by
  obtain ⟨K,hK,HK⟩ := actualLiteralFar_band_class_active (E:=E) (V:=V) (d:=d) (N:=N) n ord₁ ord₂
  obtain ⟨C,hC,HC⟩ := actualFar_band_actual_pointwise (E:=E) n Jstat Jrad ord₁ ord₂
  refine ⟨K,hK,C,hC,?_⟩
  intro ctx _ _ mProf a₀ t₀ a v i j P Q hP hQ u₁ u₂ hwidth hv ha₀ hvt hslack hsplit haj hbv
    hN hd hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass l c S Bc U T hc hS hBc hT hs hsep hU hscale
    s₁ s₂ a₁ a₂ hs₁ hs₂ Kdeg hKdeg loss₁ loss₂ lossPoly hpoly
  dsimp only
  intro hne₁ hne₂ hcount₁ hcount₂ hTest hSupport₁ hSupport₂ hcap₁ he₁ ho₁ hax₁ hss₁
    hcap₂ he₂ ho₂ hax₂ hss₂ hq hcoef₁ hcoef₂ hmetric hphasegap hpoly₁ hpoly₂ good hgood
  let b := actualFarBandChildDepth a j
  let R := (2:ℝ)^v
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
  let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
  let α := (volume:Measure E).toSphere
  let Err := T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
  let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
  have hc' : 0<c := (by positivity : 0<(2:ℝ)^(-(ctx.s:ℝ))).trans_le hc
  have hErr : 0≤Err := by dsimp [Err]; positivity
  have hEbad : 0≤Ebad := by dsimp [Ebad]; positivity
  have HP (z) (hz:z∈Bclass) := HC N ctx.s l a j v hN hs haj hsep ctx.phase hΦ ctx.distance
    (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i) hm₁ hm₂ hmb₁ hmb₂ α z hz.1.2 c S Bc U T hc hS hBc hT hU hscale
    (hmetric _ hz.2.1.1 _ hz.2.1.2) (hmetric _ hz.2.2.1 _ hz.2.2.2)
    (hphasegap _ hz.2.1.1 _ hz.2.1.2) (hphasegap _ hz.2.2.1 _ hz.2.2.2)
    (a₁ z.1) (a₂ z.2) s₁ s₂ (hcoef₁ z.1) (hcoef₂ z.2) hs₁ hs₂
    (hpoly₁ _ hz.2.1.1 _ hz.2.1.2) (hpoly₂ _ hz.2.2.1 _ hz.2.2.2)
  exact HK ctx mProf a₀ t₀ a v i j P Q hP hQ u₁ u₂ hwidth hv ha₀ hvt hslack hsplit haj hbv
    hN hd hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass c S Bc Bc hc' hS hBc hBc s₁ s₂ a₁ a₂ hs₁ hs₂
    Kdeg hKdeg loss₁ loss₂ lossPoly hpoly Err Err Ebad hErr hEbad hne₁ hne₂ hcount₁ hcount₂ hTest hSupport₁ hSupport₂
    hcap₁ he₁ ho₁ hax₁ hss₁ hcap₂ he₂ ho₂ hax₂ hss₂ hq (fun x _ _=>hcoef₁ x) (fun x _ _=>hcoef₂ x)
    (fun z hz=>((HP z hz.1).1 hz.2).1)
    (fun z hz=>((HP z hz.1).1 hz.2).2.1)
    (fun z hz=>((HP z hz.1).1 hz.2).2.2)
    (fun z hz=>(HP z hz.1).2 hz.2) good hgood

end
end Falconer
