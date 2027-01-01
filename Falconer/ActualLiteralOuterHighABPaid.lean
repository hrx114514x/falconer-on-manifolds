import Falconer.ActualLiteralOuterHighABExact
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
set_option maxHeartbeats 4000000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (FixedFrameMorseParameter E)] {N:ℕ}
/-- Genuine two-class outer A+B on the actual half-open original
depth-c children. The only named H input is the literal original
mixed lifted child energy, proved from duplicated admissible
starting states. Actual B symbols and tests are transported from
the exact outer lift carrier, not assumed independently. -/
theorem actualLiteralOuter_high_AB_paid (n j JB Ncap:ℕ)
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
    (p:ℝ×ℝ×E×E) (hp:p∈Ptest) (hp₁:0<p.1) (hpε:p.1≤ε/2) (hpB:p.1<εB) (hp₂:0<p.2.1)
    (hgeom:∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,(shellCellFrame p (u,v)).2∈K)
    (hN:0<N) (ctx₁ ctx₂:ActualLiteralNamedContext E (n+2) N) [IsFiniteMeasure ctx₁.measure] [IsFiniteMeasure ctx₂.measure]
    (hbasis:ctx₂.basis=ctx₁.basis) (horigin:ctx₂.origin=ctx₁.origin) (hcube:ctx₂.cube=ctx₁.cube)
    (c i:ℕ) (hc:c≤N) (hc4:4*c≤N) (hq₁:0<ctx₁.q) (hq₂:0<ctx₂.q)
    (leaves₁ leaves₂:Finset (FrostmanCube.GridLeaf (n+2) N))
    (K₁ K₂:Set E) (hK₁:MeasurableSet K₁) (hK₂:MeasurableSet K₂)
    (hAE₁:∀ᵐ x ∂ctx₁.measure,x∈K₁) (hAE₂:∀ᵐ x ∂ctx₂.measure,x∈K₂)
    (hsource₁:∀ x∈K₁, nearShellCoordinates ctx₁.basis ctx₁.origin x∈ctx₁.cube.gridLeafUnion leaves₁ ∧
      x∈SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube [])
    (hsource₂:∀ x∈K₂, nearShellCoordinates ctx₂.basis ctx₂.origin x∈ctx₂.cube.gridLeafUnion leaves₂ ∧
      x∈SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube [])
    (hΦ₁:ctx₁.phase=Φ p.1) (hΦ₂:ctx₂.phase=Φ p.1)
    (hM₁:ctx₁.mass 0=1) (hM₂:ctx₂.mass 0=1) (hmass₁:0<ctx₁.mass c) (hmass₂:0<ctx₂.mass c)
    (m₁ m₂:E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂)
    (W qinv δ Kpow Loss TA amp₁ amp₂:ℝ) (hW:1≤W) (ha:0<amp₁) (hb:0<amp₂)
    (hq0:0≤qinv) (hq1:qinv≤1)
    (τ cap σ Xscale Yscale Lscale aperture Aw Jtest ctest:ℝ) (threshold₁ threshold₂ k₁ k₂:ℕ)
    (I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD Hchild childScale KpowB TB Kmass:ℝ)
    (hHchild:0≤Hchild) (hchildScale:0<childScale) (hKmass:0≤Kmass)
    (Ttarget TAp TBp:ℝ) :
    let R := (2:ℝ)^N
    let Fn := shellGraphLeftCoord p hp₂.ne'
    let Gn := shellGraphRightCoord p hp₂.ne'
    let F := actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne'
    let G := actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne'
    let X := F.symm '' K₁
    let Y := G.symm '' K₂
    let ρ := ctx₁.measure.map F.symm
    let κ := ctx₂.measure.map G.symm
    let μ := shellModelMeasure ρ X (ctx₁.mass 0)
    let ν := shellModelMeasure κ Y (ctx₂.mass 0)
    let Z := closedBall (0:E) (1/10)
    let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*ctx₁.cube.side
    let a₁ := fun z:E×E=>m₁ (F z.1)*(actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube
      ctx₁.profile ctx₁.q c i ctx₁.tests ctx₁.pole (F z.1,z.2):ℂ)
    let a₂ := fun z:E×E=>m₂ (G z.1)*(actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube
      ctx₂.profile ctx₂.q c i ctx₂.tests ctx₂.pole (G z.1,z.2):ℂ)
    let u₁ := fun (tag:ShellWordTag S (j+1)) (ξ:ShellPairSpace E)=>
      actualLiteralOuterLiftEndpoint ctx₁ F (η tag.1) (L tag.1) (pole tag.1) (T tag.1)
        (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].1 W amp₁ m₁ shellEmbedLeft ξ
    let u₂ := fun (tag:ShellWordTag S (j+1)) (ξ:ShellPairSpace E)=>
      actualLiteralOuterLiftEndpoint ctx₂ G (η tag.1) (L tag.1) (pole tag.1) (T tag.1)
        (endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2].2 W amp₂ m₂ shellEmbedRight (-ξ)
    (∀ᵐ x ∂μ,x∈closedBall (0:E) Rloc) →
    (∀ᵐ y ∂ν,y∈closedBall (0:E) Rloc) →
    (∀ x∈X,Fn x∈Z) → (∀ y∈Y,Gn y∈Z) →
    (∀ l:bCanonicalOccupiedPrefixes leaves₁ c,p.1⁻¹ • suffixPhysicalCentre ctx₁.basis ctx₁.origin (ctx₁.cube.descend l.val)∈Z) →
    (∀ l:bCanonicalOccupiedPrefixes leaves₂ c,p.1⁻¹ • suffixPhysicalCentre ctx₂.basis ctx₂.origin (ctx₂.cube.descend l.val)∈Z) →
    qinv≤R^(-δ) → W^2/((R/2)*(p.1*p.2.1)*d₀)≤qinv →
    Kpow+(Loss+TA)/2≤δ*(j+1:ℕ) → W^((n+1)+2)≤R^Kpow →
    (p.1*p.2.1)*(volume.restrict (Icc (R/2) (2*R))).real univ*((μ.real univ)*(ν.real univ))^2≤R^Loss →
    (∀ x w,‖w‖=1→∀ k≤4*(j+1)+(n+2),‖iteratedFDeriv ℝ k (fun v=>a₁ (x,v)) w‖≤W^k) →
    (∀ x w,‖w‖=1→∀ k≤4*(j+1)+(n+2),‖iteratedFDeriv ℝ k (fun v=>a₂ (x,v)) w‖≤W^k) →
    (∀ tag ξ,Measurable (actualLiteralOuterLiftSymbol ctx₁ c i (u₁ tag ξ)) ∧
      (∀ x,ContDiff ℝ ∞ (fun w=>actualLiteralOuterLiftSymbol ctx₁ c i (u₁ tag ξ) (x,w))) ∧
      (∀ x (q:DirectionSphere E),‖actualLiteralOuterLiftSymbol ctx₁ c i (u₁ tag ξ) (x,q)‖≤1) ∧
      (∀ x q,‖q‖=1→∀ k≤JB,‖iteratedFDeriv ℝ k (fun w=>actualLiteralOuterLiftSymbol ctx₁ c i (u₁ tag ξ) (x,w)) q‖≤W^k)) →
    (∀ tag ξ,Measurable (actualLiteralOuterLiftSymbol ctx₂ c i (u₂ tag ξ)) ∧
      (∀ x,ContDiff ℝ ∞ (fun w=>actualLiteralOuterLiftSymbol ctx₂ c i (u₂ tag ξ) (x,w))) ∧
      (∀ x (q:DirectionSphere E),‖actualLiteralOuterLiftSymbol ctx₂ c i (u₂ tag ξ) (x,q)‖≤1) ∧
      (∀ x q,‖q‖=1→∀ k≤JB,‖iteratedFDeriv ℝ k (fun w=>actualLiteralOuterLiftSymbol ctx₂ c i (u₂ tag ξ) (x,w)) q‖≤W^k)) →
    (∀ l:bCanonicalOccupiedPrefixes leaves₁ c,ctx₁.tests.good (i+1) ((c,c,false),l.val)⊆
      retainedPhysicalParallelGood Finset.univ Ψ p.1
        (fun v:bCanonicalOccupiedPrefixes leaves₁ c=>p.1⁻¹ • suffixPhysicalCentre ctx₁.basis ctx₁.origin (ctx₁.cube.descend v.val))
        l Bdiam (directionTestWidth R σ Jtest (i+1:ℕ) c) (threshold₁:ℝ≥0∞)) →
    (∀ l:bCanonicalOccupiedPrefixes leaves₂ c,ctx₂.tests.good (i+1) ((c,c,false),l.val)⊆
      retainedPhysicalParallelGood Finset.univ Ψ p.1
        (fun v:bCanonicalOccupiedPrefixes leaves₂ c=>p.1⁻¹ • suffixPhysicalCentre ctx₂.basis ctx₂.origin (ctx₂.cube.descend v.val))
        l Bdiam (directionTestWidth R σ Jtest (i+1:ℕ) c) (threshold₂:ℝ≥0∞)) →
    0<ρ.real X → 0<κ.real Y → 0<τ → 0<cap → cap≤1 → 0≤σ →
    0<Yscale → 0<aperture → 0≤Lscale → 1≤Aw → 0<Jtest → 0<ctest →
    (R^σ)^10≤Xscale → Yscale≤Xscale*(R^σ)^2 → Lscale≤Xscale*(R^σ)^2 → R*τ=Xscale*(R^σ)^30 →
    W≤Aw*(1+rejectionSymbolBudget (R^σ) Lscale+(rejectionCapRadius (R^σ) Yscale aperture)⁻¹+Yscale/(R^σ)^30) →
    Ccap*cap⁻¹≤W → 4*ctest*(MB*Bdiam)*R^(50*σ)≤R^(500*σ)/Jtest →
    MB*(4*(Bdiam/(2:ℝ)^c)+Bdiam*cap+Bdiam*cap)≤τ/2 →
    MB*(2*(Bdiam/(2:ℝ)^c)+Bdiam*cap)≤τ/(2*((n+1:ℕ)+1)) →
    2*(Bdiam/(2:ℝ)^c)+Bdiam≤W*τ →
    τ+τ+MB*Bdiam*cap≤directionTestWidth R σ Jtest (i+2:ℕ) c →
    (ctx₁.cube.side/(2:ℝ)^c)⁻¹*(4*(2*τ))≤(k₁:ℝ) → (ctx₁.cube.side/(2:ℝ)^c)⁻¹*(4*(2*τ))≤(k₂:ℝ) →
    (ctx₁.mass c*ctx₂.mass c)/(ctx₁.mass 0*ctx₂.mass 0)=R^(-I₁)*R^(-I₂) →
    R^dstep*childScale=R^(n+2) → childScale=(R/(2:ℝ)^c)^(n+2) →
    (ρ.real X*κ.real Y)/(ctx₁.mass 0*ctx₂.mass 0)≤Kmass →
    (((bCanonicalParentPrefixes leaves₁ 0 c []).card*(bCanonicalParentPrefixes leaves₂ 0 c []).card:ℕ):ℝ)≤R^(I₁+I₂+lossC) →
    ((threshold₁*(2*k₂+1)^(n+2):ℕ):ℝ)≤R^(bcost₁+lossD) →
    ((threshold₂*(2*k₁+1)^(n+2):ℕ):ℝ)≤R^(bcost₂+lossD) →
    A₁=I₁-dstep/2 → A₂=I₂-dstep/2 →
    CB*(R/((p.1*p.2.1)⁻¹))^(n+2)*(16/cap+1)^(2*(n+2))≤R^KpowB → KpowB+TB≤(26*σ)*(JB:ℝ) →
    (∀ tag ξ (v:bCanonicalParentPrefixes leaves₁ 0 c []) (w:bCanonicalParentPrefixes leaves₂ 0 c []),
      shellNamedH ctx₁.measure ctx₂.measure (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube v.val)
        (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube w.val) (ctx₁.mass c) (ctx₂.mass c)
        ctx₁.phase ctx₂.phase (actualLiteralOuterLiftSymbol ctx₁ c i (u₁ tag ξ))
        (actualLiteralOuterLiftSymbol ctx₂ c i (u₂ tag ξ)) (n+2) ((2:ℝ)^c) R≤ENNReal.ofReal Hchild) →
    (∀ᵐ z ∂μ.prod ν,0≤D (shellCellFrame p z)) →
    2≤R^σ →
    (separationMeasure (V:=ShellPairSpace E) univ)≠∞ →
    shellGnomonicEnergyCost (Module.finrank ℝ E) Md≠∞ →
    2*(actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag S (j+1)))
      (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
      (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (amp₁*amp₂))).toReal≤R^σ →
    ((p.1*p.2.1)⁻¹)^(n+2)*(Kmass^2*((4*Aw*(aperture⁻¹+5))^JB*R^(-TB)))≤R^(-TBp) →
    2*((p.1*p.2.1)⁻¹)^(n+2)*(((Cinv*d₀^(-((n+1):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2*R^(-TA))≤R^(-TAp) →
    Ttarget+2*σ≤TAp → Ttarget+2*σ≤TBp →
    (∫⁻ r in Icc (R/2) (2*R),
      ‖shellPhysicalTargetAggregate μ ν (fun x=>D (shellCellFrame p x))
        (fun x=>a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))) (n+1) 1 r‖ₑ^2)≤
      ENNReal.ofReal (R^(-A₁-A₂+min bcost₁ bcost₂+lossC+lossD+σ)*Hchild+R^(-Ttarget)) := by
  classical
  dsimp only
  intro hμ hν hXS hYS hpoint₁ hpoint₂ hqcontract hcontract hbudget hWpow hLoss hj₁ hj₂
    hOut₁ hOut₂ hGood₁ hGood₂ hPos₁ hPos₂ hτ hcap hcap₁ hσ hY hap hLscale hAw hJtest hctest
    hXscale hXY hXL hRτ hWbudget hcapW hsmall hDr hDa hxyD hwidth hk₁ hk₂ hratio hParentScale hChildScale
    hKratio hcount hdegree₁ hdegree₂ hA₁ hA₂ hCapCost hPow hChild hDpos hZ hsep hgnom hLead hBres hAres hTAp hTBp
  let R := (2:ℝ)^N
  let P := (p.1*p.2.1)⁻¹
  have hR : 1<R := by dsimp [R]; exact one_lt_pow₀ (by norm_num) (Nat.ne_zero_of_lt hN)
  have hP:0<P := inv_pos.mpr (mul_pos hp₁ hp₂)
  obtain ⟨s,A₁',A₂',hScale',hA₁',hA₂',hAdjust⟩ :=
    actualLiteralOuter_nonunit_model_scale (n+2) hR hP hchildScale hParentScale hA₁ hA₂
  have hCap' : CB*R^s*childScale*(16/cap+1)^(2*(n+2))≤R^KpowB := by
    rw [show CB*R^s*childScale=CB*(R^s*childScale) by ring,hScale']
    exact hCapCost
  have H := actualLiteralOuter_high_AB_exact n j JB Ncap ε d₀ Cinv Cgeom MB εB CB Ccap hε
    pole T S η L hη hηc hpole ho hL hsupp Md w₀ Φ Ψ D Ptest K Rloc O hSphere hphys HA HB
    p hp hp₁ hpε hpB hp₂ hgeom ctx₁ ctx₂ hbasis horigin hcube c i hc hc4 hq₁ hq₂ leaves₁ leaves₂
    K₁ K₂ hK₁ hK₂ hAE₁ hAE₂ hsource₁ hsource₂ hΦ₁ hΦ₂ hM₁ hM₂ hmass₁ hmass₂ m₁ m₂ hm₁ hm₂
    W qinv δ Kpow Loss TA amp₁ amp₂ hW ha hb hq0 hq1 τ cap σ Xscale Yscale Lscale aperture Aw Jtest ctest
    threshold₁ threshold₂ k₁ k₂ I₁ I₂ s A₁' A₂' bcost₁ bcost₂ lossC lossD Hchild childScale KpowB TB Kmass
    hHchild hchildScale hKmass hμ hν hXS hYS hpoint₁ hpoint₂ hqcontract hcontract hbudget hWpow hLoss hj₁ hj₂
    hOut₁ hOut₂ hGood₁ hGood₂ hPos₁ hPos₂ hτ hcap hcap₁ hσ hY hap hLscale hAw hJtest hctest hXscale hXY hXL hRτ
    hWbudget hcapW hsmall hDr hDa hxyD hwidth hk₁ hk₂ hratio hScale' hChildScale hKratio hcount hdegree₁ hdegree₂
    hA₁' hA₂' hCap' hPow hChild
  dsimp only at H
  let F := actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne'
  let G := actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne'
  let μ := shellModelMeasure (ctx₁.measure.map F.symm) (F.symm '' K₁) (ctx₁.mass 0)
  let ν := shellModelMeasure (ctx₂.measure.map G.symm) (G.symm '' K₂) (ctx₂.mass 0)
  let DD := fun z=>D (shellCellFrame p z)
  let aa₁ := fun z:E×E=>m₁ (F z.1)*(actualOuterPhysicalEndpointMask N ctx₁.basis ctx₁.origin ctx₁.cube
    ctx₁.profile ctx₁.q c i ctx₁.tests ctx₁.pole (F z.1,z.2):ℂ)
  let aa₂ := fun z:E×E=>m₂ (G z.1)*(actualOuterPhysicalEndpointMask N ctx₂.basis ctx₂.origin ctx₂.cube
    ctx₂.profile ctx₂.q c i ctx₂.tests ctx₂.pole (G z.1,z.2):ℂ)
  let AA := fun z=>aa₁ (z.1,w₀ (shellCellFrame p z))*star (aa₂ (z.2,w₀ (shellCellFrame p z)))
  let F₀ := ∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate μ ν DD AA (n+1) 1 r‖ₑ^2
  let Bexp := -A₁-A₂+min bcost₁ bcost₂+lossC+lossD
  let Berr := Kmass^2*((4*Aw*(aperture⁻¹+5))^JB*R^(-TB))
  let Aerr := ((Cinv*d₀^(-((n+1):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2*R^(-TA)
  have hCoeff : R^(-(A₁'+A₂')+min bcost₁ bcost₂+lossC+lossD)=P^(-(((n+1)+1:ℕ):ℝ))*R^Bexp := by
    rw [show -(A₁'+A₂')+min bcost₁ bcost₂+lossC+lossD= -A₁'-A₂'+(min bcost₁ bcost₂+lossC+lossD) by ring,hAdjust]
    dsimp [Bexp]
    congr 2 <;> ring
  have hE := shellPhysicalTargetEnergy_parent_scale μ ν DD AA (n+1) (R:=R) hP hDpos
  have hPaid : ENNReal.ofReal (P^(-((n+1:ℕ):ℝ)-1))*F₀≤
      actualHighALeadingCharge (n+1) (Fintype.card (ShellWordTag S (j+1)))
        (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
        (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (amp₁*amp₂)) *
      ENNReal.ofReal (P^(-(((n+1)+1:ℕ):ℝ))*R^Bexp*Hchild+Berr)+ENNReal.ofReal (2*Aerr) := by
    rw [←hE,←hCoeff]
    simpa only [P,inv_inv,R,μ,ν,DD,AA,aa₁,aa₂,F₀,Berr,Aerr,mul_assoc] using H
  exact actualLiteralOuter_AB_nonunit_paid (n+1) (Fintype.card (ShellWordTag S (j+1)))
    (separationMeasure (V:=ShellPairSpace E) univ) (ENNReal.ofReal Cgeom)
    (shellGnomonicEnergyCost (Module.finrank ℝ E) Md) (ENNReal.ofReal (amp₁*amp₂)) hsep ENNReal.ofReal_ne_top hgnom ENNReal.ofReal_ne_top
    hR.le hP hσ hZ hHchild (by positivity) (by positivity) hLead
    hBres hAres hTAp hTBp F₀ hPaid
end
end Falconer
