import Falconer.ActualIntrinsicNamedABRules
import Falconer.ActualShellAtoGraph
open Set Metric MeasureTheory Filter ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators ENNReal Topology Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
set_option maxHeartbeats 4000000 in
/-- Apply the two exact common-phase rules returned by intrinsic A+B
to the genuine original high-frequency parent and original child
named H bounds, without assuming a separate parent named H. -/
theorem ActualNamedAHighRule.high_of_B (n j JB : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [Nontrivial E] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (ε d₀ Cinv Cgeom MB εB CB Ccap : ℝ) (hε : 0<ε)
    (N : ℕ) (e : Fin N→E) (T : Fin N→EuclideanSpace ℝ (Fin (n+1))→ₗᵢ[ℝ] E)
    (S : Fin N→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin (n+1)))))
    (η : Fin N→E→ℝ) (L : Fin N→(ℝ×EuclideanSpace ℝ (Fin (n+1)))≃L[ℝ] E)
    (Md : ℝ) (w₀ : FixedFrameMorseParameter E→E) (Φ : ℝ→E×E→ℝ) (Ψ : ℝ×(E×E)→ℝ)
    (D : FixedFrameMorseParameter E→ℝ)
    (Ptest : Set (ℝ×ℝ×E×E)) (K : Set (FixedFrameSegment E)) (Rloc : ℝ)
    (O : Set E) (hSphere : ∀ w:E,‖w‖=1→w∈O)
    (hphys : ∀ a∈Ioo 0 ε,Measurable (Φ a) ∧
      ∃ Φraw : E×E→ℝ, EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
        (∀ w x,w∈O→x∈ball (0:E) (9*(a/80))→Φraw (w,x)=a*Ψ (a,(w,a⁻¹ • x))))
    (HA : ActualNamedAHighRule (n+1) j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ D Ptest K Rloc)
    (HB : ActualBRuleOnACollar n JB Ψ ε MB εB CB Ccap) :
    ∀ p∈Ptest, 0<p.1 → p.1≤ε/2 → p.1<εB → ∀ hp₂ : 0<p.2.1,
        (∀ u∈closedBall (0:E) Rloc, ∀ v∈closedBall (0:E) Rloc, (shellCellFrame p (u,v)).2∈K) →
      ∀ (ρ κ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure κ]
        (X Y : Set E) {M₁ M₂ : ℝ}, 0<M₁ → 0<M₂ →
      let μ := shellModelMeasure ρ X M₁
      let ν := shellModelMeasure κ Y M₂
      (∀ᵐ u ∂μ, u∈closedBall (0:E) Rloc) → (∀ᵐ v ∂ν, v∈closedBall (0:E) Rloc) →
      ∀ (a₁ a₂ : E×E→ℂ), Measurable a₁ → Measurable a₂ →
      (∀ x, ContDiff ℝ ∞ (fun w => a₁ (x,w))) → (∀ x, ContDiff ℝ ∞ (fun w => a₂ (x,w))) →
      ∀ {R W a b Qscale q δ Kpow Loss Tloss : ℝ},
      0<R → 1≤W → 0≤a → 0≤b → 1≤Qscale → 0≤q → q≤1 → q≤Qscale^(-δ) →
      W^2/((R/2)*(p.1*p.2.1)*d₀)≤q →
      Kpow+(Loss+Tloss)/2≤δ*(j+1:ℕ) → W^((n+1)+2)≤Qscale^Kpow →
      (p.1*p.2.1)*(volume.restrict (Icc (R/2) (2*R))).real univ*((μ.real univ)*(ν.real univ))^2≤Qscale^Loss →
      (∀ x w, ‖w‖=1 → ∀ k≤4*(j+1)+((n+1)+1), ‖iteratedFDeriv ℝ k (fun v => a₁ (x,v)) w‖≤a*W^k) →
      (∀ x w, ‖w‖=1 → ∀ k≤4*(j+1)+((n+1)+1), ‖iteratedFDeriv ℝ k (fun v => a₂ (x,v)) w‖≤b*W^k) →
      ∀ {A B : ℝ}, 0<A → 0<B →
      ∀ (basis : OrthonormalBasis (Fin (n+2)) ℝ E) (o : E) (cube : FrostmanCube (n+2))
      (Nleaf aDepth pDepth g₁ g₂ level : ℕ) (ha₁ : aDepth≤g₁) (ha₂ : aDepth≤g₂)
      (hg₁ : g₁≤pDepth) (hg₂ : g₂≤pDepth) (hpN : pDepth≤Nleaf)
      (leaves₁ leaves₂ : Finset (FrostmanCube.GridLeaf (n+2) Nleaf))
      (parent₁ parent₂ : List (Fin (n+2)→Bool)) (hlen₁ : parent₁.length=aDepth) (hlen₂ : parent₂.length=aDepth),
      let F := shellGraphLeftCoord p hp₂.ne'
      let G := shellGraphRightCoord p hp₂.ne'
      let Z := closedBall (0:E) (1/10)
      let P₀ := shellGraphNormalizedParent Z F X
      let Q₀ := shellGraphNormalizedParent Z G Y
      let Bdiam := Real.sqrt ((n+2:ℕ):ℝ)*cube.side
      let hs := Bdiam/(2:ℝ)^pDepth
      let hD := Bdiam/(2:ℝ)^aDepth
      let rad₁ := Bdiam/(2:ℝ)^g₁
      let rad₂ := Bdiam/(2:ℝ)^g₂
      MeasurableSet X → MeasurableSet Y →
      (∀ x∈X,F x∈Z) → (∀ y∈Y,G y∈Z) →
      (∀ x∈X, nearShellCoordinates basis o (p.1 • F x)∈cube.gridLeafUnion leaves₁ ∧
        p.1 • F x∈suffixPhysicalCube basis o (cube.descend parent₁)) →
      (∀ y∈Y, nearShellCoordinates basis o (p.1 • G y)∈cube.gridLeafUnion leaves₂ ∧
        p.1 • G y∈suffixPhysicalCube basis o (cube.descend parent₂)) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₁ pDepth, p.1⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈Z) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₂ pDepth, p.1⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈Z) →
      ∀ (τ cap R₀ σ Xscale Yscale Lscale aperture Aw Jtest c : ℝ) (threshold₁ threshold₂ k₁ k₂ : ℕ),
      let width := directionTestWidth R₀ σ Jtest (level+1:ℕ) pDepth
      let phase₁ := fun z : E×E => Φ p.1 (z.1,p.1 • (p.2.2.1+p.2.1 • z.2))
      let phase₂ := fun z : E×E => Φ p.1 (z.1,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2)))
      let sym₁ := fun (i : ShellWordTag S (j+1)) (ξ : ShellPairSpace E) z =>
        A⁻¹ • shellGraphCarrier shellEmbedLeft ξ
          (shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1)
            (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2].1 a₁ W) z
      let sym₂ := fun (i : ShellWordTag S (j+1)) (ξ : ShellPairSpace E) z =>
        B⁻¹ • shellGraphCarrier shellEmbedRight (-ξ)
          (shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1)
            (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2].2 a₂ W) z
      (∀ i ξ, Measurable (sym₁ i ξ) ∧ Measurable (sym₂ i ξ) ∧
        (∀ x,ContDiff ℝ ∞ (fun w=>sym₁ i ξ (x,w))) ∧
        (∀ x,ContDiff ℝ ∞ (fun w=>sym₂ i ξ (x,w))) ∧
        (∀ x (w:DirectionSphere E),‖sym₁ i ξ (x,w)‖≤1) ∧
        (∀ x (w:DirectionSphere E),‖sym₂ i ξ (x,w)‖≤1) ∧
        (∀ x q,‖q‖=1→∀ k≤JB,‖iteratedFDeriv ℝ k (fun w=>sym₁ i ξ (x,w)) q‖≤W^k) ∧
        (∀ x q,‖q‖=1→∀ k≤JB,‖iteratedFDeriv ℝ k (fun w=>sym₂ i ξ (x,w)) q‖≤W^k)) →
      (∀ i ξ (v : bCanonicalParentPrefixes leaves₁ aDepth pDepth parent₁) (q : DirectionSphere E),
        ∀ x∈bCanonicalCell basis o cube p.1 P₀ v.val, sym₁ i ξ (F.symm x,q)≠0 →
          q∈retainedPhysicalParallelGood Finset.univ Ψ p.1
            (fun k : bCanonicalOccupiedPrefixes leaves₁ pDepth => p.1⁻¹ • suffixPhysicalCentre basis o (cube.descend k.val))
            (bCanonicalParentEmbedding leaves₁ aDepth pDepth parent₁ v) rad₁
            (directionTestWidth R₀ σ Jtest level pDepth) (threshold₁:ℝ≥0∞)) →
      (∀ i ξ (v : bCanonicalParentPrefixes leaves₂ aDepth pDepth parent₂) (q : DirectionSphere E),
        ∀ y∈bCanonicalCell basis o cube p.1 Q₀ v.val, sym₂ i ξ (G.symm y,q)≠0 →
          q∈retainedPhysicalParallelGood Finset.univ Ψ p.1
            (fun k : bCanonicalOccupiedPrefixes leaves₂ pDepth => p.1⁻¹ • suffixPhysicalCentre basis o (cube.descend k.val))
            (bCanonicalParentEmbedding leaves₂ aDepth pDepth parent₂ v) rad₂
            (directionTestWidth R₀ σ Jtest level pDepth) (threshold₂:ℝ≥0∞)) →
      0<ρ.real X → 0<κ.real Y → 0<τ → 0<cap → cap≤1 → 1≤R₀ → 0≤σ →
      0<Yscale → 0<aperture → 0≤Lscale → 1≤Aw → 0<Jtest → 0<c →
      (R₀^σ)^10≤Xscale → Yscale≤Xscale*(R₀^σ)^2 → Lscale≤Xscale*(R₀^σ)^2 → R*τ=Xscale*(R₀^σ)^30 →
      W≤Aw*(1+rejectionSymbolBudget (R₀^σ) Lscale+(rejectionCapRadius (R₀^σ) Yscale aperture)⁻¹+Yscale/(R₀^σ)^30) →
      Ccap*cap⁻¹≤W → 4*c*(MB*Bdiam)*R₀^(50*σ)≤R₀^(500*σ)/Jtest →
      MB*(4*hs+hD*cap+hD*cap)≤τ/2 → MB*(2*hs+hD*cap)≤τ/(2*((n+1:ℕ)+1)) →
      2*hs+hD≤W*τ → τ+τ+MB*rad₁*cap≤width → τ+τ+MB*rad₂*cap≤width →
      (cube.side/(2:ℝ)^pDepth)⁻¹*(4*(2*τ))≤(k₁:ℝ) → (cube.side/(2:ℝ)^pDepth)⁻¹*(4*(2*τ))≤(k₂:ℝ) →
      ∀ {m₁ m₂ Pchild : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hPchild : 0<Pchild)
      {I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD Hchild childScale KpowB TlossB : ℝ},
      0≤Hchild→0<childScale→(m₁*m₂)/(M₁*M₂)=R₀^(-I₁)*R₀^(-I₂) →
      R₀^dstep*childScale=(R/((p.1*p.2.1)⁻¹))^(n+2) → childScale=(R/Pchild)^(n+2) →
      ∀ Kmass:ℝ, 0≤Kmass → (ρ.real X*κ.real Y)/(M₁*M₂)≤Kmass →
      (((bCanonicalParentPrefixes leaves₁ aDepth pDepth parent₁).card*(bCanonicalParentPrefixes leaves₂ aDepth pDepth parent₂).card:ℕ):ℝ)≤R₀^(I₁+I₂+lossC) →
      (((2^((n+2)*(g₁-aDepth))*threshold₁)*(2*k₂+1)^(n+2):ℕ):ℝ)≤R₀^(bcost₁+lossD) →
      (((2^((n+2)*(g₂-aDepth))*threshold₂)*(2*k₁+1)^(n+2):ℕ):ℝ)≤R₀^(bcost₂+lossD) →
      A₁=I₁-dstep/2 → A₂=I₂-dstep/2 →
      CB*R₀^dstep*childScale*(16/cap+1)^(2*(n+2))≤R₀^KpowB →
      KpowB+TlossB≤(26*σ)*(JB:ℝ) →
      (∀ i ξ (u : bCanonicalParentPrefixes leaves₁ aDepth pDepth parent₁) (v : bCanonicalParentPrefixes leaves₂ aDepth pDepth parent₂),
        shellNamedH ρ κ
          (shellGraphOriginalChild Z F X (bCanonicalCell basis o cube p.1 P₀ u.val))
          (shellGraphOriginalChild Z G Y (bCanonicalCell basis o cube p.1 Q₀ v.val))
          m₁ m₂ phase₁ phase₂ (sym₁ i ξ) (sym₂ i ξ) (n+2) Pchild R≤ENNReal.ofReal Hchild) →
      let Cnamed := ENNReal.ofReal (R₀^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*Hchild+
          Kmass^2*((4*Aw*(aperture⁻¹+5))^JB*R₀^(-TlossB)))
      let P := (p.1*p.2.1)⁻¹
      let amp := (2:ℝ)^(4*(j+1)+((n+1)+1))*a*b
      let sym := fun x : E×E => a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))
      ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (R/2) (2*R),
        ‖shellPhysicalTargetAggregate μ ν (fun x => D (shellCellFrame p x)) sym (n+1) P r‖ₑ^2) ≤
        2*(ENNReal.ofReal ((2:ℝ)^(n+1))*
          (2*((Fintype.card (ShellWordTag S (j+1)):ℝ≥0∞)^2*
            ((separationMeasure (V:=ShellPairSpace E) univ)^2*((ENNReal.ofReal Cgeom)^2*((shellGnomonicEnergyCost (Module.finrank ℝ E) Md)^2*((ENNReal.ofReal (A*B))^2*Cnamed))))))+
          ENNReal.ofReal (((Cinv*d₀^(-((n+1):ℝ)/2))*amp)^2*Qscale^(-Tloss))) := by
  classical
  unfold ActualNamedAHighRule at HA
  unfold ActualBRuleOnACollar at HB
  let Z := closedBall (0:E) (1/10)
  dsimp only
  intro p hpTest hp₁ hpε hpB hp₂ hKp ρ κ instρ instκ X Y M₁ M₂ hM₁ hM₂
    hμ hν a₁ a₂ ha₁ ha₂ hs₁ hs₂ R W a b Qscale q δ Kpow Loss Tloss hR hW ha hb hQ hq hq₁ hqcontract
    hcontract hbudget hWpow hLoss hj₁ hj₂ A B hA hB
    basis o cube Nleaf aDepth pDepth g₁ g₂ level haG₁ haG₂ hg₁ hg₂ hpN leaves₁ leaves₂ parent₁ parent₂ hlen₁ hlen₂
    hX hY hXS hYS hPsource hQsource hpoint₁ hpoint₂ τ cap R₀ σ Xscale Yscale Lscale aperture Aw Jtest c threshold₁ threshold₂ k₁ k₂
    hSymbols hTest₁ hTest₂ hmass₁ hmass₂ hτ hcap hcap₁ hR₀ hσ hYscale hap hLscale hAw hJtest hc hXscale hXY hXL hRτ
    hWbudget hcapW hsmall hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂
    m₁ m₂ Pchild hm₁ hm₂ hPchild I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD Hchild childScale KpowB TlossB
    hHchild hchildScale hratio hParentScale hChildScale Kmass hKmass hKrat hcount hdegree₁ hdegree₂ hA₁ hA₂ hCapCost hPow hChild
  let F := shellGraphLeftCoord p hp₂.ne'
  let G := shellGraphRightCoord p hp₂.ne'
  let phase₁ := fun z : E×E => Φ p.1 (z.1,p.1 • (p.2.2.1+p.2.1 • z.2))
  let phase₂ := fun z : E×E => Φ p.1 (z.1,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2)))
  let sym₁ := fun (i : ShellWordTag S (j+1)) (ξ : ShellPairSpace E) z =>
    A⁻¹ • shellGraphCarrier shellEmbedLeft ξ
      (shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1)
        (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2].1 a₁ W) z
  let sym₂ := fun (i : ShellWordTag S (j+1)) (ξ : ShellPairSpace E) z =>
    B⁻¹ • shellGraphCarrier shellEmbedRight (-ξ)
      (shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1)
        (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2].2 a₂ W) z
  have hpε' : p.1∈Ioo 0 ε := ⟨hp₁,by linarith only [hpε,hε]⟩
  obtain ⟨hΦ,Φraw,hEq,hRaw⟩ := hphys p.1 hpε'
  have hφ₁ : phase₁=fun z=>Φ p.1 (z.1,p.1 • F z.2) := by
    funext z
    rw [shellGraphLeftCoord_apply]
  have hφ₂ : phase₂=fun z=>Φ p.1 (z.1,p.1 • G z.2) := by
    funext z
    rw [shellGraphRightCoord_apply]
  have hφ₁M : Measurable phase₁ := by
    rw [hφ₁]
    exact hΦ.comp (measurable_fst.prodMk (measurable_const.smul (F.measurable.comp measurable_snd)))
  have hφ₂M : Measurable phase₂ := by
    rw [hφ₂]
    exact hΦ.comp (measurable_fst.prodMk (measurable_const.smul (G.measurable.comp measurable_snd)))
  have hPhysical (x:E) (hx:x∈Z) : p.1 • x∈ball (0:E) (9*(p.1/80)) := by
    have hx' : ‖x‖≤1/10 := by simpa [Z,mem_closedBall,dist_zero_right] using hx
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp₁]
    nlinarith only [mul_le_mul_of_nonneg_left hx' hp₁.le,hp₁]
  have hphase (w:DirectionSphere E) (x:E) (hx:x∈Z) :
      Φ p.1 (w,p.1 • x)=p.1*Ψ (p.1,(w,x)) := by
    have hw : (w:E)∈O := hSphere w (mem_sphere_zero_iff_norm.mp w.property)
    rw [hEq ⟨hw,hPhysical x hx⟩,hRaw _ _ hw (hPhysical x hx),smul_smul,inv_mul_cancel₀ hp₁.ne',one_smul]
  have hphase₁ (w:DirectionSphere E) (x:E) (hx:x∈X) : phase₁ (w,x)=p.1*Ψ (p.1,(w,F x)) := by
    rw [hφ₁]
    exact hphase w (F x) (hXS x hx)
  have hphase₂ (w:DirectionSphere E) (x:E) (hx:x∈Y) : phase₂ (w,x)=p.1*Ψ (p.1,(w,G x)) := by
    rw [hφ₂]
    exact hphase w (G x) (hYS x hx)
  let Pscale := (p.1*p.2.1)⁻¹
  have hPscale : 0<Pscale := by dsimp [Pscale]; positivity
  let Cnamed := ENNReal.ofReal (R₀^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*Hchild+
          Kmass^2*((4*Aw*(aperture⁻¹+5))^JB*R₀^(-TlossB)))
  have hNamed (i : ShellWordTag S (j+1)) (ξ : ShellPairSpace E) :
      shellNamedH ρ κ X Y M₁ M₂ phase₁ phase₂ (sym₁ i ξ) (sym₂ i ξ) (n+2) Pscale R≤Cnamed := by
    obtain ⟨hM₁',hM₂',hsm₁,hsm₂,hB₁,hB₂,hj₁',hj₂'⟩ := hSymbols i ξ
    exact HB p.1 hp₁ hpε hpB basis o cube Nleaf aDepth pDepth g₁ g₂ level
      haG₁ haG₂ hg₁ hg₂ hpN leaves₁ leaves₂ parent₁ parent₂ hlen₁ hlen₂ ρ κ F G X Y hX hY hXS hYS
      hPsource hQsource hpoint₁ hpoint₂ phase₁ phase₂ (sym₁ i ξ) (sym₂ i ξ) hφ₁M hφ₂M hM₁' hM₂'
      hphase₁ hphase₂ hsm₁ hsm₂ hB₁ hB₂ τ cap W R R₀ σ Xscale Yscale Lscale aperture Aw Jtest c
      threshold₁ threshold₂ k₁ k₂ (hTest₁ i ξ) (hTest₂ i ξ) hmass₁ hmass₂ hτ hcap hcap₁ hW hR hR₀ hσ hYscale hap hLscale hAw hJtest hc
      hXscale hXY hXL hRτ hWbudget hcapW hsmall hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂ hj₁' hj₂'
      (M₁:=M₁) (M₂:=M₂) (m₁:=m₁) (m₂:=m₂) (Pparent:=Pscale) (Pchild:=Pchild) hM₁ hM₂ hm₁ hm₂ hPscale hPchild
      (I₁:=I₁) (I₂:=I₂) (dstep:=dstep) (A₁:=A₁) (A₂:=A₂) (bcost₁:=bcost₁) (bcost₂:=bcost₂)
      (lossC:=lossC) (lossD:=lossD) (H:=Hchild) (childScale:=childScale) (K:=KpowB) (Tloss:=TlossB)
      hHchild hchildScale hratio hParentScale hChildScale Kmass hKmass hKrat hcount hdegree₁ hdegree₂ hA₁ hA₂ hCapCost hPow (hChild i ξ)
  simpa only [Nat.cast_add,Nat.cast_one] using HA p hpTest hp₁ hpε hp₂ hKp ρ κ X Y hM₁ hM₂ hμ hν a₁ a₂ ha₁ ha₂ hs₁ hs₂
    hR hW ha hb hQ hq hq₁ hqcontract hcontract hbudget hWpow hLoss hj₁ hj₂ hA hB Cnamed hNamed

end
end Falconer
