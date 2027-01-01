import Falconer.ActualBCanonicalParentModelEnergy
import Falconer.ActualBOriginalChildTransport
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal BigOperators ComplexConjugate
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 4000000 in
/-- Named high/direct actual B estimate on the original fixed-class half-open
grid. The auxiliary cap masks, full-grid subset test, both exact
lattices, centers, cells and label/parent groups are constructed
inside the theorem. Only the numerical inequalities, genuine full
anchor certification of the symbols, and child induction energy
are inputs. -/
theorem actualB_canonical_named_high_direct (n J : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hflat : ∀ p : E×E, (0,p)∈U → Ψ (0,p)=⟪p.2,radialNormalize p.1⟫_ℝ)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w:E, ‖w‖=1 → ∀ x∈S,(e,(w,x))∈U)
    (hinv : ∀ e p w z, (e,(p,z))∈U → (e,(w,z))∈U → radialNormalize p=radialNormalize w →
      Ψ (e,(p,z))=Ψ (e,(w,z)))
    {r : ℝ} (hr : 0<r) (hcollar : Icc (-r) r ×ˢ (sphere (0:E) 1 ×ˢ S)⊆U) :
    ∃ M≥(0:ℝ), ∃ ε>0, ∃ C≥(0:ℝ), ∃ Ccap≥(1:ℝ), ∀ e∈I, 0<e → |e|<ε →
      ∀ (basis : OrthonormalBasis (Fin (n+2)) ℝ E) (o : E) (cube : FrostmanCube (n+2))
      (N a p g₁ g₂ level : ℕ) (ha₁ : a≤g₁) (ha₂ : a≤g₂) (hg₁ : g₁≤p) (hg₂ : g₂≤p) (hpN : p≤N)
      (leaves₁ leaves₂ : Finset (FrostmanCube.GridLeaf (n+2) N))
      (parent₁ parent₂ : List (Fin (n+2)→Bool)) (hlen₁ : parent₁.length=a) (hlen₂ : parent₂.length=a)
      (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (F G : E≃ᵐ E) (X₀ Y₀ : Set E) (hX₀ : MeasurableSet X₀) (hY₀ : MeasurableSet Y₀)
      (hXS : ∀ x∈X₀,F x∈S) (hYS : ∀ y∈Y₀,G y∈S),
      (∀ x∈X₀, nearShellCoordinates basis o (e • F x)∈cube.gridLeafUnion leaves₁ ∧
        e • F x∈suffixPhysicalCube basis o (cube.descend parent₁)) →
      (∀ y∈Y₀, nearShellCoordinates basis o (e • G y)∈cube.gridLeafUnion leaves₂ ∧
        e • G y∈suffixPhysicalCube basis o (cube.descend parent₂)) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₁ p, e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₂ p, e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      ∀ (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ),
      Measurable Φ₁ → Measurable Φ₂ → Measurable b₁ → Measurable b₂ →
      (∀ w : DirectionSphere E,∀ x∈X₀, Φ₁ (w,x)=e*Ψ (e,(w,F x))) →
      (∀ w : DirectionSphere E,∀ y∈Y₀, Φ₂ (w,y)=e*Ψ (e,(w,G y))) →
      (∀ x, ContDiff ℝ ∞ (fun q => b₁ (x,q))) → (∀ x, ContDiff ℝ ∞ (fun q => b₂ (x,q))) →
      (∀ x (w:DirectionSphere E),‖b₁ (x,w)‖≤1) → (∀ x (w:DirectionSphere E),‖b₂ (x,w)‖≤1) →
      ∀ (τ δ W Freq R σ X Y Lscale aperture Aw Jtest c : ℝ) (threshold₁ threshold₂ k₁ k₂ : ℕ),
      let P := shellGraphNormalizedParent S F X₀
      let Q := shellGraphNormalizedParent S G Y₀
      let B := Real.sqrt ((n+2:ℕ):ℝ)*cube.side
      let hs := B/(2:ℝ)^p
      let hD := B/(2:ℝ)^a
      let rad₁ := B/(2:ℝ)^g₁
      let rad₂ := B/(2:ℝ)^g₂
      let width := directionTestWidth R σ Jtest (level+1:ℕ) p
      (∀ i : bCanonicalParentPrefixes leaves₁ a p parent₁, ∀ q : DirectionSphere E,
        ∀ x∈bCanonicalCell basis o cube e P i.val, b₁ (F.symm x,q)≠0 →
          q∈retainedPhysicalParallelGood Finset.univ Ψ e
            (fun j : bCanonicalOccupiedPrefixes leaves₁ p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val))
            (bCanonicalParentEmbedding leaves₁ a p parent₁ i) rad₁ (directionTestWidth R σ Jtest level p) (threshold₁:ℝ≥0∞)) →
      (∀ i : bCanonicalParentPrefixes leaves₂ a p parent₂, ∀ q : DirectionSphere E,
        ∀ y∈bCanonicalCell basis o cube e Q i.val, b₂ (G.symm y,q)≠0 →
          q∈retainedPhysicalParallelGood Finset.univ Ψ e
            (fun j : bCanonicalOccupiedPrefixes leaves₂ p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val))
            (bCanonicalParentEmbedding leaves₂ a p parent₂ i) rad₂ (directionTestWidth R σ Jtest level p) (threshold₂:ℝ≥0∞)) →
      0<μ.real X₀ → 0<ν.real Y₀ → 0<τ → 0<δ → δ≤1 → 1≤W → 0<Freq → 1≤R → 0≤σ →
      0<Y → 0<aperture → 0≤Lscale → 1≤Aw → 0<Jtest → 0<c →
      (R^σ)^10≤X → Y≤X*(R^σ)^2 → Lscale≤X*(R^σ)^2 → Freq*τ=X*(R^σ)^30 →
      W≤Aw*(1+rejectionSymbolBudget (R^σ) Lscale+(rejectionCapRadius (R^σ) Y aperture)⁻¹+Y/(R^σ)^30) →
      Ccap*δ⁻¹≤W → 4*c*(M*B)*R^(50*σ)≤R^(500*σ)/Jtest →
      M*(4*hs+hD*δ+hD*δ)≤τ/2 → M*(2*hs+hD*δ)≤τ/(2*((n+1:ℕ)+1)) →
      2*hs+hD≤W*τ → τ+τ+M*rad₁*δ≤width → τ+τ+M*rad₂*δ≤width →
      (cube.side/(2:ℝ)^p)⁻¹*(4*(2*τ))≤(k₁:ℝ) → (cube.side/(2:ℝ)^p)⁻¹*(4*(2*τ))≤(k₂:ℝ) →
      (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>b₁ (x,w)) q‖≤W^j) →
      (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>b₂ (x,w)) q‖≤W^j) →
      ∀ {M₁ M₂ m₁ m₂ Pparent Pchild : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
        (hPparent : 0<Pparent) (hPchild : 0<Pchild) {I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD H childScale K Tloss : ℝ},
      0≤H→0<childScale→(m₁*m₂)/(M₁*M₂)=R^(-I₁)*R^(-I₂) →
      R^dstep*childScale=(Freq/Pparent)^(n+2) → childScale=(Freq/Pchild)^(n+2) →
      ∀ Kmass:ℝ, 0≤Kmass → (μ.real X₀*ν.real Y₀)/(M₁*M₂)≤Kmass →
      (((bCanonicalParentPrefixes leaves₁ a p parent₁).card*(bCanonicalParentPrefixes leaves₂ a p parent₂).card:ℕ):ℝ)≤R^(I₁+I₂+lossC) →
      (((2^((n+2)*(g₁-a))*threshold₁)*(2*k₂+1)^(n+2):ℕ):ℝ)≤R^(bcost₁+lossD) →
      (((2^((n+2)*(g₂-a))*threshold₂)*(2*k₁+1)^(n+2):ℕ):ℝ)≤R^(bcost₂+lossD) →
      A₁=I₁-dstep/2 → A₂=I₂-dstep/2 →
      C*R^dstep*childScale*(16/δ+1)^(2*(n+2))≤R^K →
      K+Tloss≤(26*σ)*(J:ℝ) →
      (∀ i : bCanonicalParentPrefixes leaves₁ a p parent₁,∀ j : bCanonicalParentPrefixes leaves₂ a p parent₂,
        shellNamedH μ ν
          (shellGraphOriginalChild S F X₀ (bCanonicalCell basis o cube e P i.val))
          (shellGraphOriginalChild S G Y₀ (bCanonicalCell basis o cube e Q j.val))
          m₁ m₂ Φ₁ Φ₂ b₁ b₂ (n+2) Pchild Freq≤ENNReal.ofReal H) →
      shellNamedH μ ν X₀ Y₀ M₁ M₂ Φ₁ Φ₂ b₁ b₂ (n+2) Pparent Freq ≤
        ENNReal.ofReal (R^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*H+
          Kmass^2*((4*Aw*(aperture⁻¹+5))^J*R^(-Tloss))) := by
  classical
  obtain ⟨M,hM,ε,hε,C,hC,Ccap,hCcap,HB⟩ := actualB_canonical_parent_model_energy n J hU hΨ hflat hI hS hcI hcS hdom hinv hr hcollar
  refine ⟨M,hM,ε,hε,C,hC,Ccap,hCcap,?_⟩
  intro e he he0 heε basis o cube N a p g₁ g₂ level ha₁ ha₂ hg₁ hg₂ hpN leaves₁ leaves₂ parent₁ parent₂ hlen₁ hlen₂ μ ν instμ instν F G X₀ Y₀ hX₀ hY₀ hXS hYS hPsource hQsource hpoint₁ hpoint₂ Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hPhase₁ hPhase₂ hsm₁ hsm₂ hB₁ hB₂ τ δ W Freq R σ X Y Lscale aperture Aw Jtest c threshold₁ threshold₂ k₁ k₂
  dsimp only
  intro htest₁ htest₂ hμ hν hτ hδ hδ₁ hW hFreq hR hσ hY hap hL hAw hJtest hc hX hXY hXL hFreqτ hWbudget hcapW hsmall hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂ hj₁ hj₂ M₁ M₂ m₁ m₂ Pparent Pchild hM₁ hM₂ hm₁ hm₂ hPparent hPchild I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD H childScale K Tloss hH hchildScale hratio hParentScale hChildScale Kmass hKmass hKrat hcount hdegree₁ hdegree₂ hA₁ hA₂ hCap hPow hChild
  let μS := shellGraphCellMeasure S F μ X₀
  let νS := shellGraphCellMeasure S G ν Y₀
  letI : IsFiniteMeasure μS := shellGraphCellMeasure_finite S hS.measurableSet F μ X₀
  letI : IsFiniteMeasure νS := shellGraphCellMeasure_finite S hS.measurableSet G ν Y₀
  let P := shellGraphNormalizedParent S F X₀
  let Q := shellGraphNormalizedParent S G Y₀
  let bG₁ : E→S→ℂ := fun q x=>b₁ (F.symm x,q)
  let bG₂ : E→S→ℂ := fun q x=>b₂ (G.symm x,q)
  have hP : MeasurableSet P := shellGraphNormalizedParent_measurable F hX₀
  have hQ : MeasurableSet Q := shellGraphNormalizedParent_measurable G hY₀
  have hPsource' (x:S) (hx:x∈P) : nearShellCoordinates basis o (e • (x:E))∈cube.gridLeafUnion leaves₁ ∧
      e • (x:E)∈suffixPhysicalCube basis o (cube.descend parent₁) := by
    have HH := hPsource (F.symm x) hx
    rwa [F.apply_symm_apply] at HH
  have hQsource' (y:S) (hy:y∈Q) : nearShellCoordinates basis o (e • (y:E))∈cube.gridLeafUnion leaves₂ ∧
      e • (y:E)∈suffixPhysicalCube basis o (cube.descend parent₂) := by
    have HH := hQsource (G.symm y) hy
    rwa [G.apply_symm_apply] at HH
  have hmass₁ : μS.real P=μ.real X₀ := shellGraphCellMeasure_parent_mass hS.measurableSet F μ hX₀ hXS
  have hmass₂ : νS.real Q=ν.real Y₀ := shellGraphCellMeasure_parent_mass hS.measurableSet G ν hY₀ hYS
  have hmeas₁ : Measurable (fun z:E×S=>bG₁ z.1 z.2) := hb₁.comp
    ((F.symm.measurable.comp (measurable_subtype_coe.comp measurable_snd)).prodMk measurable_fst)
  have hmeas₂ : Measurable (fun z:E×S=>bG₂ z.1 z.2) := hb₂.comp
    ((G.symm.measurable.comp (measurable_subtype_coe.comp measurable_snd)).prodMk measurable_fst)
  have hhDom (w:E) (hw:w∈sphere (0:E) 1) (x:E) (hx:x∈S) : (e,(w,x))∈U :=
    hdom e he w (mem_sphere_zero_iff_norm.mp hw) x hx
  have hChild' (i : bCanonicalParentPrefixes leaves₁ a p parent₁)
      (j : bCanonicalParentPrefixes leaves₂ a p parent₂) :
      childScale*(∫ z,‖actualGraphChild Ψ e Freq
        (μS.restrict (bCanonicalCell basis o cube e P i.val))
        (νS.restrict (bCanonicalCell basis o cube e Q j.val))
        (fun q=>bG₁ q) (fun q=>bG₂ q) z/((m₁*m₂:ℝ):ℂ)‖^2
        ∂actualGraphParameterMeasure (((volume:Measure E).toSphere).prod ((volume:Measure E).toSphere)))≤H := by
    have HH := hChild i j
    rw [shellNamedH_original_graph_child_real hS.measurableSet F G μ ν X₀ Y₀ hX₀ hY₀ hXS hYS _ _
      (bCanonicalCell_measurable basis o cube e P hP _) (bCanonicalCell_measurable basis o cube e Q hQ _)
      hU hΨ e m₁ m₂ hhDom Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hPhase₁ hPhase₂ hB₁ hB₂
      (n+2) hFreq hPchild,←hChildScale] at HH
    exact (ENNReal.ofReal_le_ofReal_iff hH).mp HH
  have HB' := HB e he he0 heε basis o cube N a p g₁ g₂ level ha₁ ha₂ hg₁ hg₂ hpN leaves₁ leaves₂
    parent₁ parent₂ hlen₁ hlen₂ μS νS P Q hP hQ hPsource' hQsource' hpoint₁ hpoint₂ bG₁ bG₂
    (fun x=>hsm₁ _) (fun x=>hsm₂ _) hmeas₁ hmeas₂ τ δ W Freq R σ X Y Lscale aperture Aw Jtest c
    threshold₁ threshold₂ k₁ k₂ htest₁ htest₂ (by rwa [hmass₁]) (by rwa [hmass₂])
    hτ hδ hδ₁ hW hFreq hR hσ hY hap hL hAw hJtest hc hX hXY hXL hFreqτ hWbudget hcapW hsmall hDr hDa hxyD
    hwidth₁ hwidth₂ hk₁ hk₂ (fun x=>hj₁ _) (fun x=>hj₂ _)
    (Mmodel:=M₁*M₂) (mmodel:=m₁*m₂) (I₁:=I₁) (I₂:=I₂) (dstep:=dstep) (A₁:=A₁) (A₂:=A₂)
    (bcost₁:=bcost₁) (bcost₂:=bcost₂) (lossC:=lossC) (lossD:=lossD) (H:=H)
    (childScale:=childScale) (K:=K) (Tloss:=Tloss)
    (mul_pos hM₁ hM₂) (mul_pos hm₁ hm₂) hH hchildScale hratio Kmass hKmass (by rwa [hmass₁,hmass₂])
    hcount hdegree₁ hdegree₂ hA₁ hA₂ hCap hPow hChild'
  rw [show μS.restrict P=μS from shellGraphCellMeasure_parent_restrict hS.measurableSet F μ hX₀ hXS,
    show νS.restrict Q=νS from shellGraphCellMeasure_parent_restrict hS.measurableSet G ν hY₀ hYS,hParentScale] at HB'
  rw [shellNamedH_eq_actualGraph_real hS.measurableSet F G μ ν X₀ Y₀ hX₀ hY₀ hXS hYS
    hU hΨ e M₁ M₂ hhDom Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hPhase₁ hPhase₂ hB₁ hB₂
    (n+2) hFreq hPparent]
  exact ENNReal.ofReal_le_ofReal HB'
end
end Falconer
