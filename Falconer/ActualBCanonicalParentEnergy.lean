import Falconer.ActualBNormalizedShellEnergy
import Falconer.ActualBOriginalSideGrid
import Falconer.ActualBCanonicalGridAssembly
import Falconer.ActualBCanonicalOccupied
import Falconer.ActualBCapPairs
import Falconer.ActualGraphChildSplitBounded

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal BigOperators ComplexConjugate
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 8000000 in
/-- Actual B graph estimate on the original fixed-class half-open
grid. The auxiliary cap masks, full-grid subset test, both exact
lattices, centers, cells and label/parent groups are constructed
inside the theorem. Only the numerical inequalities, genuine full
anchor certification of the symbols, and child induction energy
are inputs. -/
theorem actualB_canonical_parent_energy (n J : ℕ)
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
      (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (P Q : Set S) (hP : MeasurableSet P) (hQ : MeasurableSet Q),
      (∀ x∈P, nearShellCoordinates basis o (e • (x:E))∈cube.gridLeafUnion leaves₁ ∧
        e • (x:E)∈suffixPhysicalCube basis o (cube.descend parent₁)) →
      (∀ y∈Q, nearShellCoordinates basis o (e • (y:E))∈cube.gridLeafUnion leaves₂ ∧
        e • (y:E)∈suffixPhysicalCube basis o (cube.descend parent₂)) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₁ p, e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₂ p, e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      ∀ (b₁ b₂ : E→S→ℂ),
      (∀ x, ContDiff ℝ ∞ (fun q => b₁ q x)) → (∀ x, ContDiff ℝ ∞ (fun q => b₂ q x)) →
      Measurable (fun z : E×S => b₁ z.1 z.2) → Measurable (fun z : E×S => b₂ z.1 z.2) →
      ∀ (τ δ W Freq R σ X Y Lscale aperture Aw Jtest c : ℝ) (threshold₁ threshold₂ k₁ k₂ : ℕ),
      let B := Real.sqrt ((n+2:ℕ):ℝ)*cube.side
      let hs := B/(2:ℝ)^p
      let hD := B/(2:ℝ)^a
      let rad₁ := B/(2:ℝ)^g₁
      let rad₂ := B/(2:ℝ)^g₂
      let width := directionTestWidth R σ Jtest (level+1:ℕ) p
      (∀ i : bCanonicalParentPrefixes leaves₁ a p parent₁, ∀ q : DirectionSphere E,
        ∀ x∈bCanonicalCell basis o cube e P i.val, b₁ q x≠0 →
          q∈retainedPhysicalParallelGood Finset.univ Ψ e
            (fun j : bCanonicalOccupiedPrefixes leaves₁ p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val))
            (bCanonicalParentEmbedding leaves₁ a p parent₁ i) rad₁ (directionTestWidth R σ Jtest level p) (threshold₁:ℝ≥0∞)) →
      (∀ i : bCanonicalParentPrefixes leaves₂ a p parent₂, ∀ q : DirectionSphere E,
        ∀ y∈bCanonicalCell basis o cube e Q i.val, b₂ q y≠0 →
          q∈retainedPhysicalParallelGood Finset.univ Ψ e
            (fun j : bCanonicalOccupiedPrefixes leaves₂ p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val))
            (bCanonicalParentEmbedding leaves₂ a p parent₂ i) rad₂ (directionTestWidth R σ Jtest level p) (threshold₂:ℝ≥0∞)) →
      0<μ.real P → 0<ν.real Q → 0<τ → 0<δ → δ≤1 → 1≤W → 0<Freq → 1≤R → 0≤σ →
      0<Y → 0<aperture → 0≤Lscale → 1≤Aw → 0<Jtest → 0<c →
      (R^σ)^10≤X → Y≤X*(R^σ)^2 → Lscale≤X*(R^σ)^2 → Freq*τ=X*(R^σ)^30 →
      W≤Aw*(1+rejectionSymbolBudget (R^σ) Lscale+(rejectionCapRadius (R^σ) Y aperture)⁻¹+Y/(R^σ)^30) →
      Ccap*δ⁻¹≤W → 4*c*(M*B)*R^(50*σ)≤R^(500*σ)/Jtest →
      M*(4*hs+hD*δ+hD*δ)≤τ/2 → M*(2*hs+hD*δ)≤τ/(2*((n+1:ℕ)+1)) →
      2*hs+hD≤W*τ → τ+τ+M*rad₁*δ≤width → τ+τ+M*rad₂*δ≤width →
      (cube.side/(2:ℝ)^p)⁻¹*(4*(2*τ))≤(k₁:ℝ) → (cube.side/(2:ℝ)^p)⁻¹*(4*(2*τ))≤(k₂:ℝ) →
      (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>b₁ w x) q‖≤W^j) →
      (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>b₂ w x) q‖≤W^j) →
      ∀ {m : ℝ} (hm : 0 < m) {I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD H childScale K Tloss : ℝ},
      0≤H→0<childScale→m/(μ.real P*ν.real Q)=R^(-I₁)*R^(-I₂) →
      (((bCanonicalParentPrefixes leaves₁ a p parent₁).card*(bCanonicalParentPrefixes leaves₂ a p parent₂).card:ℕ):ℝ)≤R^(I₁+I₂+lossC) →
      (((2^((n+2)*(g₁-a))*threshold₁)*(2*k₂+1)^(n+2):ℕ):ℝ)≤R^(bcost₁+lossD) →
      (((2^((n+2)*(g₂-a))*threshold₂)*(2*k₁+1)^(n+2):ℕ):ℝ)≤R^(bcost₂+lossD) →
      A₁=I₁-dstep/2 → A₂=I₂-dstep/2 →
      C*R^dstep*childScale*(16/δ+1)^(2*(n+2))≤R^K →
      K+Tloss≤(26*σ)*(J:ℝ) →
      let α := (volume : Measure E).toSphere
      let ρ := actualGraphParameterMeasure (α.prod α)
      (∀ i : bCanonicalParentPrefixes leaves₁ a p parent₁,∀ j : bCanonicalParentPrefixes leaves₂ a p parent₂,
        childScale*(∫ z, ‖actualGraphChild Ψ e Freq
          (μ.restrict (bCanonicalCell basis o cube e P i.val))
          (ν.restrict (bCanonicalCell basis o cube e Q j.val))
          (fun q=>b₁ q) (fun q=>b₂ q) z/(m:ℂ)‖^2 ∂ρ)≤H) →
      (R^dstep*childScale)*(∫ z, ‖actualGraphChild Ψ e Freq (μ.restrict P) (ν.restrict Q)
        (fun q=>b₁ q) (fun q=>b₂ q) z/((μ.real P*ν.real Q:ℝ):ℂ)‖^2 ∂ρ) ≤
        R^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*H+
          (4*Aw*(aperture⁻¹+5))^J*R^(-Tloss) := by
  classical
  let B₀ := stdOrthonormalBasis ℝ (RemoteAxisSpace n)
  obtain ⟨M₁,hM₁,ε,hε,C,hC,HB⟩ := actualB_normalized_shell_energy hU hΨ hflat B₀ hI hS hcI hcS hdom hinv hr hcollar J
  obtain ⟨M₂,hM₂,HA⟩ := exists_actualB_original_side_grid (d:=n+2) hU hΨ hI hS hcS
    (fun e he q hq => hdom e he q (mem_sphere_zero_iff_norm.mp hq))
  obtain ⟨Ccap,hCcap,Hcap⟩ := exists_actualB_cap_pairs (E:=E) n J
  let M := max M₁ M₂
  refine ⟨M,hM₁.trans (le_max_left _ _),ε,hε,C,hC,Ccap,hCcap,?_⟩
  intro e he he0 heε basis o cube N a p g₁ g₂ level ha₁ ha₂ hg₁ hg₂ hpN leaves₁ leaves₂ parent₁ parent₂ hlen₁ hlen₂ μ ν instμ instν P Q hP hQ hPsource hQsource hpoint₁ hpoint₂ b₁ b₂ hsm₁ hsm₂ hb₁ hb₂ τ δ W Freq R σ X Y Lscale aperture Aw Jtest c threshold₁ threshold₂ k₁ k₂
  dsimp only
  intro htest₁ htest₂ hμ hν hτ hδ hδ₁ hW hFreq hR hσ hY hap hL hAw hJtest hc hX hXY hXL hFreqτ hWbudget hcapW hsmall hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂ hj₁ hj₂ m hm I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD H childScale K Tloss hH hchildScale hratio hcount hdegree₁ hdegree₂ hA₁ hA₂ hCap hPow
  intro hChild
  -- exact original finite labels and cells
  let L := ↥(bCanonicalParentPrefixes leaves₁ a p parent₁)
  let D := ↥(bCanonicalParentPrefixes leaves₂ a p parent₂)
  let Lfull := ↥(bCanonicalOccupiedPrefixes leaves₁ p)
  let Dfull := ↥(bCanonicalOccupiedPrefixes leaves₂ p)
  let ι₁ : L↪Lfull := bCanonicalParentEmbedding leaves₁ a p parent₁
  let ι₂ : D↪Dfull := bCanonicalParentEmbedding leaves₂ a p parent₂
  let aCell := fun i:L=> bCanonicalCell basis o cube e P i.val
  let bCell := fun i:D=> bCanonicalCell basis o cube e Q i.val
  let f := bCellRestrictedSymbol aCell (fun _=>b₁)
  let g := bCellRestrictedSymbol bCell (fun _=>b₂)
  let B := Real.sqrt ((n+2:ℕ):ℝ)*cube.side
  let hs := B/(2:ℝ)^p
  let hD := B/(2:ℝ)^a
  let rad₁ := B/(2:ℝ)^g₁
  let rad₂ := B/(2:ℝ)^g₂
  let width := directionTestWidth R σ Jtest (level+1:ℕ) p
  obtain ⟨caps,β₁,β₂,T₁,T₂,hcapcard,hcapsmooth,hcapbounds,hpart,hcap₁,hcap₂,hcapjets,ht₁,ht₂,htr₁,htr₂⟩ := Hcap δ hδ hδ₁
  let Kcap := ↥caps
  have hBpos : 0≤B := mul_nonneg (Real.sqrt_nonneg _) cube.pos.le
  have hsmall' : 4*c*(M₂*B)*R^(50*σ)≤R^(500*σ)/Jtest := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
       (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) hBpos) (by positivity : 0≤4*c)) (by positivity)).trans hsmall
  have hposcap₁ (c' : Kcap) (q : DirectionSphere E) (hq : 0<β₁ c'.val q) : dist q c'.val.1≤δ := by
    apply le_of_not_gt
    intro hbad
    change δ<dist (q:E) (c'.val.1:E) at hbad
    have hh : δ/4≤dist (q:E) (c'.val.1:E) := by linarith
    exact (ne_of_gt hq) (hcap₁ c'.val c'.property q hh)
  have hposcap₂ (c' : Kcap) (q : DirectionSphere E) (hq : 0<β₂ c'.val q) : dist q c'.val.2≤δ := by
    apply le_of_not_gt
    intro hbad
    change δ<dist (q:E) (c'.val.2:E) at hbad
    have hh : δ/4≤dist (q:E) (c'.val.2:E) := by linarith
    exact (ne_of_gt hq) (hcap₂ c'.val c'.property q hh)
  have HAg (c' : Kcap) := HA e he he0 basis o cube N a p g₁ level ha₁ hg₁ hpN leaves₁ parent₁
    hpoint₁ P hP μ (R:=R) (σ:=σ) (Jtest:=Jtest) (c:=c) (zero_lt_one.trans_le hR) hJtest hc hsmall' threshold₁ c'.val.1 b₁
    (β₁ c'.val) δ hδ.le (hposcap₁ c') htest₁
  have HBg (c' : Kcap) := HA e he he0 basis o cube N a p g₂ level ha₂ hg₂ hpN leaves₂ parent₂
    hpoint₂ Q hQ ν (R:=R) (σ:=σ) (Jtest:=Jtest) (c:=c) (zero_lt_one.trans_le hR) hJtest hc hsmall' threshold₂ c'.val.2 b₂
    (β₂ c'.val) δ hδ.le (hposcap₂ c') htest₂
  choose AA hAA using HAg
  choose BB hBB using HBg
  have hgrid (c' : Kcap) (hc' : c'∈(Finset.univ : Finset Kcap)) :
      (AA c').μ=(volume : Measure E).toSphere ∧ (BB c').μ=(volume : Measure E).toSphere ∧
      (∀ i,(AA c').ν i=μ.restrict (aCell i)) ∧ (∀ i,(BB c').ν i=ν.restrict (bCell i)) ∧
      (∀ q,(AA c').weight q=β₁ c'.val q) ∧ (∀ q,(BB c').weight q=β₂ c'.val q) ∧
      (∀ i q x,retainedMaskedSymbol (AA c').F (AA c').n (AA c').capCenter (AA c').symbol i q x=f i q x) ∧
      (∀ i q x,retainedMaskedSymbol (BB c').F (BB c').n (BB c').capCenter (BB c').symbol i q x=g i q x) := by
    obtain ⟨hμA,hνA,hβA,hfA,_⟩ := hAA c'
    obtain ⟨hμB,hνB,hβB,hfB,_⟩ := hBB c'
    exact ⟨hμA,hμB,hνA,hνB,hβA,hβB,hfA,hfB⟩
  have hCA (c' : Kcap) : (AA c').capCenter=c'.val.1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hc',_,_⟩ := hAA c'
    exact hc'
  have hCB (c' : Kcap) : (BB c').capCenter=c'.val.2 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hc',_,_⟩ := hBB c'
    exact hc'
  have hdA (c' : Kcap) (i j : L) : ‖e • (AA c').point i-e • (AA c').point j‖≤hD := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hD'⟩ := hAA c'
    simpa [hD,B,mul_div_assoc] using hD' i j
  have hdB (c' : Kcap) (i j : D) : ‖e • (BB c').point i-e • (BB c').point j‖≤hD := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hD'⟩ := hBB c'
    simpa [hD,B,mul_div_assoc] using hD' i j
  have hxA (c' : Kcap) (i : L) (x : S) (hx : x∈aCell i) :
      ‖e • (x:E)-e • (AA c').point i‖≤hs := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hX,_⟩ := hAA c'
    simpa [hs,B,mul_div_assoc] using hX i x hx
  have hxB (c' : Kcap) (i : D) (x : S) (hx : x∈bCell i) :
      ‖e • (x:E)-e • (BB c').point i‖≤hs := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hX,_⟩ := hBB c'
    simpa [hs,B,mul_div_assoc] using hX i x hx
  have hWA (c' : Kcap) : τ+τ+M₁*(AA c').spatialRadius*(AA c').capRadius≤(AA c').width := by
    obtain ⟨_,_,_,_,_,_,_,_,hw,hc,hr,_,_,_,_⟩ := hAA c'
    rw [hw,hc,hr]
    refine (show τ+τ+M₁*rad₁*δ≤τ+τ+M*rad₁*δ by gcongr; exact le_max_left _ _).trans hwidth₁
  have hWB (c' : Kcap) : τ+τ+M₁*(BB c').spatialRadius*(BB c').capRadius≤(BB c').width := by
    obtain ⟨_,_,_,_,_,_,_,_,hw,hc,hr,_,_,_,_⟩ := hBB c'
    rw [hw,hc,hr]
    refine (show τ+τ+M₁*rad₂*δ≤τ+τ+M*rad₂*δ by gcongr; exact le_max_left _ _).trans hwidth₂
  have hKa (c' : Kcap) : (AA c').spacing⁻¹*(4*(2*τ))≤(k₁:ℝ) := by
    obtain ⟨_,_,_,_,_,hs,_,_,_,_,_,_,_,_,_⟩ := hAA c'
    rwa [hs]
  have hKb (c' : Kcap) : (BB c').spacing⁻¹*(4*(2*τ))≤(k₂:ℝ) := by
    obtain ⟨_,_,_,_,_,hs,_,_,_,_,_,_,_,_,_⟩ := hBB c'
    rwa [hs]
  have hdegA (c' : Kcap) :
      ((((AA c').parents.card*(AA c').threshold)*(2*k₂+1)^(n+2):ℕ):ℝ)≤R^(bcost₁+lossD) := by
    obtain ⟨_,_,_,_,_,_,_,hcard,_,_,_,ht,_,_,_⟩ := hAA c'
    rw [ht]
    exact (show ((((AA c').parents.card*threshold₁)*(2*k₂+1)^(n+2):ℕ):ℝ)≤
      (((2^((n+2)*(g₁-a))*threshold₁)*(2*k₂+1)^(n+2):ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)).trans hdegree₁
  have hdegB (c' : Kcap) :
      ((((BB c').parents.card*(BB c').threshold)*(2*k₁+1)^(n+2):ℕ):ℝ)≤R^(bcost₂+lossD) := by
    obtain ⟨_,_,_,_,_,_,_,hcard,_,_,_,ht,_,_,_⟩ := hBB c'
    rw [ht]
    exact (show ((((BB c').parents.card*threshold₂)*(2*k₁+1)^(n+2):ℕ):ℝ)≤
      (((2^((n+2)*(g₂-a))*threshold₂)*(2*k₁+1)^(n+2):ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)).trans hdegree₂
  have hpart' (q : ActualGraphAngles E) : ∑ c'∈(Finset.univ : Finset Kcap),β₁ c'.val q.1*β₂ c'.val q.2=1 := by
    rw [show (Finset.univ:Finset Kcap)=caps.attach from Finset.univ_eq_attach caps, Finset.sum_attach caps (fun c => β₁ c q.1*β₂ c q.2)]
    exact hpart q
  have hCaps : C*R^dstep*childScale*((Finset.univ : Finset Kcap).card:ℝ)≤R^K := by
    rw [Fact.out (p:=Module.finrank ℝ E=n+2)] at hcapcard
    have hc' : ((Finset.univ : Finset Kcap).card:ℝ)≤(16/δ+1)^(2*(n+2)) := by simpa [Kcap] using hcapcard
    exact (mul_le_mul_of_nonneg_left hc' (by positivity)).trans hCap
  have hfs (i:L) (x:S) : ContDiff ℝ ∞ (fun w=>f i w x) := bCellRestrictedSymbol_smooth aCell (fun _=>b₁) (fun _=>hsm₁) i x
  have hgs (i:D) (x:S) : ContDiff ℝ ∞ (fun w=>g i w x) := bCellRestrictedSymbol_smooth bCell (fun _=>b₂) (fun _=>hsm₂) i x
  have hma (i:L) : MeasurableSet (aCell i) := bCanonicalCell_measurable basis o cube e P hP _
  have hmb (i:D) : MeasurableSet (bCell i) := bCanonicalCell_measurable basis o cube e Q hQ _
  have hfJ (i:L) (x:S) (q:E) (hq:q∈sphere (0:E) 1) (j:ℕ) (hj:j≤J) :
      ‖iteratedFDeriv ℝ j (fun w=>f i w x) q‖≤W^j := bCellRestrictedSymbol_jet_bound aCell (fun _=>b₁) i x q j
        (by positivity) (hj₁ x q (mem_sphere_zero_iff_norm.mp hq) j hj)
  have hgJ (i:D) (x:S) (q:E) (hq:q∈sphere (0:E) 1) (j:ℕ) (hj:j≤J) :
      ‖iteratedFDeriv ℝ j (fun w=>g i w x) q‖≤W^j := bCellRestrictedSymbol_jet_bound bCell (fun _=>b₂) i x q j
        (by positivity) (hj₂ x q (mem_sphere_zero_iff_norm.mp hq) j hj)
  have hfB (i:L) (q:DirectionSphere E) (x:S) : ‖f i q x‖≤1 := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero] using hfJ i x q q.property 0 (Nat.zero_le J)
  have hgB (i:D) (q:DirectionSphere E) (x:S) : ‖g i q x‖≤1 := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero] using hgJ i x q q.property 0 (Nat.zero_le J)
  have hb₁B (q:DirectionSphere E) (x:S) : ‖b₁ q x‖≤1 := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero] using hj₁ x q (mem_sphere_zero_iff_norm.mp q.property) 0 (Nat.zero_le J)
  have hb₂B (q:DirectionSphere E) (x:S) : ‖b₂ q x‖≤1 := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero] using hj₂ x q (mem_sphere_zero_iff_norm.mp q.property) 0 (Nat.zero_le J)
  have hmeasf (i:L) : Measurable (fun z : DirectionSphere E×S => f i z.1 z.2) :=
    (bCellRestrictedSymbol_measurable aCell (fun _=>b₁) hma (fun _=>hb₁) i).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hmeasg (i:D) : Measurable (fun z : DirectionSphere E×S => g i z.1 z.2) :=
    (bCellRestrictedSymbol_measurable bCell (fun _=>b₂) hmb (fun _=>hb₂) i).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hcoverA : P=⋃ i∈(Finset.univ:Finset L),aCell i := bCanonicalCell_cover Finset.univ basis o cube e P
    (fun i:L=>i.val) (fun x hx => by
      obtain ⟨i,hi⟩ := bCanonicalParent_covers_original basis o cube leaves₁ a p (ha₁.trans hg₁) hpN
        parent₁ hlen₁ (hPsource x hx).1 (hPsource x hx).2
      exact ⟨i,Finset.mem_univ _,hi⟩)
  have hcoverB : Q=⋃ i∈(Finset.univ:Finset D),bCell i := bCanonicalCell_cover Finset.univ basis o cube e Q
    (fun i:D=>i.val) (fun x hx => by
      obtain ⟨i,hi⟩ := bCanonicalParent_covers_original basis o cube leaves₂ a p (ha₂.trans hg₂) hpN
        parent₂ hlen₂ (hQsource x hx).1 (hQsource x hx).2
      exact ⟨i,Finset.mem_univ _,hi⟩)
  have hdisjA := bCanonicalCell_disjoint (Finset.univ:Finset L) basis o cube e P (fun i:L=>i.val) p
    (bCanonicalParent_length leaves₁ a p hpN parent₁) Subtype.val_injective
  have hdisjB := bCanonicalCell_disjoint (Finset.univ:Finset D) basis o cube e Q (fun i:D=>i.val) p
    (bCanonicalParent_length leaves₂ a p hpN parent₂) Subtype.val_injective
  have hraw (i:L×D) z :
      actualGraphChild Ψ e Freq (μ.restrict (aCell i.1)) (ν.restrict (bCell i.2))
        (fun q=>f i.1 q) (fun q=>g i.2 q) z =
      actualGraphChild Ψ e Freq (μ.restrict (aCell i.1)) (ν.restrict (bCell i.2))
        (fun q=>b₁ q) (fun q=>b₂ q) z := by
    unfold actualGraphChild
    congr 1
    · apply setIntegral_congr_fun (hma i.1)
      intro x hx
      simp [actualGraphEndpoint,f,bCellRestrictedSymbol,hx]
    · apply setIntegral_congr_fun (hmb i.2)
      intro x hx
      simp [actualGraphEndpoint,g,bCellRestrictedSymbol,hx]
  have hhDom (q : E) (hq : q∈sphere (0:E) 1) (x:E) (hx:x∈S) : (e,(q,x))∈U :=
    hdom e he q (mem_sphere_zero_iff_norm.mp hq) x hx
  have hsum (z : ActualGraphAngles E×ℝ) :
      actualGraphChild Ψ e Freq (μ.restrict P) (ν.restrict Q) (fun q=>b₁ q) (fun q=>b₂ q) z =
      ∑ i∈(Finset.univ:Finset L)×ˢ(Finset.univ:Finset D),
        actualGraphChild Ψ e Freq (μ.restrict (aCell i.1)) (ν.restrict (bCell i.2))
          (fun q=>f i.1 q) (fun q=>g i.2 q) z :=
    actualGraphChild_split_bounded Finset.univ Finset.univ aCell bCell P Q μ ν
      hcoverA hcoverB (fun i _=>hma i) (fun i _=>hmb i) hdisjA hdisjB hU hΨ e Freq hhDom
      (fun q=>b₁ q) (fun q=>b₂ q)
      (hb₁.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (hb₂.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) hb₁B hb₂B
      (fun i q=>f i q) (fun i q=>g i q)
      (fun i hi q x hx=>by simp [f,bCellRestrictedSymbol,hx])
      (fun i hi q x hx=>by simp [g,bCellRestrictedSymbol,hx]) z
  have hDr' : M₁*(4*hs+hD*δ+hD*δ)≤τ/2 := by
    refine (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) ?_).trans hDr
    dsimp [hs,hD,B]; positivity
  have hDa' : M₁*(2*hs+hD*δ)≤τ/(2*((Fintype.card (Fin (Module.finrank ℝ (RemoteAxisSpace n))):ℝ)+1)) := by
    have H' : M₁*(2*hs+hD*δ)≤M*(2*hs+hD*δ) := by
      apply mul_le_mul_of_nonneg_right (le_max_left _ _)
      dsimp [hs,hD,B]; positivity
    refine H'.trans ?_
    simpa [RemoteAxisSpace,hs,hD,B] using hDa
  have hcount' : ((((Finset.univ:Finset L)×ˢ(Finset.univ:Finset D)).card:ℕ):ℝ)≤R^(I₁+I₂+lossC) := by
    simpa [L,D,Finset.card_product] using hcount
  have hchild' : ∀ i∈(Finset.univ:Finset L)×ˢ(Finset.univ:Finset D),
      childScale*(∫ z, ‖actualGraphChild Ψ e Freq (μ.restrict (aCell i.1)) (ν.restrict (bCell i.2))
        (fun q=>f i.1 q) (fun q=>g i.2 q) z/(m:ℂ)‖^2
        ∂actualGraphParameterMeasure (((volume:Measure E).toSphere).prod ((volume:Measure E).toSphere)))≤H := by
    intro i hi
    simp_rw [hraw i]
    exact hChild i.1 i.2
  have Hactual := HB e he he0 heε (L:=L) (D:=D) (κ:=Kcap) (d₁:=n+2) (d₂:=n+2)
    Finset.univ Finset.univ Finset.univ AA BB μ ν aCell bCell P Q
    hdisjA hdisjB (fun i _=>hma i) (fun i _=>hmb i)
    (fun i hi x hx=>hx.1) (fun i hi x hx=>hx.1) hμ hν
    (fun c'=>β₁ c'.val) (fun c'=>β₂ c'.val) f g hgrid
    (fun c' _=>hcapsmooth c'.val c'.property)
    (fun c' _=>hcapbounds c'.val c'.property) hpart'
    hmeasf hmeasg hfB hgB hfs hgs
    (fun c'=>T₁ c'.val) (fun c'=>T₂ c'.val)
    (by simp [RemoteAxisSpace,Fact.out (p:=Module.finrank ℝ E=n+2)])
    (fun c' _ v=>by rw [hCA]; exact ht₁ c'.val c'.property v)
    (fun c' _ v=>by rw [hCB]; exact ht₂ c'.val c'.property v)
    (fun c' _ v hv=>htr₁ c'.val c'.property v (by simpa [hCA] using hv))
    (fun c' _ v hv=>htr₂ c'.val c'.property v (by simpa [hCB] using hv))
    τ hs hD δ W Freq R σ X Y Lscale aperture Aw (fun _=>k₁) (fun _=>k₂)
    hτ (by dsimp [hs,B]; positivity) (by dsimp [hD,B]; positivity) hδ hδ₁ hW hFreq hR hσ hY hap hL hAw hX hXY hXL hFreqτ hWbudget hDr' hDa' hxyD
    (fun c' _=>hdA c') (fun c' _=>hdB c') (fun c' _ i _ x hx=>hxA c' i x hx)
    (fun c' _ i _ x hx=>hxB c' i x hx)
    (fun c' _ x hx=>hcap₁ c'.val c'.property x (by simpa [hCA] using hx))
    (fun c' _ x hx=>hcap₂ c'.val c'.property x (by simpa [hCB] using hx))
    (fun c' _ w hw j hj=>⟨((hcapjets c'.val c'.property w hw j hj).1).trans
      (pow_le_pow_left₀ (by positivity) hcapW j),
      ((hcapjets c'.val c'.property w hw j hj).2).trans
        (pow_le_pow_left₀ (by positivity) hcapW j)⟩)
    hfJ hgJ (fun c' _=>hWA c') (fun c' _=>hWB c') (fun c' _=>hKa c') (fun c' _=>hKb c')
    (m:=m) (I₁:=I₁) (I₂:=I₂) (dstep:=dstep) (A₁:=A₁) (A₂:=A₂) (b₁:=bcost₁) (b₂:=bcost₂)
    (lossC:=lossC) (lossD:=lossD) (H:=H) (childScale:=childScale) (K:=K) (Tloss:=Tloss)
    hm hH hchildScale hratio hcount'
    (fun c' _=>by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hdegA c')
    (fun c' _=>by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hdegB c')
    hA₁ hA₂ hCaps hPow hchild'
  dsimp only at Hactual
  simp_rw [← hsum] at Hactual
  exact Hactual
end
end Falconer
