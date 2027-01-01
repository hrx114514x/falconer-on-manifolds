import Falconer.ActualBCanonicalParentEnergy
import Falconer.ActualGraphModelNormalization
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal BigOperators ComplexConjugate
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 2000000 in
/-- Model-normalized actual B estimate on the original fixed-class half-open
grid. The auxiliary cap masks, full-grid subset test, both exact
lattices, centers, cells and label/parent groups are constructed
inside the theorem. Only the numerical inequalities, genuine full
anchor certification of the symbols, and child induction energy
are inputs. -/
theorem actualB_canonical_parent_model_energy (n J : ℕ)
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
      ∀ {Mmodel mmodel : ℝ} (hMmodel : 0<Mmodel) (hmmodel : 0 < mmodel) {I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD H childScale K Tloss : ℝ},
      0≤H→0<childScale→mmodel/Mmodel=R^(-I₁)*R^(-I₂) →
      ∀ Kmass:ℝ, 0≤Kmass → (μ.real P*ν.real Q)/Mmodel≤Kmass →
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
          (fun q=>b₁ q) (fun q=>b₂ q) z/(mmodel:ℂ)‖^2 ∂ρ)≤H) →
      (R^dstep*childScale)*(∫ z, ‖actualGraphChild Ψ e Freq (μ.restrict P) (ν.restrict Q)
        (fun q=>b₁ q) (fun q=>b₂ q) z/(Mmodel:ℂ)‖^2 ∂ρ) ≤
        R^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*H+
          Kmass^2*((4*Aw*(aperture⁻¹+5))^J*R^(-Tloss)) := by
  classical
  obtain ⟨M,hM,ε,hε,C,hC,Ccap,hCcap,HB⟩ := actualB_canonical_parent_energy n J hU hΨ hflat hI hS hcI hcS hdom hinv hr hcollar
  refine ⟨M,hM,ε,hε,C,hC,Ccap,hCcap,?_⟩
  intro e he he0 heε basis o cube N a p g₁ g₂ level ha₁ ha₂ hg₁ hg₂ hpN leaves₁ leaves₂ parent₁ parent₂ hlen₁ hlen₂ μ ν instμ instν P Q hP hQ hPsource hQsource hpoint₁ hpoint₂ b₁ b₂ hsm₁ hsm₂ hb₁ hb₂ τ δ W Freq R σ X Y Lscale aperture Aw Jtest c threshold₁ threshold₂ k₁ k₂
  dsimp only
  intro htest₁ htest₂ hμ hν hτ hδ hδ₁ hW hFreq hR hσ hY hap hL hAw hJtest hc hX hXY hXL hFreqτ hWbudget hcapW hsmall hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂ hj₁ hj₂ Mmodel mmodel hMmodel hmmodel I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD H childScale K Tloss hH hchildScale hratio Kmass hKmass hKrat hcount hdegree₁ hdegree₂ hA₁ hA₂ hCap hPow hChild
  let Actual := μ.real P*ν.real Q
  have hActual : 0<Actual := mul_pos hμ hν
  let κ := Actual/Mmodel
  have hκ : 0<κ := div_pos hActual hMmodel
  let m' := κ*mmodel
  have hm' : 0 < m' := mul_pos hκ hmmodel
  have hRatio' : m'/Actual=R^(-I₁)*R^(-I₂) := by
    rw [←hratio]
    dsimp [m',κ]
    field_simp
    ring
  have hRat : Actual/Mmodel=m'/mmodel := by
    dsimp [m',κ]
    rw [mul_div_cancel_right₀ _ hmmodel.ne']
  let H' := H/κ^2
  have hH' : 0≤H' := by dsimp [H']; positivity
  let α := (volume:Measure E).toSphere
  let ρ := actualGraphParameterMeasure (α.prod α)
  have hChild' (i : bCanonicalParentPrefixes leaves₁ a p parent₁)
      (j : bCanonicalParentPrefixes leaves₂ a p parent₂) :
      childScale*(∫ z, ‖actualGraphChild Ψ e Freq
        (μ.restrict (bCanonicalCell basis o cube e P i.val))
        (ν.restrict (bCanonicalCell basis o cube e Q j.val)) (fun q=>b₁ q) (fun q=>b₂ q) z/(m':ℂ)‖^2 ∂ρ)≤H' := by
    have HH := hChild i j
    rw [actualGraphChild_model_change Ψ e Freq _ _ (fun q=>b₁ q) (fun q=>b₂ q) (α.prod α)
      hmmodel hm' childScale,←hRat] at HH
    exact (le_div_iff₀ (by positivity : 0<κ^2)).mpr (by simpa [κ,mul_comm] using HH)
  have HB' := HB e he he0 heε basis o cube N a p g₁ g₂ level ha₁ ha₂ hg₁ hg₂ hpN leaves₁ leaves₂
    parent₁ parent₂ hlen₁ hlen₂ μ ν P Q hP hQ hPsource hQsource hpoint₁ hpoint₂ b₁ b₂ hsm₁ hsm₂ hb₁ hb₂
    τ δ W Freq R σ X Y Lscale aperture Aw Jtest c threshold₁ threshold₂ k₁ k₂
    htest₁ htest₂ hμ hν hτ hδ hδ₁ hW hFreq hR hσ hY hap hL hAw hJtest hc hX hXY hXL hFreqτ hWbudget
    hcapW hsmall hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂ hj₁ hj₂
    (m:=m') (I₁:=I₁) (I₂:=I₂) (dstep:=dstep) (A₁:=A₁) (A₂:=A₂)
    (bcost₁:=bcost₁) (bcost₂:=bcost₂) (lossC:=lossC) (lossD:=lossD) (H:=H') (childScale:=childScale)
    (K:=K) (Tloss:=Tloss) hm' hH' hchildScale hRatio' hcount hdegree₁ hdegree₂ hA₁ hA₂ hCap hPow hChild'
  rw [actualGraphChild_model_change Ψ e Freq (μ.restrict P) (ν.restrict Q)
    (fun q=>b₁ q) (fun q=>b₂ q) (α.prod α) hMmodel hActual (R^dstep*childScale)]
  change κ^2*_≤_
  calc
    _ ≤ κ^2*(R^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*H'+
        (4*Aw*(aperture⁻¹+5))^J*R^(-Tloss)) := mul_le_mul_of_nonneg_left HB' (by positivity)
    _ = R^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*H+
        κ^2*((4*Aw*(aperture⁻¹+5))^J*R^(-Tloss)) := by dsimp [H']; field_simp; ring
    _ ≤ _ := by
      have hkK : κ^2≤Kmass^2 := pow_le_pow_left₀ hκ.le hKrat 2
      gcongr
end
end Falconer
