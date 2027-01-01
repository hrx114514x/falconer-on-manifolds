import Falconer.ActualBCanonicalNamedHighDirect
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal BigOperators ComplexConjugate
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
/-- The complete actual B rule on the normalized A collar, with all
original grid, measure, symbols, count and child-energy inputs. This
definition abbreviates only its already-proved concrete proposition. -/
def ActualBRuleOnACollar (n J : ℕ) [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (Ψ : ℝ×(E×E)→ℝ) (εA M ε C Ccap : ℝ) : Prop :=
    let S := closedBall (0:E) (1/10)
    ∀ e, 0<e → e≤εA/2 → e<ε →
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
          Kmass^2*((4*Aw*(aperture⁻¹+5))^J*R^(-Tloss)))

set_option maxHeartbeats 4000000 in
/-- Canonical B on the exact compact collar of the Ψ returned by
actual intrinsic A. Constants are selected for this very Ψ before
any parent cell, and no new phase is introduced. -/
theorem actualB_canonical_named_on_A_collar (n J : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {Ψ : ℝ×(E×E)→ℝ} {O : Set E} (hO : IsOpen O)
    (hSphere : ∀ w:E,‖w‖=1→w∈O) {εA : ℝ} (hεA : 0<εA)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-εA) εA ×ˢ (O×ˢball (0:E) (1/4))))
    (hflat : ∀ w∈O, ∀ x∈ball (0:E) (1/4), Ψ (0,(w,x))=⟪x,radialNormalize w⟫_ℝ)
    (hinv : ∀ a∈Ioo (-εA) εA, ∀ w₁∈O, ∀ w₂∈O, ∀ x∈ball (0:E) (1/4),
      radialNormalize w₁=radialNormalize w₂ → Ψ (a,(w₁,x))=Ψ (a,(w₂,x))) :
    ∃ M≥(0:ℝ), ∃ ε>0, ∃ C≥(0:ℝ), ∃ Ccap≥(1:ℝ),
      ActualBRuleOnACollar n J Ψ εA M ε C Ccap := by
  classical
  let I := Icc (-(εA/2)) (εA/2)
  let S := closedBall (0:E) (1/10)
  let Uall := Ioo (-εA) εA ×ˢ (O×ˢball (0:E) (1/4))
  have hZ : S⊆ball (0:E) (1/4) := closedBall_subset_ball (by norm_num)
  have hI : I⊆Ioo (-εA) εA := by
    intro x hx
    refine ⟨?_,?_⟩ <;> dsimp [I] at hx <;> linarith [hx.1,hx.2]
  have hdom : ∀ a∈I,∀ w:E,‖w‖=1→∀ x∈S,(a,(w,x))∈Uall :=
    fun a ha w hw x hx=>⟨hI ha,hSphere w hw,hZ hx⟩
  have hflat' (p:E×E) (hp:((0:ℝ),p)∈Uall) : Ψ (0,p)=⟪p.2,radialNormalize p.1⟫_ℝ :=
    hflat p.1 hp.2.1 p.2 hp.2.2
  have hinv' (a:ℝ) (p w z:E) (hp:(a,(p,z))∈Uall) (hw:(a,(w,z))∈Uall)
      (heq:radialNormalize p=radialNormalize w) : Ψ (a,(p,z))=Ψ (a,(w,z)) :=
    hinv a hp.1 p hp.2.1 w hw.2.1 z hp.2.2 heq
  have hcollar : Icc (-(εA/2)) (εA/2) ×ˢ (sphere (0:E) 1×ˢS)⊆Uall := by
    rintro ⟨a,w,x⟩ h
    exact hdom a h.1 w (mem_sphere_zero_iff_norm.mp h.2.1) x h.2.2
  obtain ⟨M,hM,ε,hε,C,hC,Ccap,hCcap,HB⟩ :=
    actualB_canonical_named_high_direct n J (isOpen_Ioo.prod (hO.prod isOpen_ball)) hΨ hflat'
      isCompact_Icc (isCompact_closedBall _ _) (convex_Icc _ _) (convex_closedBall _ _) hdom hinv'
      (show 0<εA/2 by positivity) hcollar
  refine ⟨M,hM,ε,hε,C,hC,Ccap,hCcap,?_⟩
  unfold ActualBRuleOnACollar
  dsimp only
  intro e he heA heε
  exact HB e ⟨by linarith,heA⟩ he (by rwa [abs_of_pos he])
end
end Falconer
