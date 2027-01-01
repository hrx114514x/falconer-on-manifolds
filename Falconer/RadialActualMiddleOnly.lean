import Falconer.RadialActualOuterFactors

/-! The two actual outer contact factors are paid on the selected fixed
mesh tree. Their profile bounds follow from the actual retained class
representative, rather than extra assumed inequalities. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialActualMesh_middle_only_eventual
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hroot : μ C.carrier = 1)
    (Log : E × E → E) (O : Set (E × E)) (P Z : Set E)
    (hC : ∀ x ∈ C.carrier, coord.symm x ∈ Z) (hPZ : P ×ˢ Z ⊆ O)
    (hsep : Disjoint P Z) (x₀ : E) {δ K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hP : P ⊆ closedBall x₀ δ) (hZ : Z ⊆ closedBall x₀ δ)
    (hgeo : ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
      ‖radialLogDirection Log y x-radialLogDirection Log y x'‖ ≤ r →
        ‖radialLogDirection Log x x'-radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
        ‖radialLogDirection Log x x'-(-radialLogDirection Log x y)‖ ≤ K*r/dist x x')
    {c h lam err ε q s t : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlam : 0 < lam) (hlamθ : lam ≤ (c*h/20)/400)
    (herr : err ≤ (c*h/20)/32) (hε : 0 ≤ ε)
    (hεθ : ε ≤ (c*h/20)/16) (hq : 0 ≤ q)
    {Ldir : ℝ} (hLdir : 0 ≤ Ldir)
    (hradius : L = 2+Ldir*C.side)
    (hLip : ∀ p, ∀ z ∈ C.carrier, ∀ z' ∈ C.carrier,
      dist (radialLogBoxBorel Log O P (p,coord.symm z))
        (radialLogBoxBorel Log O P (p,coord.symm z')) ≤ Ldir*dist z z') :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (M : ℕ), 0 < M →
      (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam →
      ∀ (β : ℝ) (hqt : q<t) (hts : t<s) (hsd : s≤d)
      (herr' : err ≤ (s-t)/4),
      (∀ p, p ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N →
        ∀ i ≤ N, C.radialAncestorMass μ p i ≤ ((2:ℝ)^N)^(err-s*((i:ℝ)/N))) →
      1/(N:ℝ) ≤ radialContactH s t q d →
      h ≤ radialContactH s t q d-1/(N:ℝ) →
      ∀ Γ G : Set ((Fin d → ℝ) × E),
      Γ ⊆ Prod.fst ⁻¹' C.carrier → MeasurableSet G → G ⊆ C.carrier ×ˢ P →
      G ⊆ Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N M) →
      ∀ loss : ℝ≥0∞,
      μ (C.radialFixedMeshBad μ lam N M) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-β)) →
      (μ.prod ν) ((Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N M)) \ G) ≤
        loss * ENNReal.ofReal (((2:ℝ)^N)^(-β)) →
      let π := fun p : E × (Fin d → ℝ) => radialLogBoxBorel Log O P (p.1,coord.symm p.2)
      Measurable π →
      (∀ z v r, radialDepthRadius N ≤ r → r ≤ 1 →
        (ν.restrict (Prod.mk z ⁻¹' G))
          ((fun p => radialLogDirection Log (coord.symm z) p) ⁻¹' closedBall v r) ≤
          ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
      (∀ ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N,
        ∀ j k (hv : C.radialFixedContactValid μ lam N ref s t q err j k),
        let tree := radialFrostmanContactTree_of_depths C j k N hv.1.le hv.2.1
        ∀ n ∈ tree.parents 1,
          (μ.prod ν) (radialActualBadParent μ (C.radialFixedLabelClass μ lam N M ref)
            (tree.cell n) G π (L/2^k)
            (radialActualContactFactor ((2:ℝ)^N) q ((j:ℝ)/N) ((k:ℝ)/N) c (c*h/20) 1)) ≤
            ENNReal.ofReal (((2:ℝ)^N)^(-c*h/40)) *
            (μ.restrict (C.radialFixedLabelClass μ lam N M ref)) (tree.cell n)) →
      Nonempty (RadialActualIndependentPrepared μ ν Γ π ((2:ℝ)^N) q c h
        (radialDepthRadius N) β (1+loss) (List ℕ) (RadialGridNode d)) := by
  obtain ⟨N₀,houter⟩ := radialOuterChart_factors_eventual C coord μ ν hroot
    Log O P Z hC hPZ hsep x₀ hK hL hP hZ hgeo hc hh hlam hlamθ herr hε hεθ hq
      (s:=s) (t:=t)
  refine ⟨max N₀ 1,?_⟩
  intro N hN M hM hgap β hqt hts hsd herr' hF hmesh hcontact Γ G hΓ hGm hGbox hG
    loss htrim hdir
  dsimp only
  intro hπ hcap hmid
  have hNpos : 0<N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  have hGgood : G ⊆ Prod.fst ⁻¹' (C.radialFixedLabelDensityBad μ lam N M)ᶜ := by
    intro p hp
    exact fun hbad => (hG hp).2 (Or.inr hbad)
  apply radialFixedMesh_assemble_prepared C μ ν hroot lam hlam N M hNpos hM
    s t q err c h β hq hqt hts hsd herr' hF hmesh hcontact Γ G hΓ hGm hG loss
    htrim hdir _ Ldir hLdir hLip
  intro ref href j k hv
  dsimp only
  intro i hi n hn
  by_cases he : i=1
  · subst i
    simpa [radialFrostmanContactLevels,hradius] using hmid ref href j k hv n hn
  · simpa [hradius] using houter N ((le_max_left N₀ 1).trans hN) M hM hgap
      ref href j k hv G hGm hGbox hGgood hπ hcap i hi he n hn

end
end FrostmanCube
end Falconer
