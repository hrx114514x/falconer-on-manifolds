import Falconer.ActualSuffixCanonicalParallelRadius
import Falconer.ActualSuffixCanonicalMixedTests
import Falconer.ActualBFullRadiusSubset
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- The actual original mixed mask family, combining exact occupied
prefix parallel counts on the integer threshold with the original
full conditional projection law. At level i+1 the exact same family
supplies the canonical B old hTest, with no separate good-set premise. -/
theorem suffixCanonical_actual_mixed_tests_full_radius {Ψ : ℝ×(E×E)→ℝ}
    {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w∈sphere (0:E) 1, ∀ x∈S,(e,(w,x))∈U) :
    ∃ M≥(0:ℝ), ∀ e∈I,
      ∀ (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (cube : FrostmanCube d)
      (leaves : Finset (FrostmanCube.GridLeaf d N)),
      (∀ p≤N, ∀ j : bCanonicalOccupiedPrefixes leaves p,
        e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      ∀ Bfull : ℝ, Real.sqrt d*cube.side≤Bfull →
      ∀ {R σ J c : ℝ}, 0<R → 0<J → ∀ hc : 0<c,
      4*c*(M*Bfull)*R^(50*σ)≤R^(500*σ)/J →
      ∀ (loss : ℕ) (kprofile Qprofile : ℕ→ℕ→ℝ) (Φ : E×E→ℝ) (ρ : Measure E)
      (hodd : ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ basis o cube j (-w) =
        -suffixProjectionCovector Φ basis o cube j w)
      (hgap : ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
        ∀ xy∈suffixProjectionDomain basis o cube j,
        ‖suffixProjectionCovector Φ basis o cube j v (xy.1-xy.2)-
          suffixProjectionCovector Φ basis o cube j w (xy.1-xy.2)‖≤
          suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j),
      ∃ PT : FullAnchorTests (SuffixAnchorIndex d) E,
        let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ basis o cube ρ R σ J c hc Qprofile hodd hgap)
        (∀ j,PT.radius j=suffixProjectionRadius R σ c j) ∧
        (∀ j,F.radius j=suffixProjectionRadius R σ c j) ∧
        (∀ n p g (hp : p≤N) (hg : g≤p) (j : bCanonicalOccupiedPrefixes leaves p),
          F.good (n+1) ((p,p-g,false),j.val) =
            retainedPhysicalParallelGood Finset.univ Ψ e
              (fun k : bCanonicalOccupiedPrefixes leaves p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend k.val))
              j (Bfull/(2:ℝ)^g) (directionTestWidth R σ J (n+1:ℕ) p)
              (actualParallelThreshold R σ loss kprofile g p : ℝ≥0∞) ∧
          F.good (n+1) ((p,p-g,false),j.val) ⊆
            retainedPhysicalParallelGood Finset.univ Ψ e
              (fun k : bCanonicalOccupiedPrefixes leaves p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend k.val))
              j ((Real.sqrt d*cube.side)/(2:ℝ)^g) (directionTestWidth R σ J (n+1:ℕ) p)
              (actualParallelThreshold R σ loss kprofile g p : ℝ≥0∞)) := by
  obtain ⟨M,hM,H⟩ := suffixCanonical_full_parallel_tests_radius (N:=N) (d:=d) hU hΨ hI hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro e he basis o cube leaves hpoint Bfull hBfull R σ J c hR hJ hc hsmall loss kprofile Qprofile Φ ρ hodd hgap
  obtain ⟨PT,hPT,hgood⟩ := H e he basis o cube leaves hpoint Bfull ((mul_nonneg (Real.sqrt_nonneg _) cube.pos.le).trans hBfull) hR hJ hc hsmall
    (fun g p=>(actualParallelThreshold R σ loss kprofile g p:ℝ≥0∞))
  refine ⟨PT,hPT, suffixMixed_radius_actual PT _ R σ c hPT (fun _=>rfl),?_⟩
  intro n p g hp hg j
  have HH := hgood (n+1) p (p-g) hp (Nat.sub_le _ _) j
  rw [Nat.sub_sub_self hg] at HH
  refine ⟨HH,?_⟩
  change PT.good (n+1) ((p,p-g,false),j.val)⊆_
  rw [HH]
  exact retainedPhysicalParallelGood_mono_radius _ Ψ e _ j (div_le_div_of_nonneg_right hBfull (by positivity)) _
end
end Falconer
