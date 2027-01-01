import Falconer.ActualSuffixMixedTestUniform
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- One fixed smooth phase and root determine the genuine Borel
mixed tests at all original depths and classes. Both full-anchor
buffers are chosen before N: the angular mixed derivative constant
and actual spatial covector drift constant refer only to the original
compact chart. No independent projection good set is asserted. -/
theorem suffix_actual_mixed_tests_literal_uniform
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I,∀ w∈sphere (0:E) 1,∀ x∈S,(e,(w,x))∈U)
    (e:ℝ) (he:e∈I) (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (hroot : ∀ x∈suffixPhysicalCube b o C,e⁻¹ • x∈S)
    (Φ:E×E→ℝ) (O V Z:Set E) (hO:IsOpen O) (hV:IsOpen V)
    (hZ:IsCompact Z) (hZV:Z⊆V) (hrootZ:suffixPhysicalCube b o C⊆Z)
    (hunit:∀ w:E,‖w‖=1→w∈O) (hΦ:ContDiffOn ℝ ∞ Φ (O×ˢV))
    (hodd:∀ w:E,‖w‖=1→∀ z∈V,Φ (-w,z)= -Φ (w,z)) :
    ∃ M≥(0:ℝ),∃ K≥(0:ℝ),
      ∀ {N:ℕ} (leaves:Finset (FrostmanCube.GridLeaf d N))
      (ρ:Measure E) [IsFiniteMeasure ρ] (Bfull:ℝ)
      (hBfull:Real.sqrt d*C.side≤Bfull)
      {R σ J c:ℝ} (hR:0<R) (hJ:0<J) (hc:0<c)
      (hsmall:4*c*(M*Bfull)*R^(50*σ)≤R^(500*σ)/J)
      (hgap:4*c*K*J≤R^(450*σ))
      (loss:ℕ) (kprofile Qprofile:ℕ→ℕ→ℝ),
      ∃ PT : FullAnchorTests (SuffixAnchorIndex d) E,
      ∃ odd : ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ b o C j (-w)=
        -suffixProjectionCovector Φ b o C j w,
      ∃ gap : ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
        ∀ xy∈suffixProjectionDomain b o C j,
        ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
          suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j,
        let T := suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Qprofile odd gap
        let F := suffixMixedTests PT T
        (∀ j,F.radius j=suffixProjectionRadius R σ c j) ∧
        (∀ n j,MeasurableSet (PT.good n j)) ∧ (∀ n j,MeasurableSet (T.good n j)) ∧
        (∀ n j,MeasurableSet (F.good n j)) ∧
        (∀ n p g (hp:p≤N) (hg:g≤p) (j:bCanonicalOccupiedPrefixes leaves p),
          PT.good n ((p,p-g,false),j.val)=retainedPhysicalParallelGood Finset.univ Ψ e
            (fun k:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre b o (C.descend k.val))
            j (Bfull/(2:ℝ)^g) (directionTestWidth R σ J n p)
            (actualParallelThreshold R σ loss kprofile g p:ℝ≥0∞)) ∧
        (∀ n p l (hpl:p≤l) (j:List (Fin d→Bool)) (hj:j.length=p) (w:DirectionSphere E),
          w∈T.good n ((p,l-p,true),j)↔
          (ρ.prod ρ) {xy∈suffixPhysicalCube b o (C.descend j)×ˢsuffixPhysicalCube b o (C.descend j) |
              |suffixProjectionCovector Φ b o C ((p,l-p,true),j) w (xy.1-xy.2)|≤
                directionTestWidth R σ J n l}≤ENNReal.ofReal
              (Qprofile p l*((2:ℝ)^(l-p))⁻¹*(ρ (suffixPhysicalCube b o (C.descend j))).toReal^2)) := by
  obtain ⟨M,hM,HM⟩ := suffixCanonical_full_parallel_tests_radius_uniform (d:=d) hU hΨ hI hS hcS hdom
  obtain ⟨K,hK,HK⟩ := suffixProjectionCovector_gap_actual Φ b o C O V Z hO hV hZ hZV hrootZ hunit hΦ
  let odd := suffixProjectionCovector_odd_actual Φ b o C V hV (hrootZ.trans hZV) hodd
  refine ⟨M,hM,K,hK,?_⟩
  intro N leaves ρ inst Bfull hBfull R σ J c hR hJ hc hsmall hgap loss kprofile Qprofile
  have hpoint : ∀ p≤N,∀ j:bCanonicalOccupiedPrefixes leaves p,
      e⁻¹ • suffixPhysicalCentre b o (C.descend j.val)∈S := by
    intro p hp j
    exact hroot _ (C.descend_subset j.val (suffixPhysicalCentre_mem b o _))
  obtain ⟨PT,hPr,hPmeas,hP⟩ := HM e he b o C leaves hpoint Bfull
    ((mul_nonneg (Real.sqrt_nonneg _) C.pos.le).trans hBfull) hR hJ hc hsmall
    (fun g p=>(actualParallelThreshold R σ loss kprofile g p:ℝ≥0∞))
  let T := suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Qprofile odd (HK hR hJ hc hgap)
  have hTm (n:ℕ) (j:SuffixAnchorIndex d) : MeasurableSet (T.good n j) :=
    suffixOriginalProjectionTests_good_measurable Φ b o C ρ R σ J c hc Qprofile odd (HK hR hJ hc hgap) n j
      (suffixProjectionCovector_continuous_actual Φ b o C O V hO hV (hrootZ.trans hZV) hunit hΦ j)
  refine ⟨PT,odd,HK hR hJ hc hgap,suffixMixed_radius_actual PT T R σ c hPr (fun _=>rfl),hPmeas,hTm,
    fun n j=>suffixMixedTests_good_measurable PT T n j (hPmeas n j) (hTm n j),?_,?_⟩
  · intro n p g hp hg j
    have hh := hP n p (p-g) hp (Nat.sub_le _ _) j
    simpa [Nat.sub_sub_self hg] using hh
  · intro n p l hpl j hj w
    dsimp [T,suffixOriginalProjectionTests,fullAnchorProjectionTests,suffixProjectionWidth,suffixProjectionDomain]
    rw [Nat.add_sub_of_le hpl]
    simp [hj,Real.norm_eq_abs]
end
end Falconer
