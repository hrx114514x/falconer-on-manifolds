import Falconer.ActualBCanonicalOccupied
import Falconer.ActualRetainedSphereMask
import Falconer.ActualSuffixProjectionFamily
import Falconer.ActualSuffixTestMeasurability
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- Exact simultaneous original parallel test family with the full fixed radius on all depths and
all actual anchors of a fixed class, including the original occupied
p-prefix count, antipodal signs and level buffer. Invalid anchors have
the universal good set and are never used on the original class. -/
theorem suffixCanonical_full_parallel_tests_radius_uniform {Ψ : ℝ×(E×E)→ℝ}
    {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w∈sphere (0:E) 1, ∀ x∈S,(e,(w,x))∈U) :
    ∃ M≥(0:ℝ), ∀ e∈I,
      ∀ {N : ℕ} (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (cube : FrostmanCube d)
        (leaves : Finset (FrostmanCube.GridLeaf d N)),
      (∀ p≤N, ∀ j : bCanonicalOccupiedPrefixes leaves p,
        e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      ∀ Bfull:ℝ, 0≤Bfull → ∀ {R σ J c : ℝ}, 0<R → 0<J → 0<c →
      4*c*(M*(Bfull))*R^(50*σ)≤R^(500*σ)/J →
      ∀ threshold : ℕ→ℕ→ℝ≥0∞,
      ∃ F : FullAnchorTests (SuffixAnchorIndex d) E,
        (∀ j,F.radius j=suffixProjectionRadius R σ c j) ∧
        (∀ n j,MeasurableSet (F.good n j)) ∧
        (∀ n p l (hp : p≤N) (hl : l≤p) (j : bCanonicalOccupiedPrefixes leaves p),
          F.good n ((p,l,false),j.val) =
            retainedPhysicalParallelGood Finset.univ Ψ e
              (fun k : bCanonicalOccupiedPrefixes leaves p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend k.val))
              j ((Bfull)/(2:ℝ)^(p-l)) (directionTestWidth R σ J n p) (threshold (p-l) p)) := by
  classical
  obtain ⟨M,hM,HM⟩ := actualRetained_parallel_count_buffer hU hΨ hI hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro e he N basis o cube leaves hpoint Bfull hBfull R σ J c hR hJ hc hsmall threshold
  let B := Bfull
  have hB : 0≤B := hBfull
  let point (p : ℕ) (j : bCanonicalOccupiedPrefixes leaves p) := e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)
  let valid (j : SuffixAnchorIndex d) : Prop := j.1.1≤N ∧ j.1.2.1≤j.1.1 ∧ j.2∈bCanonicalOccupiedPrefixes leaves j.1.1
  let good (n : ℕ) (j : SuffixAnchorIndex d) : Set (DirectionSphere E) :=
    if h : valid j then retainedPhysicalParallelGood Finset.univ Ψ e (point j.1.1)
      ⟨j.2,h.2.2⟩ (B*(2:ℝ)^(-((j.1.1-j.1.2.1:ℕ):ℝ)))
      (directionTestWidth R σ J n j.1.1) (threshold (j.1.1-j.1.2.1) j.1.1)
    else univ
  let F : FullAnchorTests (SuffixAnchorIndex d) E :=
    { good := good
      radius := suffixProjectionRadius R σ c
      radius_pos := fun j => div_pos hc (directionTestScale_pos R σ _)
      antipodal := by
        intro n j w
        by_cases h : valid j
        · simp only [good,dif_pos h,retainedPhysicalParallelGood,mem_setOf_eq,neg_neg,and_comm]
        · simp [good,h]
      buffer := by
        intro n j w v hv hd
        by_cases h : valid j
        · simp only [good,dif_pos h,retainedPhysicalParallelGood,mem_setOf_eq] at hv ⊢
          let p := j.1.1
          let l := j.1.2.1
          let g := p-l
          let a : bCanonicalOccupiedPrefixes leaves p := ⟨j.2,h.2.2⟩
          have hsum : g+l=p := Nat.sub_add_cancel h.2.1
          have hd' : dist w v<4*c/directionTestScale R σ l := by
            simpa [suffixProjectionRadius,l,mul_div_assoc] using hd
          have hdn : dist (-w : DirectionSphere E) (-v) < 4*c/directionTestScale R σ l := by
            change dist (-(w:E)) (-(v:E)) < _
            rw [dist_neg_neg]
            exact hd'
          have H := HM e he (Finset.univ : Finset (bCanonicalOccupiedPrefixes leaves p)) (point p) a
            (fun k _=>hpoint p h.1 k) (hpoint p h.1 a) B hB (i:=(n:ℝ)) hR hJ hc hsmall g l (threshold g p)
          rw [hsum] at H
          exact ⟨by push_cast; exact H v w hv.1 hd',by push_cast; exact H (-v) (-w) hv.2 hdn⟩
        · simp [good,h] }
  have hMeas (n:ℕ) (j:SuffixAnchorIndex d) : MeasurableSet (good n j) := by
    by_cases h : valid j
    · rw [show good n j=_ from dif_pos h]
      let p := j.1.1
      let a : bCanonicalOccupiedPrefixes leaves p := ⟨j.2,h.2.2⟩
      let W := directionTestWidth R σ J n j.1.1
      let T₀ := threshold (j.1.1-j.1.2.1) j.1.1
      let r := B*(2:ℝ)^(-((j.1.1-j.1.2.1:ℕ):ℝ))
      have hBcont : ContinuousOn (retainedAngular Ψ) U :=
        continuous_snd.comp_continuousOn (contDiffOn_actualRetainedPair hU hΨ).continuousOn
      have hcont (k:bCanonicalOccupiedPrefixes leaves p) :
          Continuous (fun w:DirectionSphere E=>retainedPhysicalB Ψ e (point p) w k) := by
        unfold retainedPhysicalB
        refine continuous_const.smul (hBcont.comp_continuous
          (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)) ?_)
        intro w
        exact hdom e he w w.property _ (hpoint p h.1 k)
      have hcontNeg (k:bCanonicalOccupiedPrefixes leaves p) :
          Continuous (fun w:DirectionSphere E=>retainedPhysicalB Ψ e (point p) (-w) k) := by
        change Continuous (fun w:DirectionSphere E=>e • retainedAngular Ψ (e,(-(w:E),point p k)))
        refine continuous_const.smul (hBcont.comp_continuous
          (continuous_const.prodMk (continuous_subtype_val.neg.prodMk continuous_const)) ?_)
        intro w
        exact hdom e he (-w:DirectionSphere E) (-w:DirectionSphere E).property _ (hpoint p h.1 k)
      have hCount : Measurable (fun w:DirectionSphere E=>
          retainedPhysicalParallelCount Finset.univ Ψ e (point p) a r W w) := by
        unfold retainedPhysicalParallelCount parallelTestCount
        exact Finset.measurable_sum _ (fun k hk=>measurable_const.indicator
          (((hcont k).sub (hcont a)).norm.measurable measurableSet_Iic))
      have hCount' : Measurable (fun w:DirectionSphere E=>
          retainedPhysicalParallelCount Finset.univ Ψ e (point p) a r W (-w)) := by
        unfold retainedPhysicalParallelCount parallelTestCount
        exact Finset.measurable_sum _ (fun k hk=>measurable_const.indicator
          (((hcontNeg k).sub (hcontNeg a)).norm.measurable measurableSet_Iic))
      exact (measurableSet_le hCount measurable_const).inter (measurableSet_le hCount' measurable_const)
    · simp [good,h]
  refine ⟨F,fun _=>rfl,hMeas,?_⟩
  intro n p l hp hl j
  change good n ((p,l,false),j.val)=_
  have h : valid ((p,l,false),j.val) := ⟨hp,hl,j.property⟩
  rw [show good n ((p,l,false),j.val)=_ from dif_pos h]
  dsimp only
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,div_eq_mul_inv]
end
end Falconer
