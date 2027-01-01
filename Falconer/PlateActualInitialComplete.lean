import Falconer.PlateActualEventGap
import Falconer.PlateActualDirectionPayment
import Falconer.PlateActualEventLabels
import Falconer.PlateActualDiffusePair
import Falconer.PlateActualCoarseCaps

/-! The initial loss is a single batch of stage-tagged certificates.
Both members of a transverse pair may come from distinct depths. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators Topology
open Filter
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- Actual cross-stage pair payment. The same geometric labels and
fixed original laws are used at every stage. All actual row bands are
widened to the common (r) before applying the transverse estimate. -/
theorem plateActualInitialPayment
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hLog : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ A ≥ (0:ℝ), ∀ (Y : Set E) (M c R r α s L : ℝ) (k : ℕ) (η : Measure E)
      [IsProbabilityMeasure η],
      Convex ℝ Y → (∀ y ∈ D.carrier, coord.symm y ∈ Y) →
      (∀ x ∈ C.carrier, ∀ y ∈ Y, (coord.symm x,y) ∈ K) →
      Y ⊆ closedBall 0 R →
      1 ≤ k → 0 < M → 0 < c → max 1 M*(A*c) ≤ 1/(4*(2*M+2)) →
      0 ≤ R → 0 < r → r ≤ 1 → 0 ≤ α → 0 ≤ L → s ≤ (Module.finrank ℝ E:ℝ) →
      (∀ y ρ, 0 ≤ ρ → η (closedBall y ρ) ≤ ENNReal.ofReal (L*ρ^s)) →
      ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
      (I : Finset ℕ) (depth J : ℕ → ℕ)
      (G F : ℕ → Finset (PlateAddr d × PlateAddr d)),
      (∀ n ∈ I, plateDepth (depth n) (G n)) →
      ∀ (ev : ℕ → PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d)))
      (M₀ L₀ : ℝ) (τ : ℕ → ℝ), 0 ≤ L₀ →
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
          L₀*max (dist x x') (dist y y')) →
      (∀ n ∈ I, ∀ a, PlateRowTrace (D.plateCellWeight (η.map coord))
        (D.plateHitPattern (depth n) (fun H : ActualRankLabel E k =>
          plateGridRepBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ (depth n) a H.1))
        (τ n) (plateRow (G n) a) (ev n a) (plateRow (F n) a)) →
      (∀ n ∈ I, (M₀+L₀*C.side+L₀*D.side)/2^(depth n) ≤ r) →
      ∀ (V : PlateEventLabel d d (ActualRankLabel E k) → (Fin d → ℝ) → ActualRankLabel E k),
      (∀ i, Measurable (fun y => plateAmbientProj (V i y).1)) →
      (∀ i y, y ∈ D.carrier →
        ∃ T : E ≃L[ℝ] E,
          T.toContinuousLinearMap = plateActualSpatialD Log
            (coord.symm (C.descend i.1).origin,coord.symm y) ∧
          ‖T.symm.toContinuousLinearMap‖ ≤ M ∧
          plateAmbientProj (V i y).1 = plateOrthProj (plateActualTangent i.2.1.1 T)) →
      ∀ (Rrad : ℝ) (Mcap : ℝ≥0∞), Mcap ≠ ⊤ →
      (∀ n ∈ I, ∀ a, (ev n a).length ≤ J n) →
      (∀ y ∈ D.carrier, ∀ H : ActualRankLabel E k,
        μ (plateGridDirectionBand
          (fun p => Log (coord.symm p.1,coord.symm p.2)) y H.1 (Rrad+r^α)) ≤ Mcap) →
      (∀ n ∈ I, ∀ i ∈ plateEventLabels (G n) (ev n), ∀ y x, (y,x) ∈ plateEventRelation C D i →
        ‖plateGridUnitLog (fun p => Log (coord.symm p.1,coord.symm p.2)) y x -
          plateAmbientProj (V i y).1
            (plateGridUnitLog (fun p => Log (coord.symm p.1,coord.symm p.2)) y x)‖ ≤ Rrad) →
      ((η.map coord).prod μ) (plateBatchRelation C D G ev I) ≤
      Mcap + (((∑ n ∈ I, J n : ℕ):ℝ≥0∞)*(∑ n ∈ I, J n : ℕ)*
        ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
          L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α)))^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hcost⟩ := plateActualEventGap_cost C D coord Log hU hLog hK hcK hsub
  refine ⟨A,hA,?_⟩
  intro Y M c R r α s L k η hη hY hYD hdom hball hk hM hc hsmall hR hr hr1 hα hL0 hs hfrost
    μ hμ I depth J G F hG ev M₀ L₀ τ hLip0 hLip htrace hwidth V hl hInv
    Rrad Mcap hMcap hJ hcap hres
  let ν := η.map coord
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  let logCoord := fun p : (Fin d → ℝ) × (Fin d → ℝ) => Log (coord.symm p.1,coord.symm p.2)
  let B := ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
          L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α))
  apply plateBatch_actual_direction_payment C D μ ν G ev I depth J hG hJ logCoord k
    (fun i => V i.2) (fun i => hl i.2) (r^α) Rrad (by positivity) B Mcap hMcap
  · intro x x' i hi j hj
    have hi' := (plateBatchLabels_mem G ev I i).mp ((plateBatchEndpointLabels_mem C G ev I x i).mp hi).1
    have hj' := (plateBatchLabels_mem G ev I j).mp ((plateBatchEndpointLabels_mem C G ev I x' j).mp hj).1
    exact hcost Y M c R r α s L k η hY hYD hdom hball hk hM hc hsmall
      hR hr hr1 hα hL0 hs hfrost _ hl i.2 j.2
      (fun y hy => plateActualEventBand_of_trace C D coord Log ν k (depth i.1)
        hLip0 hLip (G i.1) (F i.1) (ev i.1) (htrace i.1 hi'.1) (hwidth i.1 hi'.1) i.2 hi'.2 y hy)
      (fun y hy => plateActualEventBand_of_trace C D coord Log ν k (depth j.1)
        hLip0 hLip (G j.1) (F j.1) (ev j.1) (htrace j.1 hj'.1) (hwidth j.1 hj'.1) j.2 hj'.2 y hy)
      hInv x x'
  · exact hcap
  · intro i hi y x hxy
    have hi' := (plateBatchLabels_mem G ev I i).mp hi
    exact hres i.1 hi'.1 i.2 hi'.2 y x hxy


/-- The initial angular cap is controlled by the actual uniform
original-law unnormalized Log mass. Measure transport works even for an
arbitrary band: the coordinate equivalence is a measurable embedding. -/
theorem plateActualInitial_original_cap
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) (K Y : Set E) (ξ : Measure E)
    [IsProbabilityMeasure ξ] (k n : ℕ)
    (hfull : ξ Kᶜ = 0) (hYc : IsCompact Y)
    (hYD : ∀ y ∈ D.carrier, coord.symm y ∈ Y)
    {M A α Rrad gap : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hsize : ∀ y ∈ Y, ∀ x ∈ K, ‖Log (y,x)‖ ≤ M)
    (hwidth : Rrad+gap ≤ A*(2:ℝ)^(-α*n))
    (y : Fin d → ℝ) (hy : y ∈ D.carrier) (H : ActualRankLabel E k) :
    (ξ.map coord) (plateGridDirectionBand (fun p => Log (coord.symm p.1,coord.symm p.2))
      y H.1 (Rrad+gap)) ≤
      plateDiffuseMass ξ K (plateActualResidual Y k Log) (M*A) α n := by
  let Q := H.1.subtypeL.comp H.1.orthogonalProjection
  have hQ : Q ∈ plateOrthogonalParameter k := by
    rw [← H.2]
    exact plateOrthogonalParameter_contains H.1
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hYc
  letI : CompactSpace ↥(plateOrthogonalParameter (E:=E) k) :=
    isCompact_iff_compactSpace.mp (plateOrthogonalParameter_compact k)
  let p : PlateActualIndex Y k := (⟨coord.symm y,hYD y hy⟩,⟨Q,hQ⟩)
  have hme : MeasurableEmbedding coord := coord.toHomeomorph.measurableEmbedding
  rw [hme.map_apply]
  rw [← measure_inter_conull hfull, inter_comm]
  apply (measure_mono ?_).trans
    (plateDiffuseMass_bound ξ K (plateActualResidual Y k Log) (M*A) α n p)
  intro x hx
  refine ⟨hx.1,?_⟩
  have hunit : ‖H.1ᗮ.orthogonalProjection (plateGridUnitLog
      (fun p => Log (coord.symm p.1,coord.symm p.2)) y (coord x))‖ ≤ Rrad+gap := hx.2
  have hnorm := plateGridLogNorm_eq
    (fun p => Log (coord.symm p.1,coord.symm p.2)) H.1 y (coord x)
  simp only [plateGridLogNorm,ContinuousLinearEquiv.symm_apply_apply] at hnorm
  have hproj : ‖plateActualResidual Y k Log (p,x)‖ =
      ‖H.1ᗮ.orthogonalProjection (Log (coord.symm y,x))‖ := by
    change ‖Log (coord.symm y,x) - (H.1.orthogonalProjection (Log (coord.symm y,x)) : E)‖ = _
    rw [← plateAmbientProj_apply, plateGridUnitLog_residual_norm]
  rw [mem_setOf_eq, hproj, hnorm]
  calc
    _ ≤ ‖Log (coord.symm y,x)‖ * (A*(2:ℝ)^(-α*n)) :=
      mul_le_mul_of_nonneg_left (hunit.trans hwidth) (norm_nonneg _)
    _ ≤ M*(A*(2:ℝ)^(-α*n)) :=
      mul_le_mul_of_nonneg_right (hsize _ (hYD y hy) _ hx.1) (by positivity)
    _ = _ := by ring

/-- Widen every actual band in the initial batch to the first-depth
width, regardless of the later event depth. -/
theorem plateActualInitial_width {B : ℝ} (hB : 0 ≤ B) {start n : ℕ}
    (hn : start ≤ n) : B/2^n ≤ B*plateScale start := by
  rw [← plateGrid_scale_eq]
  calc
    _ ≤ B/2^start := div_le_div_of_nonneg_left hB (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
    _ = _ := by ring

/-- The exact delayed-batch certificate budget has the expected
polynomial-overhead count. Here stage (j) is implemented at depth
(j+1); the upper endpoint (J) really is the largest depth. -/
theorem plateActualInitial_count {b : ℝ} (hb : 0 ≤ b) (start J : ℕ) :
    ((∑ j ∈ Finset.Ico start J, ⌊1/(plateScale (j+1))^b⌋₊ : ℕ):ℝ)
      ≤ ((J:ℝ)+1)*(2:ℝ)^(b*J) := by
  push_cast
  calc
    _ ≤ ∑ _j ∈ Finset.Ico start J, (2:ℝ)^(b*J) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (Nat.floor_le (by unfold plateScale; positivity)).trans
      have ht : ((j+1:ℕ):ℝ) ≤ J := by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2)
      rw [one_div, ← Real.rpow_neg (by unfold plateScale; positivity : 0 ≤ plateScale (j+1))]
      unfold plateScale
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left ht hb]
    _ = ((Finset.Ico start J).card:ℝ)*(2:ℝ)^(b*J) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc : (Finset.Ico start J).card ≤ J :=
        (Finset.card_le_card (show Finset.Ico start J ⊆ Finset.range J from by
          intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).trans_eq (Finset.card_range _)
      have hc' : ((Finset.Ico start J).card:ℝ) ≤ J := by exact_mod_cast hc
      linarith


/-- One angular width controls the entire initial batch, even though
the actual reverse residual has a different constant from the
original Log row bands. -/
theorem plateActualInitial_angular_width {C W α : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (start : ℕ) :
    C*plateScale start + (W*plateScale start)^α ≤
      (C+W^α)*(2:ℝ)^(-α*start) := by
  have hp : 0 < plateScale start := by unfold plateScale; positivity
  have h1 : plateScale start ≤ 1 := by
    unfold plateScale
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hle := Real.rpow_le_rpow_of_exponent_ge hp h1 hα1
  rw [Real.rpow_one] at hle
  calc
    _ ≤ C*(plateScale start)^α + W^α*(plateScale start)^α := by
      rw [Real.mul_rpow hW hp.le]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hle hC) _
    _ = _ := by
      rw [← add_mul, plateScale, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 2
      ring

/-- The actual finite batch pair-charge tends to zero for a strict
exponential margin, with the enlarged first-depth band radius. No
new regularity of the measure is used in this numerical step. -/
theorem plateActualInitial_pair_charge_tendsto {α b a d W B : ℝ}
    (hα : 0 < α) (hb : 0 ≤ b) (hW : 0 < W) (hB : 0 ≤ B)
    (hgap : 0 < a-2*d*α-8*b/α) :
    Filter.Tendsto (fun start : ℕ =>
      (((∑ j ∈ Finset.Ico start (plateInitialEnd α start),
        ⌊1/(plateScale (j+1))^b⌋₊ : ℕ):ℝ)^2 *
        (B*(W*plateScale start)^(a-2*d*α))))
      Filter.atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=B*W^(a-2*d*α))).mul
    (plate_initial_batch_tendsto_zero hα hb hgap)
  simp only [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Filter.Eventually.of_forall (fun _ => by unfold plateScale; positivity)
  · filter_upwards with start
    have hc := plateActualInitial_count hb start (plateInitialEnd α start)
    have hp : 0 ≤ plateScale start := by unfold plateScale; positivity
    rw [Real.mul_rpow hW.le hp]
    calc
      _ ≤ (((plateInitialEnd α start:ℝ)+1)*(2:ℝ)^(b*plateInitialEnd α start))^2 *
        (B*(W^(a-2*d*α)* (plateScale start)^(a-2*d*α))) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)
      _ = _ := by
        rw [mul_pow]
        rw [show ((2:ℝ)^(b*plateInitialEnd α start))^2 = (2:ℝ)^(2*b*plateInitialEnd α start) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
          norm_num
          congr 1
          ring]
        ring

end
end FrostmanCube
end Falconer
