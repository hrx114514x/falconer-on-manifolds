import Falconer.ActualRetainedWitnessCount
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-! ## Actual two-test direction buffers
The event inclusion is pointwise and preserves the original set of occupied
centres or the original full conditional product measure. The good set need
not be closed or measurable for the closed-buffer conclusion. -/

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer

noncomputable def directionTestWidth (R σ J i : ℝ) (j : ℕ) : ℝ :=
  (2-i/J) * (2:ℝ)^(-(j:ℝ)) * R^(500*σ)

theorem directionTestWidth_gap (R σ J i : ℝ) (j : ℕ) (hJ : J ≠ 0) :
    directionTestWidth R σ J i j - directionTestWidth R σ J (i+1) j =
      (2:ℝ)^(-(j:ℝ)) * R^(500*σ) / J := by
  unfold directionTestWidth
  field_simp
  ring

noncomputable def directionTestScale (R σ : ℝ) (l : ℕ) : ℝ :=
  max 1 ((2:ℝ)^(l:ℝ) * R^(-50*σ))

theorem directionTestScale_pos (R σ : ℝ) (l : ℕ) :
    0 < directionTestScale R σ l :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- The cap displacement times the coarse spatial scale is bounded by
the fine scale times the slack R^(50σ), including the max(1,·) case. -/
theorem directionTest_scale_ratio {R σ : ℝ} (hR : 0 < R)
    (g l : ℕ) :
    (2:ℝ)^(-(g:ℝ)) / directionTestScale R σ l ≤
      (2:ℝ)^(-((g+l:ℕ):ℝ)) * R^(50*σ) := by
  have hden : 0 < (2:ℝ)^(l:ℝ) * R^(-50*σ) := by positivity
  calc
    _ ≤ (2:ℝ)^(-(g:ℝ)) / ((2:ℝ)^(l:ℝ) * R^(-50*σ)) :=
      div_le_div_of_nonneg_left (by positivity) hden (le_max_right _ _)
    _ = _ := by
      rw [div_mul_eq_div_div, ← Real.rpow_sub (by norm_num : (0:ℝ)<2),
        div_eq_mul_inv, ← Real.rpow_neg hR.le]
      push_cast
      congr 2 <;> ring

/-- A single explicit large-R inequality supplies the width margin at
every level and every descriptor length. -/
theorem directionTest_largeR_margin {R σ J c K : ℝ}
    (hR : 0 < R) (hJ : 0 < J)
    (hlarge : 4*c*K*J ≤ R^(450*σ)) :
    4*c*K*R^(50*σ) ≤ R^(500*σ)/J := by
  apply (le_div_iff₀ hJ).2
  calc
    _ = (4*c*K*J)*R^(50*σ) := by ring
    _ ≤ R^(450*σ)*R^(50*σ) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring

theorem directionTest_drift_margin {R σ J c K : ℝ} (hR : 0 < R)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hJ : 0 < J)
    (hsmall : 4*c*K*R^(50*σ) ≤ R^(500*σ)/J) (g l : ℕ) (i : ℝ) :
    K*(2:ℝ)^(-(g:ℝ))*(4*c/directionTestScale R σ l) ≤
      directionTestWidth R σ J i (g+l) - directionTestWidth R σ J (i+1) (g+l) := by
  rw [directionTestWidth_gap _ _ _ _ _ hJ.ne']
  calc
    _ = (4*c*K)*((2:ℝ)^(-(g:ℝ))/directionTestScale R σ l) := by ring
    _ ≤ (4*c*K)*((2:ℝ)^(-((g+l:ℕ):ℝ))*R^(50*σ)) :=
      mul_le_mul_of_nonneg_left (directionTest_scale_ratio hR g l) (by positivity)
    _ = (2:ℝ)^(-((g+l:ℕ):ℝ))*(4*c*K*R^(50*σ)) := by ring
    _ ≤ (2:ℝ)^(-((g+l:ℕ):ℝ))*(R^(500*σ)/J) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring

section Events
variable {Ω X E : Type*} [PseudoMetricSpace Ω] [NormedAddCommGroup E]

/-- The narrower event at the new direction is contained in the wider
event at the original direction, even exactly at either threshold. -/
theorem directionTest_event_subset (F : Ω → X → E) {u v : Ω}
    (A : Set X) {W w ε : ℝ}
    (hgap : ε ≤ W-w)
    (hdrift : ∀ x ∈ A, ‖F u x-F v x‖ ≤ ε) :
    {x ∈ A | ‖F v x‖ ≤ w} ⊆ {x ∈ A | ‖F u x‖ ≤ W} := by
  rintro x ⟨hx, hnorm⟩
  refine ⟨hx, ?_⟩
  calc
    ‖F u x‖ = ‖(F u x-F v x)+F v x‖ := by rw [sub_add_cancel]
    _ ≤ ‖F u x-F v x‖ + ‖F v x‖ := norm_add_le _ _
    _ ≤ W := by linarith [hdrift x hx]

theorem directionTest_pairMass_le [MeasurableSpace X]
    (μ : Measure X) (F : Ω → X → E) {u v : Ω}
    (A : Set X) {W w ε : ℝ}
    (hgap : ε ≤ W-w)
    (hdrift : ∀ x ∈ A, ‖F u x-F v x‖ ≤ ε) :
    μ {x ∈ A | ‖F v x‖ ≤ w} ≤ μ {x ∈ A | ‖F u x‖ ≤ W} :=
  measure_mono (directionTest_event_subset F A hgap hdrift)

/-- A fixed occupied-centre label set; no directional recounting of the
spatial cutoff and no change of the count threshold. -/
theorem directionTest_parallelCount_le (s : Finset X) (F : Ω → X → E)
    {u v : Ω} {W w ε : ℝ} (hgap : ε ≤ W-w)
    (hdrift : ∀ x ∈ s, ‖F u x-F v x‖ ≤ ε) :
    parallelTestCount s (fun x => {ω | ‖F ω x‖ ≤ w}) v ≤
      parallelTestCount s (fun x => {ω | ‖F ω x‖ ≤ W}) u := by
  classical
  rw [parallelTestCount_eq, parallelTestCount_eq]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hs, ?_⟩
  exact (directionTest_event_subset F (↑s : Set X) hgap
    (fun y hy => hdrift y hy) ⟨hs,hn⟩).2

end Events

section Buffer
variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Nonempty guard matters since Lean's real infDist to the empty set
is zero. This closed enhancement needs no measurable choice. -/
def directionClosedBuffer (G : Set Ω) (r : ℝ) : Set Ω :=
  {u | G.Nonempty ∧ infDist u G ≤ r}

def directionOpenBuffer (G : Set Ω) (r : ℝ) : Set Ω :=
  {u | ∃ v ∈ G, dist u v < r}

theorem directionOpenBuffer_open (G : Set Ω) (r : ℝ) :
    IsOpen (directionOpenBuffer G r) := by
  have heq : directionOpenBuffer G r = ⋃ v ∈ G, ball v r := by
    ext u
    simp [directionOpenBuffer, mem_ball]
  rw [heq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem directionClosedBuffer_empty (r : ℝ) :
    directionClosedBuffer (∅ : Set Ω) r = ∅ := by
  ext u
  simp [directionClosedBuffer]

theorem directionOpenBuffer_empty (r : ℝ) :
    directionOpenBuffer (∅ : Set Ω) r = ∅ := by
  ext u
  simp [directionOpenBuffer]

theorem directionClosedBuffer_closed (G : Set Ω) (r : ℝ) :
    IsClosed (directionClosedBuffer G r) := by
  by_cases h : G.Nonempty
  · have heq : directionClosedBuffer G r = {u | infDist u G ≤ r} := by
      ext u; simp [directionClosedBuffer,h]
    rw [heq]
    exact isClosed_le (continuous_infDist_pt G) continuous_const
  · have heq : G = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [heq,directionClosedBuffer_empty]
    exact isClosed_empty

/-- The approximate witness in a 4r open ball handles nonclosed good
sets and directions exactly at the 3r closed buffer boundary. -/
theorem directionClosedBuffer_subset {G H : Set Ω} {r : ℝ}
    (hr : 0 < r)
    (h : ∀ u ∈ G, ∀ v, dist v u < 4*r → v ∈ H) :
    directionClosedBuffer G (3*r) ⊆ H := by
  rintro v ⟨hne,hv⟩
  obtain ⟨u,hu,hd⟩ := (infDist_lt_iff hne).mp
    (show infDist v G < 4*r by linarith)
  exact h u hu v hd

theorem directionClosedBuffer_support {G : Set Ω} {r : ℝ} {u v : Ω}
    (hv : v ∈ directionOpenBuffer G (2*r)) (huv : dist u v ≤ r) :
    u ∈ directionClosedBuffer G (3*r) := by
  obtain ⟨w,hw,hd⟩ := hv
  refine ⟨⟨w,hw⟩,(infDist_le_dist_of_mem hw).trans ?_⟩
  linarith [dist_triangle u v w]

theorem directionClosedBuffer_closure_support {G A : Set Ω} {r : ℝ}
    (hA : ∀ u ∈ A, ∃ v ∈ directionOpenBuffer G (2*r), dist u v ≤ r) :
    closure A ⊆ directionClosedBuffer G (3*r) := by
  apply closure_minimal _ (directionClosedBuffer_closed G (3*r))
  intro u hu
  obtain ⟨v,hv,h⟩ := hA u hu
  exact directionClosedBuffer_support hv h

end Buffer

section ActualTests
variable {Ω E : Type*} [PseudoMetricSpace Ω] [NormedAddCommGroup E]

/-- The parallel test uses only the original fixed spatial candidate set,
and tracks the change of the difference of B values, not the individual
B values. The supplied mixed derivative estimate is expressed as a
Lipschitz drift on that fixed centre family. -/
theorem directionParallel_good_buffer {L : Type*} (s : Finset L)
    (B : Ω → L → E) (a : L) {R σ J c K i : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hJ : 0 < J) (hK : 0 ≤ K)
    (hsmall : 4*c*K*R^(50*σ) ≤ R^(500*σ)/J)
    (g l : ℕ) (T : ℝ≥0∞)
    (hdrift : ∀ u v : Ω, ∀ x ∈ s,
      ‖(B u x-B u a)-(B v x-B v a)‖ ≤ K*(2:ℝ)^(-(g:ℝ))*dist v u) :
    directionClosedBuffer
      {u | parallelTestCount s (fun x => {ω | ‖B ω x-B ω a‖ ≤
        directionTestWidth R σ J i (g+l)}) u ≤ T}
      (3*(c/directionTestScale R σ l)) ⊆
      {v | parallelTestCount s (fun x => {ω | ‖B ω x-B ω a‖ ≤
        directionTestWidth R σ J (i+1) (g+l)}) v ≤ T} := by
  apply directionClosedBuffer_subset (div_pos hc (directionTestScale_pos R σ l))
  intro u hu v huv
  simp only [mem_setOf_eq] at hu ⊢
  apply le_trans _ hu
  apply directionTest_parallelCount_le s (F := fun ω x => B ω x-B ω a)
    (ε := K*(2:ℝ)^(-(g:ℝ))*(4*c/directionTestScale R σ l))
    (directionTest_drift_margin hR hc.le hK hJ hsmall g l i)
  intro x hx
  apply (hdrift u v x hx).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert huv.le using 1 <;> ring

/-- For the projection test use one fixed full conditional product
measure, retaining both the original cell and its threshold. -/
theorem directionProjection_good_buffer {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) (F : Ω → X → E)
    {R σ J c K i : ℝ} (hR : 0 < R) (hc : 0 < c) (hJ : 0 < J)
    (hK : 0 ≤ K) (hsmall : 4*c*K*R^(50*σ) ≤ R^(500*σ)/J)
    (p l : ℕ) (T : ℝ≥0∞)
    (hdrift : ∀ u v : Ω, ∀ x ∈ A,
      ‖F u x-F v x‖ ≤ K*(2:ℝ)^(-(p:ℝ))*dist v u) :
    directionClosedBuffer
      {u | μ {x ∈ A | ‖F u x‖ ≤ directionTestWidth R σ J i (p+l)} ≤ T}
      (3*(c/directionTestScale R σ l)) ⊆
      {v | μ {x ∈ A | ‖F v x‖ ≤ directionTestWidth R σ J (i+1) (p+l)} ≤ T} := by
  apply directionClosedBuffer_subset (div_pos hc (directionTestScale_pos R σ l))
  intro u hu v huv
  simp only [mem_setOf_eq] at hu ⊢
  apply le_trans _ hu
  apply directionTest_pairMass_le μ F A
    (ε := K*(2:ℝ)^(-(p:ℝ))*(4*c/directionTestScale R σ l))
    (directionTest_drift_margin hR hc.le hK hJ hsmall p l i)
  intro x hx
  apply (hdrift u v x hx).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert huv.le using 1 <;> ring

end ActualTests

/-- The covector drift is bounded by the operator norm times the actual
spatial pair separation. The measure in the resulting test is literally
the product of the full conditional measure, not a direction-dependent
restriction or a normalized class measure. -/
theorem directionProjection_covector_buffer
    {Ω V : Type*} [PseudoMetricSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] (μ : Measure V) (Q : Set V)
    (D : Ω → V →L[ℝ] ℝ) {R σ J c K C i : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hJ : 0 < J) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hsmall : 4*c*(K*C)*R^(50*σ) ≤ R^(500*σ)/J)
    (p l : ℕ) (T : ℝ≥0∞)
    (hD : ∀ u v, ‖D u-D v‖ ≤ K*dist v u)
    (hdiam : ∀ x ∈ Q, ∀ y ∈ Q, ‖x-y‖ ≤ C*(2:ℝ)^(-(p:ℝ))) :
    directionClosedBuffer
      {u | (μ.prod μ) {xy ∈ Q ×ˢ Q | |D u (xy.1-xy.2)| ≤
        directionTestWidth R σ J i (p+l)} ≤ T}
      (3*(c/directionTestScale R σ l)) ⊆
      {v | (μ.prod μ) {xy ∈ Q ×ˢ Q | |D v (xy.1-xy.2)| ≤
        directionTestWidth R σ J (i+1) (p+l)} ≤ T} := by
  have h := directionProjection_good_buffer (i := i) (μ.prod μ) (Q ×ˢ Q)
    (fun u (xy : V × V) => D u (xy.1-xy.2))
    hR hc hJ (mul_nonneg hK hC) hsmall p l T ?_
  · simpa only [Real.norm_eq_abs] using h
  · intro u v xy hxy
    calc
      ‖D u (xy.1-xy.2)-D v (xy.1-xy.2)‖ =
          ‖(D u-D v) (xy.1-xy.2)‖ := by rw [ContinuousLinearMap.sub_apply]
      _ ≤ ‖D u-D v‖ * ‖xy.1-xy.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K*dist v u)*(C*(2:ℝ)^(-(p:ℝ))) :=
        mul_le_mul (hD u v) (hdiam _ hxy.1 _ hxy.2) (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem directionParallel_reversal {Ω X E : Type*} [NormedAddCommGroup E]
    (s : Finset X) (F : Ω → X → E) (τ : Ω → Ω) (W : ℝ)
    (hF : ∀ u x, F (τ u) x = -F u x) (u : Ω) :
    parallelTestCount s (fun x => {ω | ‖F ω x‖ ≤ W}) (τ u) =
      parallelTestCount s (fun x => {ω | ‖F ω x‖ ≤ W}) u := by
  classical
  simp only [parallelTestCount, Set.indicator, mem_setOf_eq,hF,norm_neg]

theorem directionProjection_reversal {Ω X E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace X] (μ : Measure X) (F : Ω → X → E)
    (A : Set X) (τ : Ω → Ω) (W : ℝ)
    (hF : ∀ u x, F (τ u) x = -F u x) (u : Ω) :
    μ {x ∈ A | ‖F (τ u) x‖ ≤ W} = μ {x ∈ A | ‖F u x‖ ≤ W} := by
  simp only [hF,norm_neg]

end Falconer
