import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Floor.Semiring

/-! Quantitative transverse covering, conditional on the local frozen
square map. The curved geometric derivative estimates are separate
inputs; the counting and measure exponent are actual finite sums. -/
open Set MeasureTheory Metric
open scoped ENNReal BigOperators

namespace Falconer
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem plate_frozen_inverse_distance
    (f : E → F) (D : E →L[ℝ] F) {a : ℝ} (_ha : 0 < a)
    (hD : ∀ v : E, a * ‖v‖ ≤ ‖D v‖)
    (x y : E)
    (hTaylor : ‖(f x - f y) - D (x-y)‖ ≤ (a/2)*‖x-y‖) :
    (a/2)*dist x y ≤ dist (f x) (f y) := by
  rw [dist_eq_norm,dist_eq_norm]
  have ht := norm_sub_le (f x-f y) ((f x-f y)-D (x-y))
  have he : (f x-f y) - ((f x-f y)-D (x-y)) = D (x-y) := by abel
  rw [he] at ht
  linarith [hD (x-y)]

theorem plate_frozen_preimage_diameter
    (f : E → F) (D : E →L[ℝ] F) (U V : Set E)
    {a r C : ℝ} (ha : 0 < a)
    (hD : ∀ v : E, a * ‖v‖ ≤ ‖D v‖)
    (hTaylor : ∀ x ∈ U, ∀ y ∈ U,
      ‖(f x-f y)-D (x-y)‖ ≤ (a/2)*‖x-y‖)
    (hV : V ⊆ U)
    (hbox : ∀ x ∈ V, ∀ y ∈ V, dist (f x) (f y) ≤ C*r) :
    ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ 2*C*r/a := by
  intro x hx y hy
  have hh := (plate_frozen_inverse_distance f D ha hD x y
    (hTaylor x (hV hx) y (hV hy))).trans (hbox x hx y hy)
  apply (le_div_iff₀ ha).mpr
  linarith

theorem plate_transverse_radius {r c C α : ℝ} (hr : 0 < r) (hc : 0 < c) :
    2*C*r/(c*r^α) = (2*C/c)*r^(1-α) := by
  rw [Real.rpow_sub hr, Real.rpow_one]
  field_simp [hc.ne', (Real.rpow_pos_of_pos hr α).ne']

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A set of controlled diameter fits in a ball centered at one of its
actual members. The empty set case does not require choosing an anchor. -/
theorem plate_diameter_measure_le (μ : Measure X) (S : Set X)
    {r H : ℝ} (_hH : 0 ≤ H)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r)
    (hF : ∀ z, μ (closedBall z r) ≤ ENNReal.ofReal H) :
    μ S ≤ ENNReal.ofReal H := by
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    exact (measure_mono (fun x hx => mem_closedBall.mpr (hdiam x hx z hz))).trans (hF z)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact zero_le _

theorem plate_finite_double_cover (μ : Measure X) {I J : Type*}
    (A : Finset I) (B : I → Finset J) (S : I → J → Set X)
    (T : Set X) {r H : ℝ} (hH : 0 ≤ H) (n : ℕ)
    (hn : ∀ i ∈ A, (B i).card ≤ n)
    (hcover : T ⊆ ⋃ i ∈ A, ⋃ j ∈ B i, S i j)
    (hdiam : ∀ i ∈ A, ∀ j ∈ B i, ∀ x ∈ S i j, ∀ y ∈ S i j,
      dist x y ≤ r)
    (hF : ∀ z, μ (closedBall z r) ≤ ENNReal.ofReal H) :
    μ T ≤ (A.card : ℝ≥0∞) * (n : ℝ≥0∞) * ENNReal.ofReal H := by
  calc
    μ T ≤ μ (⋃ i ∈ A, ⋃ j ∈ B i, S i j) := measure_mono hcover
    _ ≤ ∑ i ∈ A, μ (⋃ j ∈ B i, S i j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ A, ∑ j ∈ B i, μ (S i j) := Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ A, ∑ j ∈ B i, ENNReal.ofReal H :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        plate_diameter_measure_le μ (S i j) hH (hdiam i hi j hj) hF
    _ ≤ ∑ _i ∈ A, (n : ℝ≥0∞) * ENNReal.ofReal H := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_right' (by exact_mod_cast hn i hi) _
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

/-- The power of the source-ball count, target-box count, and Frostman
mass combine exactly; there is no extra cost for a chosen reference plane. -/
theorem plate_transverse_power {r A B K C s d k α : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) :
    (A*r^(-d*α))*(B*r^(-(k-1)))*(K*(C*r^(1-α))^s) =
      (A*B*K*C^s)*r^(s-k+1-(s+d)*α) := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  calc
    _ = (A*B*K*C^s) * ((r^(-d*α)*r^(-(k-1)))*r^((1-α)*s)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 2
      ring

theorem plate_transverse_exponent_relax {r s d k α : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : s ≤ d) (hα : 0 ≤ α) :
    r^(s-k+1-(s+d)*α) ≤ r^(s-k+1-2*d*α) := by
  apply Real.rpow_le_rpow_of_exponent_ge hr hr1
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hα]

/-- Actual finite source-ball and target-box families satisfying the
geometric diameter bound give the asserted transverse Frostman loss. -/
theorem plate_transverse_count_mass
    (μ : Measure X) {I J : Type*}
    (A : Finset I) (B : I → Finset J) (S : I → J → Set X)
    (T : Set X) (n : ℕ)
    {r K C P Q s d k α : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hP : (A.card : ℝ) ≤ P*r^(-d*α))
    (hQ : (n : ℝ) ≤ Q*r^(-(k-1)))
    (hn : ∀ i ∈ A, (B i).card ≤ n)
    (hcover : T ⊆ ⋃ i ∈ A, ⋃ j ∈ B i, S i j)
    (hdiam : ∀ i ∈ A, ∀ j ∈ B i, ∀ x ∈ S i j, ∀ y ∈ S i j,
      dist x y ≤ C*r^(1-α))
    (hF : ∀ z, μ (closedBall z (C*r^(1-α))) ≤
      ENNReal.ofReal (K*(C*r^(1-α))^s)) :
    μ T ≤ ENNReal.ofReal ((P*Q*K*C^s)*r^(s-k+1-(s+d)*α)) := by
  have hFnon : 0 ≤ K*(C*r^(1-α))^s := by positivity
  have hPn : 0 ≤ P*r^(-d*α) := (Nat.cast_nonneg _).trans hP
  have hQn : 0 ≤ Q*r^(-(k-1)) := (Nat.cast_nonneg _).trans hQ
  apply (plate_finite_double_cover μ A B S T hFnon n hn hcover hdiam hF).trans
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (A.card : ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (A.card : ℝ)*(n : ℝ)),
    ← plate_transverse_power hr hC]
  apply ENNReal.ofReal_le_ofReal
  gcongr

/-- The finite pieces can be instantiated as actual inverse images of
target boxes within the source balls. The frozen derivative estimate
is used only locally, not across different anchor choices. -/
theorem plate_transverse_frozen_cover_mass
    [MeasurableSpace E] (μ : Measure E) {I J : Type*}
    (A : Finset I) (B : I → Finset J) (U : I → Set E)
    (V : I → J → Set F) (f : I → E → F) (D : I → E →L[ℝ] F)
    (T : Set E) (n : ℕ)
    {r K C c P Q s d k α : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hc : 0 < c) (hK : 0 ≤ K)
    (hP : (A.card : ℝ) ≤ P*r^(-d*α))
    (hQ : (n : ℝ) ≤ Q*r^(-(k-1)))
    (hn : ∀ i ∈ A, (B i).card ≤ n)
    (hcover : T ⊆ ⋃ i ∈ A, ⋃ j ∈ B i, U i ∩ (f i) ⁻¹' V i j)
    (hD : ∀ i ∈ A, ∀ v : E, (c*r^α)*‖v‖ ≤ ‖D i v‖)
    (hTaylor : ∀ i ∈ A, ∀ x ∈ U i, ∀ y ∈ U i,
      ‖(f i x-f i y)-D i (x-y)‖ ≤ ((c*r^α)/2)*‖x-y‖)
    (hbox : ∀ i ∈ A, ∀ j ∈ B i, ∀ u ∈ V i j, ∀ v ∈ V i j,
      dist u v ≤ C*r)
    (hF : ∀ z, μ (closedBall z ((2*C/c)*r^(1-α))) ≤
      ENNReal.ofReal (K*((2*C/c)*r^(1-α))^s)) :
    μ T ≤ ENNReal.ofReal ((P*Q*K*(2*C/c)^s)*r^(s-k+1-(s+d)*α)) := by
  apply plate_transverse_count_mass μ A B (fun i j => U i ∩ (f i) ⁻¹' V i j) T n
    hr (by positivity) hK hP hQ hn hcover _ hF
  intro i hi j hj x hx y hy
  rw [← plate_transverse_radius hr hc]
  exact plate_frozen_preimage_diameter (f i) (D i) (U i) (U i ∩ (f i) ⁻¹' V i j)
    (by positivity) (hD i hi) (hTaylor i hi) Set.inter_subset_left
    (fun x hx y hy => hbox i hi j hj _ hx.2 _ hy.2) x hx y hy

/-- A concrete half-open grid of the free coordinates: the endpoint M
is included because we use floor(M/r)+1 cells in each coordinate. -/
def plateFreeGrid (m : ℕ) (r M : ℝ) :
    Finset (Fin m → Fin (⌊M/r⌋₊+1)) := Finset.univ

def plateFreeBox {m : ℕ} (r M : ℝ) (i : Fin m → Fin (⌊M/r⌋₊+1)) :
    Set (Fin m → ℝ) :=
  {x | ∀ j, ((i j : ℕ):ℝ)*r ≤ x j ∧ x j < (((i j : ℕ):ℝ)+1)*r}

theorem plateFreeBox_cover (m : ℕ) {r M : ℝ}
    (hr : 0 < r) {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ M) :
    ∃ i ∈ plateFreeGrid m r M, x ∈ plateFreeBox r M i := by
  let i : Fin m → Fin (⌊M/r⌋₊+1) := fun j =>
    ⟨⌊x j/r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hx j).2 hr.le))⟩
  refine ⟨i, Finset.mem_univ _, ?_⟩
  intro j
  have hl := Nat.floor_le (div_nonneg (hx j).1 hr.le)
  have hu := Nat.lt_floor_add_one (x j/r)
  exact ⟨(le_div_iff₀ hr).mp hl,(div_lt_iff₀ hr).mp hu⟩

theorem plateFreeBox_diameter {m : ℕ} {r M : ℝ} (hr : 0 ≤ r)
    (i : Fin m → Fin (⌊M/r⌋₊+1)) {x y : Fin m → ℝ}
    (hx : x ∈ plateFreeBox r M i) (hy : y ∈ plateFreeBox r M i) :
    dist x y ≤ r := by
  apply (dist_pi_le_iff hr).mpr
  intro j
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [(hx j).1,(hx j).2,(hy j).1,(hy j).2]

theorem plateFreeGrid_card (m : ℕ) {r M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hM : 0 ≤ M) :
    ((plateFreeGrid m r M).card : ℝ) ≤ (M+1)^m*r^(-(m:ℝ)) := by
  have h := Nat.floor_le (div_nonneg hM hr.le)
  have h' : ((⌊M/r⌋₊+1:ℕ):ℝ) ≤ (M+1)/r := by
    push_cast
    apply (le_div_iff₀ hr).mpr
    have h'' := (le_div_iff₀ hr).mp h
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((⌊M/r⌋₊+1:ℕ):ℝ)) h' m
  simp only [plateFreeGrid,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at *
  rw [div_pow,div_eq_mul_inv] at hp
  rw [Real.rpow_neg hr.le,Real.rpow_natCast]
  exact hp

/-- The constrained block of the square map stays in one thin box.
Only the free coordinates are subdivided, with no extra count for the
constrained coordinates. -/
theorem plateTarget_product_box_cover
    {Z : Type*} [PseudoMetricSpace Z] (m : ℕ) (W : Set Z)
    {r M : ℝ} (hr : 0 < r) (z : Z × (Fin m → ℝ))
    (hz : z.1 ∈ W) (hfree : ∀ j, 0 ≤ z.2 j ∧ z.2 j ≤ M) :
    z ∈ ⋃ i ∈ plateFreeGrid m r M, W ×ˢ plateFreeBox r M i := by
  obtain ⟨i,hi,hx⟩ := plateFreeBox_cover m hr hfree
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,⟨hz,hx⟩⟩⟩

theorem plateTarget_product_box_diameter
    {Z : Type*} [PseudoMetricSpace Z] {m : ℕ} (W : Set Z)
    {r M C : ℝ} (hr : 0 ≤ r)
    (i : Fin m → Fin (⌊M/r⌋₊+1))
    (hW : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ C*r)
    {x y : Z × (Fin m → ℝ)}
    (hx : x ∈ W ×ˢ plateFreeBox r M i)
    (hy : y ∈ W ×ˢ plateFreeBox r M i) :
    dist x y ≤ max C 1 * r := by
  rw [Prod.dist_eq,max_le_iff]
  constructor
  · exact (hW x.1 hx.1 y.1 hy.1).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hr)
  · exact (plateFreeBox_diameter hr i hx.2 hy.2).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_right C 1) hr)

/-- Exactly the same bounded-coordinate grid provides the source count
at the coarser scale c r^α, including the zero free-dimension case. -/
theorem plateSource_scale_count (m : ℕ) {r c M α : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hM : 0 ≤ M) (hα : 0 ≤ α) :
    ((plateFreeGrid m (c*r^α) M).card : ℝ) ≤
      ((M+1)^m*c^(-(m:ℝ)))*r^(-(m:ℝ)*α) := by
  have hscale : c*r^α ≤ 1 := mul_le_one₀ hc1 (Real.rpow_nonneg hr.le _)
    (Real.rpow_le_one hr.le hr1 hα)
  apply (plateFreeGrid_card m (by positivity : 0 < c*r^α) hscale hM).trans_eq
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  rw [mul_assoc]
  congr 2
  ring

end
end Falconer
