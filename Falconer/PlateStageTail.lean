import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed

/-! The numerical plate-removal stage accounting. The transverse estimate,
initial diffuse limit, and actual stage bounds are explicit inputs. -/
namespace Falconer
open scoped ENNReal BigOperators Topology
open Filter
noncomputable section

def plateScale (j : ℕ) : ℝ := (2:ℝ)^(-(j:ℝ))
def plateReverseDepth (α : ℝ) (j : ℕ) : ℕ := ⌊α*j/2⌋₊
def plateInitialEnd (α : ℝ) (j₀ : ℕ) : ℕ := ⌈4*(j₀:ℝ)/α⌉₊
def plateCoarseDepth (ω : ℝ) (N : ℕ) : ℕ := ⌊ω*N⌋₊

theorem plate_reverse_depth_bounds {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {j₀ j : ℕ} (hj : plateInitialEnd α j₀ < j) :
    j₀ ≤ plateReverseDepth α j ∧ plateReverseDepth α j < j := by
  have hjR : (plateInitialEnd α j₀ : ℝ) < j := by exact_mod_cast hj
  have he := Nat.le_ceil (4*(j₀:ℝ)/α)
  have h0 : 4*(j₀:ℝ) < α*j := by
    have hh := (div_lt_iff₀ hα).mp (he.trans_lt hjR)
    linarith
  have hpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  unfold plateReverseDepth
  refine ⟨Nat.le_floor (by nlinarith), ?_⟩
  have h := Nat.floor_le (show 0 ≤ α*(j:ℝ)/2 by positivity)
  have hlt : (⌊α*(j:ℝ)/2⌋₊ : ℝ) < (j:ℝ) := h.trans_lt (by nlinarith)
  exact_mod_cast hlt

theorem plate_reverse_scale_compare {α C : ℝ} (hα : 0 ≤ α) (j : ℕ)
    (hC : C ≤ (2:ℝ)^(α*j/2)) :
    C*(plateScale j)^α ≤ plateScale (plateReverseDepth α j) := by
  have hh := Nat.floor_le (show 0 ≤ α*(j:ℝ)/2 by positivity)
  unfold plateReverseDepth at hh ⊢
  unfold plateScale
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ (2:ℝ)^(α*j/2)*(2:ℝ)^(-(j:ℝ)*α) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (2:ℝ)^(-α*j/2) := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Reverse cluster loss after rounding costs at most a fixed factor 2^b. -/
theorem plate_reverse_cluster_bound {α b : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b) (j : ℕ) :
    (plateScale (plateReverseDepth α j))^b ≤ (2:ℝ)^b*(2:ℝ)^(-α*b*j/2) := by
  have hf := Nat.lt_floor_add_one (α*(j:ℝ)/2)
  unfold plateScale plateReverseDepth
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_right hf.le hb])

/-- For the late-stage estimate, the cluster term and square-root transverse
term both decay with the common minimum exponent. -/
theorem plate_late_stage_bound {α b a d C : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (j : ℕ) {loss : ℝ}
    (hloss : loss ≤ (plateScale (plateReverseDepth α j))^b +
      C*(plateScale j)^((a-2*d*α-2*b)/2)) :
    loss ≤ ((2:ℝ)^b+C)*(plateScale j)^(min (α*b/2) ((a-2*d*α-2*b)/2)) := by
  have hs : plateScale j ≤ 1 := by
    unfold plateScale
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j))
  have hp : 0 < plateScale j := by unfold plateScale; positivity
  have hh := plate_reverse_cluster_bound hα hb j
  rw [show (2:ℝ)^(-α*b*j/2) = (plateScale j)^(α*b/2) by
    unfold plateScale; rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]; congr 1; ring] at hh
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hp hs (min_le_left (α*b/2) ((a-2*d*α-2*b)/2))
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hp hs (min_le_right (α*b/2) ((a-2*d*α-2*b)/2))
  calc
    _ ≤ (2:ℝ)^b*(plateScale j)^(α*b/2) + C*(plateScale j)^((a-2*d*α-2*b)/2) := by linarith
    _ ≤ _ := by rw [add_mul]; gcongr

theorem plate_common_exponent_positive {α b a d : ℝ} (hα : 0 < α) (hb : 0 < b)
    (h : 2*d*α+2*b < a) : 0 < min (α*b/2) ((a-2*d*α-2*b)/2) :=
  lt_min (by positivity) (by linarith)

theorem plate_coarse_depth_bounds {ω : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (N : ℕ) :
    plateCoarseDepth ω N ≤ N ∧ ω*N-1 < (plateCoarseDepth ω N : ℝ) ∧
    (plateCoarseDepth ω N:ℝ) ≤ ω*N := by
  have h := Nat.floor_le (show 0 ≤ ω*(N:ℝ) by positivity)
  have hh := Nat.lt_floor_add_one (ω*(N:ℝ))
  have he := h.trans (show ω*(N:ℝ) ≤ N by simpa using mul_le_mul_of_nonneg_right hω1 (Nat.cast_nonneg (α:=ℝ) N))
  exact ⟨by exact_mod_cast he,by unfold plateCoarseDepth; linarith, h⟩

theorem plate_coarse_tail {ω c : ℝ} (hω : 0 ≤ ω) (hc : 0 ≤ c) (N : ℕ) :
    (plateScale (plateCoarseDepth ω N))^c ≤ (2:ℝ)^c*(plateScale N)^(ω*c) := by
  have h := Nat.lt_floor_add_one (ω*(N:ℝ))
  unfold plateScale plateCoarseDepth
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
    ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_right h.le hc])

/-- Below the last tested scale a single coarse-stage bound suffices even
at the finest admissible radius. -/
theorem plate_coarse_finest_bound {ω b u : ℝ} (hω : 0 ≤ ω) (hb : 0 ≤ b)
    (N : ℕ) (hu : plateScale N ≤ u) :
    (plateScale (plateCoarseDepth ω N))^b ≤ (2:ℝ)^b*u^(ω*b) :=
  (plate_coarse_tail hω hb N).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold plateScale; positivity) hu (by positivity)) (by positivity))

/-- Count the labelled events in the entire initial batch at the enlarged
width; each depth has its own certificate table. -/
theorem plate_initial_batch_count {b : ℝ} (hb : 0 ≤ b) {j₀ J : ℕ}
    (count : ℕ → ℝ) (hcount : ∀ j ∈ Finset.Icc j₀ J, count j ≤ (2:ℝ)^(b*j)) :
    ∑ j ∈ Finset.Icc j₀ J, count j ≤ (J+1:ℕ)*(2:ℝ)^(b*J) := by
  calc
    _ ≤ ∑ _j ∈ Finset.Icc j₀ J, (2:ℝ)^(b*J) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hcount j hj).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hj).2) hb))
    _ = ((Finset.Icc j₀ J).card:ℝ)*(2:ℝ)^(b*J) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (Finset.Icc j₀ J).card ≤ J+1 from
        (Finset.card_le_card (show Finset.Icc j₀ J ⊆ Finset.range (J+1) from by
          intro j hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))).trans_eq (Finset.card_range _))

theorem plate_initial_exponential_margin {α b a d : ℝ} (hα : 0 < α)
    (hb : 0 ≤ b) (j₀ : ℕ) :
    (2:ℝ)^(2*b*plateInitialEnd α j₀)*(plateScale j₀)^(a-2*d*α) ≤
      (2:ℝ)^(2*b)*(plateScale j₀)^(a-2*d*α-8*b/α) := by
  have hJ := Nat.ceil_lt_add_one (show 0 ≤ 4*(j₀:ℝ)/α by positivity)
  change (plateInitialEnd α j₀ : ℝ) < 4*(j₀:ℝ)/α+1 at hJ
  unfold plateScale
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
    ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := mul_le_mul_of_nonneg_left hJ.le (show 0 ≤ 2*b by positivity)
  calc
    _ ≤ 2*b*(4*(j₀:ℝ)/α+1)+(-(j₀:ℝ))*(a-2*d*α) := by linarith
    _ = _ := by ring

/-- A geometric tail, including all later removed events. -/
theorem plate_geometric_event_tail (loss : ℕ → ℝ≥0∞) (C q : ℝ≥0∞) (m : ℕ)
    (h : ∀ n, loss (m+n) ≤ C*q^(m+n)) :
    (∑' n : ℕ, loss (m+n)) ≤ C*q^m*(1-q)⁻¹ := by
  calc
    _ ≤ ∑' n : ℕ, C*q^m*q^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      simpa [pow_add,mul_assoc] using h n
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Any actual measurable union of later losses satisfies the full
geometric bound. No disjointness or new normalization is required. -/
theorem plate_geometric_measure_tail {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (D : ℕ → Set X) (C q : ℝ≥0∞) (m : ℕ)
    (h : ∀ n, μ (D (m+n)) ≤ C*q^(m+n)) :
    μ (⋃ n : ℕ, D (m+n)) ≤ C*q^m*(1-q)⁻¹ :=
  (MeasureTheory.measure_iUnion_le _).trans (plate_geometric_event_tail (fun j => μ (D j)) C q m h)

theorem plate_scale_succ (n : ℕ) : plateScale (n+1) = plateScale n / 2 := by
  unfold plateScale
  push_cast
  rw [show -(n+1:ℝ) = -(n:ℝ)+(-1) by ring, Real.rpow_add (by norm_num : (0:ℝ)<2)]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

theorem plate_adjacent_scale (n : ℕ) {u : ℝ}
    (hlo : plateScale n ≤ u) (hhi : u ≤ 1) :
    ∃ k ≤ n, u ≤ plateScale k ∧ plateScale k ≤ 2*u := by
  induction n with
  | zero =>
    have he : plateScale 0 = 1 := by simp [plateScale]
    exact ⟨0,le_rfl,by simpa [he] using hhi,by rw [he] at hlo ⊢; linarith⟩
  | succ n ih =>
    by_cases h : plateScale n ≤ u
    · obtain ⟨k,hk,ha,hb⟩ := ih h
      exact ⟨k,hk.trans (Nat.le_succ n),ha,hb⟩
    · exact ⟨n,Nat.le_succ n,(not_le.mp h).le,by rw [plate_scale_succ] at hlo; linarith⟩

/-- Abstract all-radius plate inequality for a decreasing original
relation. The initial full relation can be included by enlarging C once,
so the dyadic hypotheses are stated for every tested stage. -/
theorem plate_coarse_all_radius (F : ℕ → ℝ → ℝ)
    (hdepth : ∀ {i j : ℕ} {u : ℝ}, i ≤ j → F j u ≤ F i u)
    (hrad : ∀ {j : ℕ} {u v : ℝ}, u ≤ v → F j u ≤ F j v)
    {ω b C u : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hplate : ∀ j, F j (plateScale j) ≤ C*(plateScale j)^b)
    (N : ℕ) (hlo : plateScale N ≤ u) (hhi : u ≤ 1) :
    F (plateCoarseDepth ω N) u ≤ C*(2:ℝ)^b*u^(ω*b) := by
  let m := plateCoarseDepth ω N
  have hup : 0 < u := (by unfold plateScale; positivity : 0 < plateScale N).trans_le hlo
  by_cases h : u ≤ plateScale m
  · calc
      _ ≤ F m (plateScale m) := hrad h
      _ ≤ C*(plateScale m)^b := hplate m
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (plate_coarse_finest_bound hω hb N hlo) hC
  · obtain ⟨k,hk,h1,h2⟩ := plate_adjacent_scale m (not_le.mp h).le hhi
    calc
      _ ≤ F k u := hdepth hk
      _ ≤ F k (plateScale k) := hrad h1
      _ ≤ C*(plateScale k)^b := hplate k
      _ ≤ C*(2*u)^b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold plateScale; positivity) h2 hb) hC
      _ = C*(2:ℝ)^b*u^b := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hup.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hup hhi
        (by simpa using mul_le_mul_of_nonneg_right hω1 hb)) (by positivity)

/-- The polynomial cost of the entire initial batch is absorbed by its
strict exponential margin as the first depth tends to infinity. -/
theorem plate_initial_batch_tendsto_zero {α b a d : ℝ}
    (hα : 0 < α) (hb : 0 ≤ b) (hgap : 0 < a-2*d*α-8*b/α) :
    Filter.Tendsto (fun j₀ : ℕ => ((plateInitialEnd α j₀:ℝ)+1)^2 *
      ((2:ℝ)^(2*b*plateInitialEnd α j₀)*(plateScale j₀)^(a-2*d*α)))
      Filter.atTop (𝓝 0) := by
  let c := a-2*d*α-8*b/α
  let q := (2:ℝ)^(-c)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hgap)
  have hT := (tendsto_const_nhds (x:=((4/α+2)^2*(2:ℝ)^(2*b)))).mul
    (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq1)
  simp only [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
  · exact Filter.Eventually.of_forall (fun _ => by unfold plateScale; positivity)
  · filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with n hn
    change ((plateInitialEnd α n:ℝ)+1)^2 *
      ((2:ℝ)^(2*b*plateInitialEnd α n)*(plateScale n)^(a-2*d*α)) ≤
      ((4/α+2)^2*(2:ℝ)^(2*b))*((n:ℝ)^2*q^n)
    have hJ := Nat.ceil_lt_add_one (show 0 ≤ 4*(n:ℝ)/α by positivity)
    change (plateInitialEnd α n:ℝ) < 4*(n:ℝ)/α+1 at hJ
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hJ' : (plateInitialEnd α n:ℝ)+1 ≤ (4/α+2)*(n:ℝ) := by
      calc
        _ ≤ 4*(n:ℝ)/α+2 := by linarith
        _ ≤ _ := by rw [add_mul]; linarith only [hnR, show 4*(n:ℝ)/α=4/α*n by ring]
    have hpow : (plateScale n)^c = q^n := by
      unfold plateScale q
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
      congr 1
      ring
    calc
      _ ≤ ((4/α+2)*(n:ℝ))^2*((2:ℝ)^(2*b)*(plateScale n)^c) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) hJ' 2
        · exact plate_initial_exponential_margin hα hb n
        · unfold plateScale; positivity
        · positivity
      _ = _ := by rw [hpow]; ring

end
end Falconer
