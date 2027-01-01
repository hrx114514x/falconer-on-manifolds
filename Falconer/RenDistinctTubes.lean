import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Finite straight-tube incidence reduction. Each incidence chooses one actual
containing tube. Direction labels are not assumed distinct. The all-dimensional
Ren incidence theorem is explicitly a hypothesis, not an axiom. -/
namespace Falconer
open Finset Metric
open scoped BigOperators
noncomputable section

variable {I T P : Type*} [DecidableEq I] [DecidableEq T] [DecidableEq P]

def renSelectedTubes (inc : Finset I) (chooseTube : I → T) : Finset T :=
  inc.image chooseTube

/-- A cardinality bound obtained by summing actual label multiplicities. -/
theorem ren_card_le_image_mul (inc : Finset I) (f : I → T) (M : ℝ)
    (hM : ∀ t ∈ inc.image f, ((inc.filter (fun i => f i = t)).card : ℝ) ≤ M) :
    (inc.card : ℝ) ≤ (inc.image f).card * M := by
  have he := congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_eq_sum_card_image f inc)
  push_cast at he
  rw [he]
  calc
    _ ≤ ∑ _t ∈ inc.image f, M := Finset.sum_le_sum hM
    _ = _ := by simp

variable {E : Type*} [NormedAddCommGroup E]

/-- Every label choosing a particular tube lies in one of its two antipodal
caps. The cap counts are for labels, including repeated directions. -/
theorem ren_antipodal_fiber_bound (inc : Finset I) (f : I → T)
    (w : I → E) (axis : T → E) (r L : ℝ)
    (hnear : ∀ i ∈ inc, dist (w i) (axis (f i)) ≤ r ∨
      dist (w i) (-axis (f i)) ≤ r)
    (hcap : ∀ v : E, ((inc.filter (fun i => dist (w i) v ≤ r)).card : ℝ) ≤ L) :
    ∀ t ∈ inc.image f, ((inc.filter (fun i => f i = t)).card : ℝ) ≤ 2*L := by
  classical
  intro t _
  let A := inc.filter (fun i => dist (w i) (axis t) ≤ r)
  let B := inc.filter (fun i => dist (w i) (-axis t) ≤ r)
  have hsub : inc.filter (fun i => f i = t) ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    have h := hnear i hi
    rw [he] at h
    rcases h with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have hc' : ((inc.filter (fun i => f i = t)).card : ℝ) ≤ A.card + B.card := by exact_mod_cast hc
  linarith [hcap (axis t),hcap (-axis t)]

/-- Any collection of selected tubes in a geometric test has no more
distinct members than the number of eligible labels. -/
theorem ren_test_card_le_label_count (inc : Finset I) (f : I → T)
    (test : T → Prop) (eligible : I → Prop) [DecidablePred test] [DecidablePred eligible]
    (h : ∀ i ∈ inc, test (f i) → eligible i) :
    ((inc.image f).filter test).card ≤ (inc.filter eligible).card := by
  have hh : (inc.image f).filter test ⊆ (inc.filter eligible).image f := by
    intro t ht
    obtain ⟨ht, htest⟩ := Finset.mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h i hi htest⟩,rfl⟩
  exact (Finset.card_le_card hh).trans Finset.card_image_le

/-- Combining the multiplicity bound with the incidence-rich label count
gives the required lower count at each actual witness. -/
theorem ren_distinct_local_lower (inc : Finset I) (f : I → T)
    {δ u n C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hn : 0 ≤ n)
    (hrich : n * δ^u ≤ inc.card)
    (hfiber : ∀ t ∈ inc.image f,
      ((inc.filter (fun i => f i = t)).card : ℝ) ≤ C*δ^(-4*u)) :
    n * δ^(5*u) / C ≤ (renSelectedTubes inc f).card := by
  have h := hrich.trans (ren_card_le_image_mul inc f _ hfiber)
  have hp : 0 < δ^(4*u) := Real.rpow_pos_of_pos hδ _
  have hm := mul_le_mul_of_nonneg_right h hp.le
  rw [mul_assoc n, ← Real.rpow_add hδ] at hm
  have he : δ^(-4*u) * δ^(4*u) = 1 := by
    rw [← Real.rpow_add hδ]; ring_nf; simp
  rw [mul_assoc _ (C * δ^(-4*u)), mul_assoc C, he, mul_one] at hm
  rw [show u+4*u=5*u by ring] at hm
  exact (div_le_iff₀ hC).mpr (by simpa [renSelectedTubes,mul_comm] using hm)

/-- The loss from both the occupancy ceiling and the distinct local
lower count is exactly nine powers of the slack. -/
theorem ren_distinct_test_relative {N A n δ u C b r : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hr : 0 ≤ r)
    (hLower : n*δ^(5*u)/C ≤ N)
    (hUpper : A ≤ C*δ^(-4*u)*n*r^b) :
    A ≤ C^2*δ^(-9*u)*r^b*N := by
  have hp : 0 < δ^(5*u) := Real.rpow_pos_of_pos hδ _
  have hn : n ≤ N*C/δ^(5*u) := by
    apply (le_div_iff₀ hp).mpr
    exact (div_le_iff₀ hC).mp hLower
  calc
    A ≤ C*δ^(-4*u)*n*r^b := hUpper
    _ ≤ C*δ^(-4*u)*(N*C/δ^(5*u))*r^b := by gcongr
    _ = _ := by
      rw [show -9*u = -4*u - 5*u by ring, Real.rpow_sub hδ]
      ring

/-- Global family comes from all labels' selected tube lists, not from
counting per-point incidences, and so does not grow with point count. -/
theorem ren_total_family_bound (labels : Finset I) (lists : I → Finset T)
    (m : ℕ) (hlists : ∀ i ∈ labels, (lists i).card ≤ m) :
    (labels.biUnion lists).card ≤ labels.card*m := by
  calc
    _ ≤ ∑ i ∈ labels, (lists i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ labels, m := Finset.sum_le_sum hlists
    _ = _ := by simp

/-- Retained tubes are in the global family and retain actual point incidence. -/
theorem ren_selected_witness (labels : Finset I) (lists : I → Finset T)
    (inc : Finset I) (hinc : inc ⊆ labels) (f : I → T)
    (witness : P) (hits : P → T → Prop)
    (hchoose : ∀ i ∈ inc, f i ∈ lists i ∧ hits witness (f i)) :
    ∀ t ∈ renSelectedTubes inc f, t ∈ labels.biUnion lists ∧ hits witness t := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨Finset.mem_biUnion.mpr ⟨i,hinc hi,(hchoose i hi).1⟩,(hchoose i hi).2⟩

/-- A straight unit-length axis segment in an affine plate has its
direction close to the parallel linear plane. The residual linear map
is a projection onto the orthogonal complement; the estimate does not
require the tube to be centered in the plate. -/
theorem ren_axis_plate_residual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℝ E]
    (residual : E →L[ℝ] F) (anchor axis center : E) {ℓ r : ℝ}
    (hℓ : 0 < ℓ)
    (hplus : ‖residual (anchor + ℓ • axis - center)‖ ≤ r)
    (hminus : ‖residual (anchor - ℓ • axis - center)‖ ≤ r) :
    ‖residual axis‖ ≤ r / ℓ := by
  have hdiff : (anchor + ℓ • axis - center) -
      (anchor - ℓ • axis - center) = (2*ℓ) • axis := by
    rw [mul_smul, two_smul]; abel
  have h := norm_sub_le (residual (anchor + ℓ • axis - center))
    (residual (anchor - ℓ • axis - center))
  rw [← map_sub,hdiff,map_smul,norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*ℓ)] at h
  apply (le_div_iff₀ hℓ).mpr
  linarith

/-- Perturbing the rounded tube slope by an O(δ) error incurs only
an additive error in the residual direction test. -/
theorem ren_axis_plate_rounding {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℝ E]
    (residual : E →L[ℝ] F) (axis w : E) {r e : ℝ}
    (haxis : ‖residual axis‖ ≤ r) (hround : ‖residual (w-axis)‖ ≤ e) :
    ‖residual w‖ ≤ r+e := by
  have h := norm_add_le (residual axis) (residual (w-axis))
  rw [← map_add,show axis+(w-axis)=w by abel] at h
  linarith

/-- Strict power slack absorbs fixed constants. This is the numerical
contradiction after the deep incidence theorem furnishes its lower bound.
No proof of that deep theorem is asserted here. -/
theorem ren_explicit_incidence_contradiction {δ u ε q K total : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hu : 0 < u)
    (hgap : 20*u < ε) (hsmall : K < δ^(-u))
    (hUpper : total ≤ K*δ^(-2*q-u))
    (hRen : δ^(-2*q-ε) ≤ total) : False := by
  have hp : 0 < δ^(-2*q-u) := Real.rpow_pos_of_pos hδ _
  have h := mul_lt_mul_of_pos_right hsmall hp
  rw [← Real.rpow_add hδ] at h
  have hexp : -2*q-ε < -u + (-2*q-u) := by linarith
  have hh := Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 hexp
  exact (not_lt_of_ge (hRen.trans hUpper)) (h.trans hh)

/-- The actual finite incidence adapter.  The family at each point is
constructed by an image of its incident direction labels, and the same
global tube family is used at every witness.  The two test exponents
can be chosen as q and κ.  The only lower bound on the global family is
the explicit all-dimensional Ren input. -/
theorem ren_finite_tube_adapter
    (points : Finset P) (labels : Finset I) (lists : I → Finset T)
    (inc : P → Finset I) (chooseTube : P → I → T)
    (hits : P → T → Prop) (Tests : Type*) (test : Tests → T → Prop)
    [∀ j, DecidablePred (test j)] (scale : Tests → ℝ) (exponent : Tests → ℝ)
    {δ u ε q C K n : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hu : 0 < u) (hC : 0 < C)
    (hn : 0 ≤ n) (hgap : 20*u < ε) (hsmall : K < δ^(-u))
    (hinc : ∀ p ∈ points, inc p ⊆ labels)
    (hchoose : ∀ p ∈ points, ∀ i ∈ inc p, chooseTube p i ∈ lists i ∧
      hits p (chooseTube p i))
    (hrich : ∀ p ∈ points, n*δ^u ≤ (inc p).card)
    (hfiber : ∀ p ∈ points, ∀ t ∈ (inc p).image (chooseTube p),
      (((inc p).filter (fun i => chooseTube p i = t)).card : ℝ) ≤ C*δ^(-4*u))
    (hscale : ∀ j, 0 ≤ scale j)
    (hcount : ∀ p ∈ points, ∀ j,
      (((inc p).filter (fun i => test j (chooseTube p i))).card : ℝ) ≤
        C*δ^(-4*u)*n*(scale j)^(exponent j))
    (hGlobal : ((labels.biUnion lists).card : ℝ) ≤ K*δ^(-2*q-u))
    (hRen : ∀ families : P → Finset T,
      (∀ p ∈ points, ∀ t ∈ families p, t ∈ labels.biUnion lists ∧ hits p t) →
      (∀ p ∈ points, n*δ^(5*u)/C ≤ (families p).card) →
      (∀ p ∈ points, ∀ j, (((families p).filter (test j)).card : ℝ) ≤
        C^2*δ^(-9*u)*(scale j)^(exponent j)*(families p).card) →
      δ^(-2*q-ε) ≤ ((labels.biUnion lists).card : ℝ)) : False := by
  let families := fun p => renSelectedTubes (inc p) (chooseTube p)
  have hl : ∀ p ∈ points, n*δ^(5*u)/C ≤ (families p).card := fun p hp =>
    ren_distinct_local_lower _ _ hδ hC hn (hrich p hp) (hfiber p hp)
  have ht : ∀ p ∈ points, ∀ j, (((families p).filter (test j)).card : ℝ) ≤
      C^2*δ^(-9*u)*(scale j)^(exponent j)*(families p).card := by
    intro p hp j
    have h := ren_test_card_le_label_count (inc p) (chooseTube p) (test j)
      (fun i => test j (chooseTube p i)) (fun _ _ h => h)
    have hc : (((families p).filter (test j)).card : ℝ) ≤
        (((inc p).filter (fun i => test j (chooseTube p i))).card : ℝ) := by
      exact_mod_cast h
    exact ren_distinct_test_relative hδ hC (hscale j) (hl p hp) (hc.trans (hcount p hp j))
  exact ren_explicit_incidence_contradiction hδ hδ1 hu hgap hsmall hGlobal
    (hRen families (fun p hp => ren_selected_witness labels lists (inc p) (hinc p hp)
      (chooseTube p) p hits (hchoose p hp)) hl ht)

end
end Falconer
