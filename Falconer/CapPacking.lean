import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.MeasureTheory.Measure.Real

/-! Metric packing for the fixed Euclidean angular parameter sphere.
Disjoint ambient balls estimate both total size and local overlap. -/

open Set Metric MeasureTheory
open scoped ENNReal

namespace Falconer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [hμ : μ.IsAddHaarMeasure]

include μ hμ

private theorem real_volume_ball_scale (x : V) {r : ℝ} (hr : 0 < r) :
    μ.real (ball x r) =
      r ^ Module.finrank ℝ V * μ.real (ball 0 1) := by
  simp only [measureReal_def, Measure.addHaar_ball_of_pos μ x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

theorem card_separated_centers_in_ball {I : Type*} [PseudoMetricSpace I]
    (S : Finset I) (f : I → V) (hf : Isometry f) (p : V)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (hnear : ∀ i ∈ S, dist (f i) p ≤ r)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ dist i j) :
    (S.card : ℝ) ≤ (2*r/s + 1) ^ Module.finrank ℝ V := by
  have hhalf : 0 < s/2 := half_pos hs
  have hbig : 0 < r+s/2 := add_pos_of_nonneg_of_pos hr hhalf
  let B (i : I) := ball (f i) (s/2)
  have hdisj : PairwiseDisjoint (S : Set I) B := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have h₁ := mem_ball.mp hzi
    have h₂ := mem_ball.mp hzj
    have ht := dist_triangle (f i) z (f j)
    rw [hf.dist_eq, dist_comm (f i) z] at ht
    linarith [hsep i hi j hj hij]
  have hsubset : (⋃ i ∈ S, B i) ⊆ ball p (r+s/2) := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    exact mem_ball.mpr ((dist_triangle z (f i) p).trans_lt
      (by linarith [mem_ball.mp hzi, hnear i hi]))
  have hvol := measureReal_mono (μ := μ) hsubset
    (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hdisj (fun _ _ => isOpen_ball.measurableSet)
    (fun _ _ => measure_ball_lt_top.ne)] at hvol
  simp_rw [B, real_volume_ball_scale μ _ hhalf] at hvol
  rw [Finset.sum_const, nsmul_eq_mul, real_volume_ball_scale μ _ hbig] at hvol
  have hV : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : V) zero_lt_one).ne' measure_ball_lt_top.ne
  have he : r+s/2 = (2*r/s+1)*(s/2) := by field_simp; ring
  rw [he, mul_pow] at hvol
  apply (mul_le_mul_right (mul_pos (pow_pos hhalf _) hV)).mp
  convert hvol using 1; ring

/-- A finite maximal separated set covers the sphere by half-size caps;
the full-size caps can overlap at most (5^{dim V}) times. -/
theorem exists_angular_half_cap_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (sphere (0 : V) 1),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 < dist x y) ∧
      (∀ x : sphere (0 : V) 1, ∃ y ∈ S, dist x y ≤ δ/2) ∧
      (S.card : ℝ) ≤ (4/δ+1) ^ Module.finrank ℝ V ∧
      ∀ x : sphere (0 : V) 1, ((S.filter (fun y => dist x y ≤ δ)).card : ℝ) ≤
        (5 : ℝ) ^ Module.finrank ℝ V := by
  classical
  let U := sphere (0 : V) 1
  let P (S : Finset U) : Prop := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ/2 < dist i j
  let K : Set ℕ := {n | ∃ S : Finset U, P S ∧ S.card = n}
  have hpack (S : Finset U) (hS : P S) :
      (S.card : ℝ) ≤ (4/δ+1) ^ Module.finrank ℝ V := by
    have h := card_separated_centers_in_ball μ S (fun x : U => (x : V)) (fun _ _ => rfl)
      (0 : V) zero_le_one (half_pos hδ) (fun i _ => (mem_sphere.mp i.property).le)
      (fun i hi j hj hij => (hS i hi j hj hij).le)
    have hratio : 2*(1 : ℝ)/(δ/2) + 1 = 4/δ + 1 := by ring
    simpa only [hratio] using h
  have hk : BddAbove K := by
    obtain ⟨N,hN⟩ := exists_nat_ge ((4/δ+1) ^ Module.finrank ℝ V)
    refine ⟨N,?_⟩
    rintro n ⟨S,hS,rfl⟩
    exact_mod_cast (hpack S hS).trans hN
  obtain ⟨n,⟨S,hS,hcard⟩,hn⟩ := hk.exists_isGreatest_of_nonempty
    (show K.Nonempty from ⟨0,∅,by simp [P],rfl⟩)
  refine ⟨S,hS,?_,hpack S hS,?_⟩
  · intro x
    by_cases hx : ∃ y ∈ S, dist x y ≤ δ/2
    · exact hx
    exfalso
    have hfar (y : U) (hy : y ∈ S) : δ/2 < dist x y :=
      lt_of_not_ge (fun h => hx ⟨y,hy,h⟩)
    have hnot : x ∉ S := by
      intro hxS
      have hbad := hfar x hxS
      simp only [dist_self] at hbad
      linarith
    have hS' : P (insert x S) := by
      intro i hi j hj hij
      by_cases hiX : i = x
      · subst i
        exact hfar j (Finset.mem_of_mem_insert_of_ne hj hij.symm)
      · have hiS := Finset.mem_of_mem_insert_of_ne hi hiX
        by_cases hjX : j = x
        · subst j
          simpa only [dist_comm] using hfar i hiS
        · exact hS i hiS j (Finset.mem_of_mem_insert_of_ne hj hjX) hij
    have hbad := hn (show (insert x S).card ∈ K from ⟨insert x S,hS',rfl⟩)
    rw [Finset.card_insert_of_not_mem hnot, ← hcard] at hbad
    omega
  · intro x
    let T := S.filter (fun y => dist x y ≤ δ)
    have h := card_separated_centers_in_ball μ T (fun y : U => (y : V)) (fun _ _ => rfl)
      (x : V) hδ.le (half_pos hδ)
      (fun i hi => by simpa only [Subtype.dist_eq, dist_comm] using (Finset.mem_filter.mp hi).2)
      (fun i hi j hj hij => (hS i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij).le)
    have hratio : 2*δ/(δ/2) + 1 = (5 : ℝ) := by field_simp; ring
    simpa only [T, hratio] using h

end Falconer
