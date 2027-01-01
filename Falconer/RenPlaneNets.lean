import Falconer.CapPacking
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Algebra.Order.Ring.Abs

/-! Polynomial direction-test nets in the normed space of operators and
codimension-one sphere covering via actual annular packing. -/

open Set Metric MeasureTheory
open scoped ENNReal

namespace Falconer
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem ren_finite_net_of_packing (A : Set V) (s C : ℝ)
    (hs : 0 < s)
    (hpack : ∀ S : Finset A,
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → s < dist i j) → (S.card : ℝ) ≤ C) :
    ∃ S : Finset A, (S.card : ℝ) ≤ C ∧
      ∀ x : A, ∃ y ∈ S, dist x y ≤ s := by
  classical
  let P (S : Finset A) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s < dist i j
  let K : Set ℕ := {n | ∃ S : Finset A, P S ∧ S.card = n}
  obtain ⟨N,hN⟩ := exists_nat_ge C
  have hk : BddAbove K := by
    refine ⟨N,?_⟩
    rintro n ⟨S,hS,rfl⟩
    exact_mod_cast (hpack S hS).trans hN
  obtain ⟨n,⟨S,hS,hcard⟩,hn⟩ := hk.exists_isGreatest_of_nonempty
    (show K.Nonempty from ⟨0,∅,by simp [P],rfl⟩)
  refine ⟨S,hpack S hS,?_⟩
  intro x
  by_contra hx
  have hfar (y : A) (hy : y ∈ S) : s < dist x y :=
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

/-- Representatives remain in the tested set, with polynomial cardinality. -/
theorem ren_bounded_test_net (μ : Measure V) [μ.IsAddHaarMeasure]
    (A : Set V) (R s : ℝ) (hR : 0 ≤ R) (hs : 0 < s)
    (hA : A ⊆ closedBall 0 R) :
    ∃ S : Finset A, (S.card : ℝ) ≤ (2*R/s+1)^Module.finrank ℝ V ∧
      ∀ x : A, ∃ y ∈ S, dist x y ≤ s := by
  apply ren_finite_net_of_packing A s _ hs
  intro S hS
  exact card_separated_centers_in_ball μ S (fun x : A => (x : V)) (fun _ _ => rfl)
    0 hR hs (fun x _ => mem_closedBall.mp (hA x.property))
    (fun i hi j hj hij => (hS i hi j hj hij).le)

private theorem ren_ball_real (μ : Measure V) [μ.IsAddHaarMeasure]
    (x : V) {r : ℝ} (hr : 0 < r) :
    μ.real (ball x r) = r ^ Module.finrank ℝ V * μ.real (ball 0 1) := by
  simp only [measureReal_def, Measure.addHaar_ball_of_pos μ x hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- A packing bound on the sphere gains the codimension-one power by
charging volume only in the annulus. -/
theorem ren_sphere_annular_packing (μ : Measure V) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (S : Finset (sphere (0 : V) 1))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ dist i j) :
    (S.card : ℝ) * (s/2)^Module.finrank ℝ V ≤
      s * Module.finrank ℝ V * (1+s/2)^(Module.finrank ℝ V-1) := by
  let B (i : sphere (0 : V) 1) := ball i.1 (s/2)
  have hhalf : 0 < s/2 := half_pos hs
  have houter : 0 < 1+s/2 := by linarith
  have hinner : 0 < 1-s/2 := by linarith
  have hdisj : PairwiseDisjoint (S : Set (sphere (0 : V) 1)) B := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have ht := dist_triangle i.1 z j.1
    rw [dist_comm i.1 z] at ht
    have hh := hsep i hi j hj hij
    change s ≤ dist i.1 j.1 at hh
    linarith [mem_ball.mp hzi,mem_ball.mp hzj]
  have hsubset : (⋃ i ∈ S, B i) ⊆ ball (0 : V) (1+s/2) \ ball 0 (1-s/2) := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    have hi' := mem_sphere.mp i.property
    refine ⟨mem_ball.mpr ?_,?_⟩
    · linarith [dist_triangle z i.1 0,mem_ball.mp hzi]
    · intro hz'
      have ht := dist_triangle i.1 z 0
      rw [dist_comm i.1 z] at ht
      linarith [mem_ball.mp hzi,mem_ball.mp hz']
  have hfin : μ (ball (0 : V) (1+s/2) \ ball 0 (1-s/2)) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono diff_subset)
  have hv := measureReal_mono (μ := μ) hsubset hfin
  rw [measureReal_biUnion_finset hdisj (fun _ _ => isOpen_ball.measurableSet)
    (fun _ _ => measure_ball_lt_top.ne)] at hv
  simp_rw [B,ren_ball_real μ _ hhalf] at hv
  rw [Finset.sum_const,nsmul_eq_mul, measureReal_diff (ball_subset_ball (by linarith : 1-s/2 ≤ 1+s/2))
    isOpen_ball.measurableSet measure_ball_lt_top.ne, ren_ball_real μ _ houter,
    ren_ball_real μ _ hinner] at hv
  have hV : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : V) zero_lt_one).ne' measure_ball_lt_top.ne
  have hv' : (S.card : ℝ) * (s/2)^Module.finrank ℝ V ≤
      (1+s/2)^Module.finrank ℝ V - (1-s/2)^Module.finrank ℝ V := by
    apply (mul_le_mul_right hV).mp
    simpa only [mul_assoc,sub_mul] using hv
  refine hv'.trans ?_
  have hp := abs_pow_sub_pow_le (a := 1+s/2) (b := 1-s/2) (n := Module.finrank ℝ V)
  rw [abs_of_pos houter, abs_of_pos hinner, max_eq_left (by linarith),
    show (1+s/2)-(1-s/2) = s by ring, abs_of_pos hs] at hp
  exact (le_abs_self _).trans hp

/-- Sphere-cover cardinality in dimension k+1 is O(s^-k). -/
theorem ren_sphere_net_codimension (μ : Measure V) [μ.IsAddHaarMeasure]
    (k : ℕ) (hd : Module.finrank ℝ V = k+1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ S : Finset (sphere (0 : V) 1),
      (S.card : ℝ) ≤ 2*(k+1)*(3/s)^k ∧
      ∀ x : sphere (0 : V) 1, ∃ y ∈ S, dist x y ≤ s := by
  apply ren_finite_net_of_packing _ s _ hs
  intro S hS
  have hp := ren_sphere_annular_packing μ hs hs1 S (fun i hi j hj hij => (hS i hi j hj hij).le)
  rw [hd,Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one] at hp
  have hpos : 0 < (s/2)^k * (s/2) := mul_pos (pow_pos (half_pos hs) _) (half_pos hs)
  apply (mul_le_mul_right hpos).mp
  calc
    (S.card : ℝ) * ((s/2)^k*(s/2)) ≤ s*(↑k+1)*(1+s/2)^k := by simpa only [mul_assoc] using hp
    _ ≤ s*(↑k+1)*(3/2)^k := by
      gcongr
      linarith
    _ = (2*(↑k+1)*(3/s)^k)*((s/2)^k*(s/2)) := by
      have h : 3/s*(s/2) = (3:ℝ)/2 := by field_simp
      rw [← h,mul_pow]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rounding an operator by s enlarges its residual band by at most s
on the unit sphere. This applies to the actual orthogonal projections. -/
theorem ren_operator_band_enlarge (P Q : E →L[ℝ] E) {s r : ℝ}
    (hPQ : ‖P-Q‖ ≤ s) (x : E) (hx : ‖x‖ ≤ 1)
    (h : ‖x-P x‖ ≤ r) : ‖x-Q x‖ ≤ r+s := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hPQ
  have h' := (P-Q).le_opNorm x
  have he : x-Q x = (x-P x)+(P-Q) x := by simp
  rw [he]
  calc
    ‖(x-P x)+(P-Q) x‖ ≤ ‖x-P x‖+‖(P-Q) x‖ := norm_add_le _ _
    _ ≤ r + ‖P-Q‖ * ‖x‖ := add_le_add h h'
    _ ≤ r+s := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg (P-Q))]

/-- A band about a linear isometric copy of a (k+1)-plane is covered
by O(s^-k) angular caps of radius 3s. The zero projected vector is handled
separately and cannot occur at small s. -/
theorem ren_plane_band_cap_cover (μ : Measure V) [μ.IsAddHaarMeasure]
    (T : V →ₗᵢ[ℝ] E) (k : ℕ) (hd : Module.finrank ℝ V = k+1)
    (v₀ : sphere (0 : V) 1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ S : Finset (sphere (0 : V) 1),
      (S.card : ℝ) ≤ 2*(k+1)*(3/s)^k ∧
      ∀ x : E, ‖x‖ = 1 → (∃ z : V, ‖x-T z‖ ≤ s) →
        ∃ y ∈ S, ‖x-T y.1‖ ≤ 3*s := by
  obtain ⟨S,hS,hn⟩ := ren_sphere_net_codimension μ k hd hs hs1
  refine ⟨S,hS,?_⟩
  intro x hx
  rintro ⟨z,hz⟩
  by_cases hzero : z = 0
  · subst z
    simp [hx] at hz
    obtain ⟨y,hy,_⟩ := hn v₀
    refine ⟨y,hy,?_⟩
    calc
      ‖x-T y.1‖ ≤ ‖x‖+‖T y.1‖ := norm_sub_le _ _
      _ = 2 := by
        have hy' := mem_sphere.mp y.2
        rw [dist_zero_right] at hy'
        rw [hx,T.norm_map,hy']
        norm_num
      _ ≤ 3*s := by linarith
  · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hzero
    let w := ‖z‖⁻¹ • z
    have hw : ‖w‖ = 1 := by
      simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzp)]
      exact inv_mul_cancel₀ hzp.ne'
    have hdist : ‖z-w‖ ≤ s := by
      have he : z-w = (1-‖z‖⁻¹) • z := by simp [w,sub_smul]
      rw [he,norm_smul,Real.norm_eq_abs]
      have hmul : |1-‖z‖⁻¹| * ‖z‖ = |(1-‖z‖⁻¹)*‖z‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg z)]
      rw [hmul]
      have he' : (1-‖z‖⁻¹)*‖z‖ = ‖z‖-1 := by field_simp
      rw [he',abs_le]
      constructor
      · have h := norm_sub_norm_le x (T z)
        rw [hx,T.norm_map] at h
        linarith
      · have h := norm_sub_norm_le (T z) x
        rw [hx,T.norm_map,norm_sub_rev] at h
        linarith
    obtain ⟨y,hy,hyw⟩ := hn ⟨w,by rwa [mem_sphere,dist_zero_right]⟩
    change dist w y.1 ≤ s at hyw
    rw [dist_eq_norm] at hyw
    refine ⟨y,hy,?_⟩
    calc
      ‖x-T y.1‖ ≤ ‖x-T z‖+‖T z-T w‖+‖T w-T y.1‖ := by
        have h₁ := norm_sub_le (x-T z) (T w-T z)
        have h₂ := norm_sub_le (x-T w) (T y.1-T w)
        rw [norm_sub_rev (T w) (T z),show x-T z-(T w-T z) = x-T w by abel] at h₁
        rw [norm_sub_rev (T y.1) (T w),show x-T w-(T y.1-T w) = x-T y.1 by abel] at h₂
        linarith
      _ ≤ 3*s := by
        rw [← T.map_sub,T.norm_map,← T.map_sub,T.norm_map]
        linarith

/-- Noninteger directional Frostman exponent loses precisely k through
a (k+1)-dimensional plate band; no extra ambient-dimensional loss. -/
theorem ren_plane_band_mass [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (μ : Measure V) [μ.IsAddHaarMeasure]
    (T : V →ₗᵢ[ℝ] E) (k : ℕ) (hd : Module.finrank ℝ V = k+1)
    (v₀ : sphere (0 : V) 1) {s C q : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hC : 0 ≤ C)
    (hcap : ∀ y : sphere (0 : V) 1, ν.real (closedBall (T y.1) (3*s)) ≤ C*s^q) :
    ν.real {x : E | ‖x‖ = 1 ∧ ∃ z : V, ‖x-T z‖ ≤ s} ≤
      2*(k+1)*3^k*C*s^(q-(k:ℝ)) := by
  classical
  obtain ⟨S,hS,hcov⟩ := ren_plane_band_cap_cover μ T k hd v₀ hs hs1
  let A := {x : E | ‖x‖ = 1 ∧ ∃ z : V, ‖x-T z‖ ≤ s}
  let B (y : sphere (0 : V) 1) := closedBall (T y.1) (3*s)
  have hsub : A ⊆ ⋃ y ∈ S, B y := by
    rintro x ⟨hx,hz⟩
    obtain ⟨y,hy,hxy⟩ := hcov x hx hz
    exact mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (by simpa [dist_eq_norm] using hxy)⟩
  calc
    ν.real A ≤ ν.real (⋃ y ∈ S, B y) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ y ∈ S, ν.real (B y) := measureReal_biUnion_finset_le S B
    _ ≤ ∑ _y ∈ S, C*s^q := Finset.sum_le_sum fun y _ => hcap y
    _ = (S.card : ℝ)*(C*s^q) := by simp
    _ ≤ (2*(k+1)*(3/s)^k)*(C*s^q) :=
      mul_le_mul_of_nonneg_right hS (mul_nonneg hC (Real.rpow_nonneg hs.le _))
    _ = 2*(k+1)*3^k*C*s^(q-(k:ℝ)) := by
      rw [Real.rpow_sub hs,Real.rpow_natCast,div_pow]
      ring

section Projection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]
  [MeasurableSpace (H →L[ℝ] H)] [BorelSpace (H →L[ℝ] H)]

def renProjection (W : Submodule ℝ H) : H →L[ℝ] H :=
  W.subtypeL.comp W.orthogonalProjection

omit [MeasurableSpace (H →L[ℝ] H)] [BorelSpace (H →L[ℝ] H)] in
theorem renProjection_norm (W : Submodule ℝ H) : ‖renProjection W‖ ≤ 1 := by
  unfold renProjection
  calc
    ‖W.subtypeL.comp W.orthogonalProjection‖ ≤
        ‖W.subtypeL‖ * ‖W.orthogonalProjection‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 := by
      calc
        ‖W.subtypeL‖ * ‖W.orthogonalProjection‖ ≤ 1*1 :=
          mul_le_mul W.norm_subtypeL_le W.orthogonalProjection_norm_le (by positivity) zero_le_one
        _ = 1 := one_mul _

def renPlaneOperators (m : ℕ) : Set (H →L[ℝ] H) :=
  {P | ∃ W : Submodule ℝ H, Module.finrank ℝ W = m ∧ P = renProjection W}

/-- The test representatives are genuine m-dimensional orthogonal
projections, not arbitrary rounded operators. Operator-norm packing
gives the same polynomial bound as entrywise rounding. -/
theorem ren_actual_projection_net (μ : Measure (H →L[ℝ] H)) [μ.IsAddHaarMeasure]
    (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ S : Finset (renPlaneOperators (H := H) m),
      (S.card : ℝ) ≤ (2/s+1)^Module.finrank ℝ (H →L[ℝ] H) ∧
      ∀ W : Submodule ℝ H, Module.finrank ℝ W = m →
        ∃ Q ∈ S, ∀ x : H, ‖x‖ ≤ 1 → ∀ r : ℝ,
          ‖x-renProjection W x‖ ≤ r → ‖x-Q.1 x‖ ≤ r+s := by
  have hA : renPlaneOperators (H := H) m ⊆ closedBall 0 1 := by
    rintro P ⟨W,_,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact renProjection_norm W
  obtain ⟨S,hS,hn⟩ := ren_bounded_test_net μ _ 1 s zero_le_one hs hA
  refine ⟨S,by simpa using hS,?_⟩
  intro W hd
  obtain ⟨Q,hQ,hPQ⟩ := hn ⟨renProjection W,⟨W,hd,rfl⟩⟩
  change dist (renProjection W) Q.1 ≤ s at hPQ
  rw [dist_eq_norm] at hPQ
  exact ⟨Q,hQ,fun x hx r h => ren_operator_band_enlarge _ _ hPQ x hx h⟩

end Projection

end
end Falconer
