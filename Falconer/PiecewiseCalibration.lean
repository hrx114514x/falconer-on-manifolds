import Falconer.CoordinateMetricCalibration

/-! Calibration on a finite sequence of joined coordinate pieces. Derivatives
at the joins need not agree: only the interior of each piece is differentiated.
Degenerate pieces and an empty sequence are permitted. -/

open Set MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Falconer

theorem piecewise_norm_increment_le
    {V : Type*} [SeminormedAddCommGroup V] (p : ℕ → V) (c : ℕ → ℝ)
    {m : ℝ} (hm : 0 ≤ m) (n : ℕ)
    (h : ∀ i < n, m * ‖p (i + 1) - p i‖ ≤ c i) :
    m * ‖p n - p 0‖ ≤ ∑ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    have h₁ := h n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    calc
      _ = m * ‖(p (n + 1) - p n) + (p n - p 0)‖ := by rw [sub_add_sub_cancel]
      _ ≤ m * (‖p (n + 1) - p n‖ + ‖p n - p 0‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hm
      _ ≤ _ := by rw [mul_add]; linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite list of pieces represented by indices smaller than `n`.
The maps may be extended off their own intervals independently. -/
structure CoordinatePieces (n : ℕ) (p : ℕ → E) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  γ : ℕ → ℝ → E
  v : ℕ → ℝ → E
  ordered : ∀ i < n, a i ≤ b i
  left : ∀ i < n, γ i (a i) = p i
  right : ∀ i < n, γ i (b i) = p (i + 1)
  continuous : ∀ i < n, ContinuousOn (γ i) (Icc (a i) (b i))
  velocity : ∀ i < n, ContinuousOn (v i) (Icc (a i) (b i))
  deriv : ∀ i < n, ∀ t ∈ Ioo (a i) (b i), HasDerivAt (γ i) (v i t) t

theorem CoordinatePieces.phase_le_sum {n : ℕ} {p : ℕ → E}
    (P : CoordinatePieces n p) {D : Set E} {G : E → E →L[ℝ] E}
    {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G D) (hT : ContinuousOn T D)
    (hφ : ∀ x ∈ D, HasFDerivAt φ (innerSL ℝ (G x (T x))) x)
    (hpos : ∀ x ∈ D, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ D, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hunit : ∀ x ∈ D, ⟪G x (T x),T x⟫_ℝ = 1)
    (hmap : ∀ i < n, MapsTo (P.γ i) (Icc (P.a i) (P.b i)) D) :
    |φ (p n) - φ (p 0)| ≤ ∑ i ∈ Finset.range n,
      ∫ t in P.a i..P.b i, coordinateMetricSpeed (E := E) G (P.γ i t) (P.v i t) := by
  simpa only [one_mul, Real.norm_eq_abs] using
    (piecewise_norm_increment_le (φ ∘ p) (fun i ↦ ∫ t in P.a i..P.b i,
      coordinateMetricSpeed (E := E) G (P.γ i t) (P.v i t)) (m := 1) zero_le_one n (by
      intro i hi
      simpa only [Function.comp_apply, one_mul, Real.norm_eq_abs, P.left i hi, P.right i hi] using
        coordinateMetricPhase_path_lower_bound hG hT hφ hpos hsym hunit
          (P.ordered i hi) (hmap i hi) (P.continuous i hi) (P.velocity i hi) (P.deriv i hi)))

/-- Allows any speed on each interval, in particular pulled-back intrinsic
speed on the prefix before first exit. -/
theorem CoordinatePieces.displacement_le_sum {n : ℕ} {p : ℕ → E}
    (P : CoordinatePieces n p) (speed : ℕ → ℝ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hint : ∀ i < n, IntervalIntegrable (speed i) volume (P.a i) (P.b i))
    (hbound : ∀ i < n, ∀ t ∈ Ioo (P.a i) (P.b i), m * ‖P.v i t‖ ≤ speed i t) :
    m * ‖p n - p 0‖ ≤ ∑ i ∈ Finset.range n, ∫ t in P.a i..P.b i, speed i t := by
  apply piecewise_norm_increment_le _ _ hm n
  intro i hi
  simpa only [P.left i hi, P.right i hi] using
    projected_displacement_le_length (P.ordered i hi) hm (P.continuous i hi)
      (P.velocity i hi) (P.deriv i hi) (hint i hi) (hbound i hi)

theorem CoordinatePieces.exit_margin_le_sum {n : ℕ} {p : ℕ → E}
    (P : CoordinatePieces n p) (speed : ℕ → ℝ → ℝ) {m R r : ℝ} (hm : 0 ≤ m)
    (hstart : ‖p 0‖ ≤ r) (hexit : R ≤ ‖p n‖)
    (hint : ∀ i < n, IntervalIntegrable (speed i) volume (P.a i) (P.b i))
    (hbound : ∀ i < n, ∀ t ∈ Ioo (P.a i) (P.b i), m * ‖P.v i t‖ ≤ speed i t) :
    m * (R - r) ≤ ∑ i ∈ Finset.range n, ∫ t in P.a i..P.b i, speed i t := by
  apply le_trans _ (P.displacement_le_sum speed hm hint hbound)
  apply mul_le_mul_of_nonneg_left _ hm
  linarith [norm_sub_norm_le (p n) (p 0)]

/-- Truncate the prefix at any time of its last piece, including either
endpoint. Thus an exit time at a breakpoint needs no separate case. -/
def CoordinatePieces.truncate {n : ℕ} {p : ℕ → E} (P : CoordinatePieces n p)
    {k : ℕ} (hk : k < n) {t : ℝ} (ht : t ∈ Icc (P.a k) (P.b k)) :
    CoordinatePieces (k+1) (fun i ↦ if i = k+1 then P.γ k t else p i) where
  a := P.a
  b i := if i = k then t else P.b i
  γ := P.γ
  v := P.v
  ordered i hi := by
    by_cases h : i = k
    · subst i; simpa using ht.1
    · simpa [h] using P.ordered i (by omega)
  left i hi := by
    have h : i ≠ k+1 := by omega
    simpa [h] using P.left i (by omega)
  right i hi := by
    by_cases h : i = k
    · subst i; simp
    · have hh : i+1 ≠ k+1 := by omega
      simpa [h,hh] using P.right i (by omega)
  continuous i hi := by
    apply (P.continuous i (by omega)).mono
    intro x hx
    refine ⟨hx.1,?_⟩
    by_cases h : i = k
    · subst i; exact (by simpa using hx.2 : x ≤ t).trans ht.2
    · simpa [h] using hx.2
  velocity i hi := by
    apply (P.velocity i (by omega)).mono
    intro x hx
    refine ⟨hx.1,?_⟩
    by_cases h : i = k
    · subst i; exact (by simpa using hx.2 : x ≤ t).trans ht.2
    · simpa [h] using hx.2
  deriv i hi x hx := by
    apply P.deriv i (by omega) x
    refine ⟨hx.1,?_⟩
    by_cases h : i = k
    · subst i; exact (by simpa using hx.2 : x < t).trans_le ht.2
    · simpa [h] using hx.2

theorem CoordinatePieces.truncate_cost_le {n : ℕ} {p : ℕ → E} (P : CoordinatePieces n p)
    {k : ℕ} (hk : k < n) {t : ℝ} (ht : t ∈ Icc (P.a k) (P.b k))
    (speed : ℕ → ℝ → ℝ)
    (hint : IntervalIntegrable (speed k) volume (P.a k) (P.b k))
    (hpos : ∀ i < n, ∀ x ∈ Icc (P.a i) (P.b i), 0 ≤ speed i x) :
    (∑ i ∈ Finset.range (k+1), ∫ x in (P.truncate hk ht).a i..(P.truncate hk ht).b i,
      speed i x) ≤ ∑ i ∈ Finset.range n, ∫ x in P.a i..P.b i, speed i x := by
  change (∑ i ∈ Finset.range (k+1), ∫ x in P.a i..(if i = k then t else P.b i),
    speed i x) ≤ _
  have hh : (∑ i ∈ Finset.range k, ∫ x in P.a i..(if i = k then t else P.b i), speed i x) =
      ∑ i ∈ Finset.range k, ∫ x in P.a i..P.b i, speed i x := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
  rw [Finset.sum_range_succ, hh, if_pos rfl]
  calc
    _ ≤ (∑ i ∈ Finset.range k, ∫ x in P.a i..P.b i, speed i x) +
          (∫ x in P.a k..P.b k, speed k x) := by
      apply add_le_add_left
      apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 _ hint
      change ∀ᵐ x ∂(volume.restrict (Ioc (P.a k) (P.b k))), 0 ≤ speed k x
      rw [ae_restrict_iff' measurableSet_Ioc]

      exact Filter.Eventually.of_forall fun x hx ↦ hpos k hk x ⟨hx.1.le,hx.2⟩
    _ = ∑ i ∈ Finset.range (k+1), ∫ x in P.a i..P.b i, speed i x :=
      (Finset.sum_range_succ _ _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.succ_le_of_lt hk)
      · intro i hi _
        exact intervalIntegral.integral_nonneg (P.ordered i (Finset.mem_range.mp hi))
          (hpos i (Finset.mem_range.mp hi))

/-- An exiting competitor needs coordinates only on its first-exit
prefix. The total cost need only dominate that prefix's length. -/
theorem CoordinatePieces.phase_le_of_exit_prefix {n : ℕ} {p : ℕ → E}
    (P : CoordinatePieces n p) (speed : ℕ → ℝ → ℝ) {m R r L gap : ℝ} (hm : 0 ≤ m)
    (hstart : ‖p 0‖ ≤ r) (hexit : R ≤ ‖p n‖)
    (hint : ∀ i < n, IntervalIntegrable (speed i) volume (P.a i) (P.b i))
    (hbound : ∀ i < n, ∀ t ∈ Ioo (P.a i) (P.b i), m * ‖P.v i t‖ ≤ speed i t)
    (hgap : |gap| ≤ m * (R - r))
    (hprefix : (∑ i ∈ Finset.range n, ∫ t in P.a i..P.b i, speed i t) ≤ L) :
    |gap| ≤ L :=
  hgap.trans ((P.exit_margin_le_sum speed hm hstart hexit hint hbound).trans hprefix)

/-- The closed cells of a finite partition cover its full interval, also
when breakpoints coincide or the target is itself a breakpoint. -/
theorem exists_piece_index_of_mem_breakpoint_interval
    (ℓ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (ℓ 0) (ℓ n)) :
    ∃ k < n, t ∈ Icc (ℓ k) (ℓ (k+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : ℓ n ≤ t
    · exact ⟨n, Nat.lt_succ_self n, h, ht.2⟩
    · have hn' : 0 < n := by
        by_contra hh
        have hh' : n = 0 := by omega
        exact h (by simpa [hh'] using ht.1)
      obtain ⟨k,hk,hkt⟩ := ih hn' ⟨ht.1,(lt_of_not_ge h).le⟩
      exact ⟨k,Nat.lt_succ_of_lt hk,hkt⟩

end Falconer
