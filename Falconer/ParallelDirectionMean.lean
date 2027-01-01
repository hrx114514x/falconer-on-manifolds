import Falconer.ActualDirectionalOccupancy

/-! The actual parallel-test annuli in the prepared endpoint class.
No untruncated cap estimate is required below the finest scale. -/
open Set Metric MeasureTheory
open Classical
open scoped ENNReal BigOperators
namespace Falconer

/-- The two adjacent dyadic scales differ by exactly two. -/
theorem parallelDepth_succ (j : ℕ) :
    (2:ℝ)^(-(j:ℝ)) = 2 * (2:ℝ)^(-((j+1:ℕ):ℝ)) := by
  calc
    _ = (2:ℝ)^((1:ℝ) + -((j+1:ℕ):ℝ)) := by congr 1; push_cast; ring
    _ = _ := by rw [Real.rpow_add (by norm_num : 0 < (2:ℝ)), Real.rpow_one]

/-- The annulus labels can be chosen in the *closed* depth range even
at the two endpoints of a truncated grid. The diagonal is excluded
by the finest-grid separation assumption. -/
theorem parallelDepth_annulus {g p : ℕ} (hgp : g ≤ p) {D C : ℝ}
    (hC : 2 ≤ C) (hmin : (2:ℝ)^(-(p:ℝ)) ≤ D)
    (hmax : D ≤ C*(2:ℝ)^(-(g:ℝ))) :
    ∃ j ∈ Finset.Icc g p, (2:ℝ)^(-(j:ℝ)) ≤ D ∧ D ≤ C*(2:ℝ)^(-(j:ℝ)) := by
  induction p, hgp using Nat.le_induction with
  | base =>
      exact ⟨g, by simp, hmin, hmax⟩
  | succ p hp ih =>
      by_cases h : D ≤ C*(2:ℝ)^(-((p+1:ℕ):ℝ))
      · exact ⟨p+1, Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,hmin,h⟩
      · have h' : (2:ℝ)^(-(p:ℝ)) ≤ D := by
          rw [parallelDepth_succ]
          exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans (le_of_lt (lt_of_not_ge h))
        obtain ⟨j,hj,hl,hu⟩ := ih h'
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩,hl,hu⟩

/-- Cap estimates at radii at least the finest scale extend to large
radii by using the original subprobability, not the Frostman bound. -/
theorem parallelCap_large {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (hsub : μ univ ≤ 1) (q : E)
    {r rmin C S : ℝ} (hrmin : 0 < rmin) (hr : rmin ≤ r)
    (hC : 1 ≤ C) (hS : 0 ≤ S)
    (hF : ∀ ρ, rmin ≤ ρ → ρ ≤ 1 → μ (closedBall q ρ) ≤ ENNReal.ofReal (C*ρ^S)) :
    μ (closedBall q r) ≤ ENNReal.ofReal (C*r^S) := by
  by_cases h : r ≤ 1
  · exact hF _ hr h
  · calc
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ ≤ 1 := hsub
      _ ≤ ENNReal.ofReal (C*r^S) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hpow : 1 ≤ r^S := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hS
        nlinarith

/-- Enlarged aperture lies above the finest scale, including the
shortest annulus at the terminal depth. -/
theorem parallelCap_radius_above_finest {j p N : ℕ} (hp : p ≤ N) {A : ℝ}
    (hA : 1 ≤ A) :
    (2:ℝ)^(-(N:ℝ)) ≤ A*(2:ℝ)^((j:ℝ)-p) := by
  have h : -(N:ℝ) ≤ (j:ℝ)-p := by
    have hp' : (p:ℝ) ≤ N := by exact_mod_cast hp
    have hj : (0:ℝ) ≤ j := by positivity
    linarith
  calc
    _ ≤ (2:ℝ)^((j:ℝ)-p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA
        (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _)

/-- The finite mean/Markov estimate with truncated cap input. The
diagonal is paid once via the direction subprobability. -/
theorem parallelTest_truncated_cap_bad_mass {L E : Type*} [DecidableEq L]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (s : Finset L) (a : L) (ha : a ∈ s) (D : L → Set E)
    (μ : Measure E) (hm : ∀ l ∈ s, MeasurableSet (D l))
    (q : L → E) (level : L → ℕ) (J : Finset ℕ) (m : ℕ → ℝ) (p N : ℕ)
    (hp : p ≤ N) (hsub : μ univ ≤ 1)
    {S K C A k : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hF : ∀ x : E, ∀ r, (2:ℝ)^(-(N:ℝ)) ≤ r → r ≤ 1 →
      μ (closedBall x r) ≤ ENNReal.ofReal (C*r^S))
    (hcap : ∀ l ∈ s.erase a, D l ⊆
      closedBall (q l) (A*(2:ℝ)^((level l:ℝ)-p)) ∪
      closedBall (-q l) (A*(2:ℝ)^((level l:ℝ)-p)))
    (hlevels : ∀ l ∈ s.erase a, level l ∈ J)
    (hcount : ∀ j ∈ J,
      (((s.erase a).filter fun l => level l = j).card : ℝ) ≤ K*(2:ℝ)^(m p-m j))
    (hprof : ∀ j ∈ J, m p-S*(p:ℝ)-(m j-S*(j:ℝ)) ≤ k)
    (T : ℝ≥0∞) :
    T * μ {ω | T ≤ parallelTestCount s D ω} ≤
      1 + (J.card : ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*(2:ℝ)^k) := by
  let b := fun l => ENNReal.ofReal ((2*C*A^S)*(2:ℝ)^(S*((level l:ℝ)-p)))
  have hb : ∀ l ∈ s.erase a, μ (D l) ≤ b l := by
    intro l hl
    let r := A*(2:ℝ)^((level l:ℝ)-p)
    have hrad : (2:ℝ)^(-(N:ℝ)) ≤ r := parallelCap_radius_above_finest hp hA
    have hc (x : E) : μ (closedBall x r) ≤ ENNReal.ofReal (C*r^S) :=
      parallelCap_large μ hsub x (by positivity) hrad hC hS (hF x)
    calc
      _ ≤ μ (closedBall (q l) r) + μ (closedBall (-q l) r) :=
        (measure_mono (hcap l hl)).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (C*r^S) + ENNReal.ofReal (C*r^S) := add_le_add (hc _) (hc _)
      _ = b l := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        unfold b r
        congr 1
        rw [Real.mul_rpow (by linarith : 0 ≤ A) (by positivity),
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm ((level l:ℝ)-p) S]
        ring
  apply (parallelTestCount_bad_mass s D μ hm T).trans
  rw [← Finset.sum_erase_add _ _ ha, add_comm]
  apply add_le_add ((measure_mono (subset_univ _)).trans hsub)
  exact (Finset.sum_le_sum hb).trans
    (directional_shell_sum (s.erase a) level J b m p hK (by positivity) hlevels hcount
      (fun _ _ => le_rfl) hprof)


/-- Distinct actual translated lattice indices have distance at least
the lattice spacing, so terminal depth separation is not a new input. -/
theorem parallelGrid_separation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {d : ℕ}
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    {z w : Fin d → ℤ} (hne : z ≠ w) :
    h ≤ dist (retainedGridCenter basis o h z) (retainedGridCenter basis o h w) := by
  classical
  have hex : ∃ i, z i ≠ w i := by
    by_contra hn
    push_neg at hn
    exact hne (funext hn)
  obtain ⟨i,hi⟩ := hex
  have hz : (1:ℤ) ≤ |z i-w i| := by
    have hn : |z i-w i| ≠ 0 := by rw [ne_eq, abs_eq_zero]; exact sub_ne_zero.mpr hi
    have hp : 0 ≤ |z i-w i| := abs_nonneg _
    omega
  have hz' : (1:ℝ) ≤ ((|z i-w i| : ℤ):ℝ) := by exact_mod_cast hz
  have H := hz'.trans (retainedGridCenter_coordinate_le basis o hh z w i)
  rw [inv_mul_eq_div, le_div_iff₀ hh,one_mul] at H
  exact H

/-- Actual finite ball counts bound each chosen annulus. The direction
law is on a single anchor, and the geometric incidence centres may be
chosen independently for each nonself label (no angle selection). -/
theorem parallelTest_actual_annuli_bad_mass {L E : Type*} [DecidableEq L]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (s : Finset L) (a : L) (ha : a ∈ s) (point : L → E)
    (B : E → L → E) (D : L → Set E)
    (μ : Measure E) (hm : ∀ l ∈ s, MeasurableSet (D l))
    (q : L → E) (m : ℕ → ℝ) {g p N : ℕ} (hgp : g ≤ p)
    (hp : p ≤ N) (hsub : μ univ ≤ 1)
    {S K C A k c w τ R : ℝ}
    (hS : 0 ≤ S) (hK : 0 ≤ K) (hC : 1 ≤ C) (hA : 1 ≤ A) (hcw : c*w ≤ A)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (hR : 2 ≤ R)
    (htau : τ ≤ w*(2:ℝ)^(-(p:ℝ)))
    (hF : ∀ x : E, ∀ r, (2:ℝ)^(-(N:ℝ)) ≤ r → r ≤ 1 →
      μ (closedBall x r) ≤ ENNReal.ofReal (C*r^S))
    (hlo : ∀ l ∈ s.erase a, (2:ℝ)^(-(p:ℝ)) ≤ dist (point l) (point a))
    (hhi : ∀ l ∈ s.erase a, dist (point l) (point a) ≤ R*(2:ℝ)^(-(g:ℝ)))
    (hactual : ∀ l ∈ s.erase a, ∀ ω, ‖ω‖ = 1 →
      ‖B ω l-B ω a‖ ≤ τ → dist ω (q l) ≤ c*τ/dist (point l) (point a) ∨
      dist ω (-q l) ≤ c*τ/dist (point l) (point a))
    (hD : ∀ l ∈ s.erase a, ∀ ω ∈ D l, ‖ω‖ = 1 ∧ ‖B ω l-B ω a‖ ≤ τ)
    (hcount : ∀ j ∈ Finset.Icc g p,
      ((s.filter fun l => dist (point l) (point a) ≤ R*(2:ℝ)^(-(j:ℝ))).card : ℝ)
        ≤ K*(2:ℝ)^(m p-m j))
    (hprof : ∀ j ∈ Finset.Icc g p, m p-S*(p:ℝ)-(m j-S*(j:ℝ)) ≤ k)
    (T : ℝ≥0∞) :
    T * μ {ω | T ≤ parallelTestCount s D ω} ≤
      1 + ((Finset.Icc g p).card : ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*(2:ℝ)^k) := by
  classical
  have hex : ∀ l ∈ s.erase a, ∃ j ∈ Finset.Icc g p,
      (2:ℝ)^(-(j:ℝ)) ≤ dist (point l) (point a) ∧
      dist (point l) (point a) ≤ R*(2:ℝ)^(-(j:ℝ)) :=
    fun l hl => parallelDepth_annulus hgp hR (hlo l hl) (hhi l hl)
  let level : L → ℕ := fun l =>
    if hl : l ∈ s.erase a then Classical.choose (hex l hl) else g
  have hs (l : L) (hl : l ∈ s.erase a) :
      level l ∈ Finset.Icc g p ∧ (2:ℝ)^(-(level l:ℝ)) ≤ dist (point l) (point a) ∧
        dist (point l) (point a) ≤ R*(2:ℝ)^(-(level l:ℝ)) := by
    simpa only [level,dif_pos hl] using Classical.choose_spec (hex l hl)
  apply parallelTest_truncated_cap_bad_mass s a ha D μ hm q level (Finset.Icc g p) m p N hp hsub
    hS hK hC hA hF _ (fun l hl => (hs l hl).1) _ hprof T
  · intro l hl ω hω
    have H := directional_actual_shell_caps s a point B D q level p hc hw htau
      (fun l hl => (hs l hl).2.1) hactual hD l hl hω
    have hrad := mul_le_mul_of_nonneg_right hcw
      (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) ((level l:ℝ)-p))
    rcases H with H | H
    · exact Or.inl (mem_closedBall.mpr ((mem_closedBall.mp H).trans hrad))
    · exact Or.inr (mem_closedBall.mpr ((mem_closedBall.mp H).trans hrad))
  · intro j hj
    have hsub' : ((s.erase a).filter fun l => level l = j) ⊆
        (s.filter fun l => dist (point l) (point a) ≤ R*(2:ℝ)^(-(j:ℝ))) := by
      intro l hl
      obtain ⟨hl,heq⟩ := Finset.mem_filter.mp hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hl,?_⟩
      simpa [heq] using (hs l hl).2.2
    exact (by exact_mod_cast Finset.card_le_card hsub' :
      (((s.erase a).filter fun l => level l = j).card : ℝ) ≤
      ((s.filter fun l => dist (point l) (point a) ≤ R*(2:ℝ)^(-(j:ℝ))).card : ℝ)).trans (hcount j hj)


/-- Turn the actual truncated-annulus estimate into an exceptional
mass bound, retaining the finite number of shells explicitly. -/
theorem parallelTest_annuli_markov {μbad : ℝ≥0∞} (J : Finset ℕ)
    {K C A S k ε : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (h : ENNReal.ofReal ((1+(J.card:ℝ)*(K*(2*C*A^S)))*(2:ℝ)^(k+ε))*μbad ≤
      1+(J.card : ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*(2:ℝ)^k)) :
    μbad ≤ ENNReal.ofReal ((2:ℝ)^(-ε)) := by
  have heq : (J.card:ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*(2:ℝ)^k) =
      ENNReal.ofReal (((J.card:ℝ)*(K*(2*C*A^S)))*(2:ℝ)^k) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [heq] at h
  exact directional_markov_profile_loss μbad
    (show 0 ≤ (J.card:ℝ)*(K*(2*C*A^S)) by positivity) hk h


/-- The number of clamped annuli is at most the total depth plus one. -/
theorem parallelDepth_shell_count {g p N : ℕ} (hp : p ≤ N) :
    (Finset.Icc g p).card ≤ N+1 := by
  have hsub : Finset.Icc g p ⊆ Finset.range (N+1) := by
    intro j hj
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj).2.trans hp)
  simpa using Finset.card_le_card hsub

/-- The actual finite parallel test, as a measurable function of the
direction. The centres have already been restricted to the finite
anchor neighbourhood. -/
def parallelDirectionEvent {L E : Type*} [NormedAddCommGroup E]
    (B : E → L → E) (a l : L) (τ : ℝ) : Set E :=
  {ω | ‖ω‖ = 1 ∧ ‖B ω l - B ω a‖ ≤ τ}

theorem parallelDirectionEvent_measurable {L E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (B : E → L → E) (a l : L) (τ : ℝ)
    (hB : ∀ l, Continuous (fun ω => B ω l)) :
    MeasurableSet (parallelDirectionEvent B a l τ) :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isClosed_le ((hB l).sub (hB a)).norm continuous_const).measurableSet

theorem parallelDirectionEvent_self {L E : Type*} [NormedAddCommGroup E]
    (B : E → L → E) (a : L) {τ : ℝ} (hτ : 0 ≤ τ) :
    parallelDirectionEvent B a a τ = {ω | ‖ω‖ = 1} := by
  ext ω
  simp [parallelDirectionEvent,hτ]

theorem parallelDirectionEvent_count {L E : Type*} [NormedAddCommGroup E]
    (s : Finset L) (B : E → L → E) (a : L) (τ : ℝ) (ω : E) (hu : ‖ω‖ = 1) :
    parallelTestCount s (fun l => parallelDirectionEvent B a l τ) ω =
      ((s.filter fun l => ‖B ω l-B ω a‖ ≤ τ).card : ℝ≥0∞) := by
  classical
  rw [parallelTestCount_eq]
  simp [parallelDirectionEvent,hu]


/-- Reversal-invariant physical angular covectors provide exactly the
same parallel test in either orientation. -/
theorem parallelDirectionEvent_reversal {L E : Type*} [NormedAddCommGroup E]
    (B : E → L → E) (a l : L) (τ : ℝ)
    (hB : ∀ ω l, B (-ω) l = -(B ω l)) (ω : E) :
    -ω ∈ parallelDirectionEvent B a l τ ↔ ω ∈ parallelDirectionEvent B a l τ := by
  simp only [parallelDirectionEvent,Set.mem_setOf_eq,norm_neg,hB]
  rw [show -(B ω l) - -(B ω a) = -(B ω l-B ω a) by abel,norm_neg]


/-- For the ambient differential of an odd phase the angular covector
is even, yielding the same invariant test. -/
theorem parallelDirectionEvent_evenCovector {L E : Type*} [NormedAddCommGroup E]
    (B : E → L → E) (a l : L) (τ : ℝ)
    (hB : ∀ ω l, B (-ω) l = B ω l) (ω : E) :
    -ω ∈ parallelDirectionEvent B a l τ ↔ ω ∈ parallelDirectionEvent B a l τ := by
  simp [parallelDirectionEvent,hB]


/-- Truncated prepared direction-law bounds transfer to the angular
parameter by the forward map alone. Enlarge its Lipschitz constant
to at least one; the input radius is never below the finest scale. -/
theorem parallelCap_forward_truncated {X A Y : Type*}
    [MeasurableSpace X] [PseudoMetricSpace A] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (hsub : μ univ ≤ 1) {F : Set X} {U : Set A}
    {w : X → A} {dir : X → Y} (hdirM : Measurable dir)
    {T : A → Y} {L : NNReal} (hL : 1 ≤ L) (hT : LipschitzOnWith L T U)
    (hw : MapsTo w F U) (hdir : ∀ x ∈ F, dir x = T (w x)) {a : A} (ha : a ∈ U)
    {rmin r C S : ℝ} (hrmin : 0 < rmin) (hr : rmin ≤ r) (hC : 1 ≤ C) (hS : 0 ≤ S)
    (hF : ∀ y : Y, ∀ ρ, rmin ≤ ρ → ρ ≤ 1 →
      (Measure.map dir μ) (closedBall y ρ) ≤ ENNReal.ofReal (C*ρ^S)) :
    μ (F ∩ w ⁻¹' closedBall a r) ≤ ENNReal.ofReal ((C*(L:ℝ)^S)*r^S) := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hR : rmin ≤ (L:ℝ)*r := hr.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL' (hrmin.le.trans hr))
  have hsub' : (Measure.map dir μ) univ ≤ 1 := by
    rw [Measure.map_apply hdirM MeasurableSet.univ, preimage_univ]
    exact hsub
  calc
    _ ≤ (Measure.map dir μ) (closedBall (T a) ((L:ℝ)*r)) :=
      measure_angularCap_le_directionCap μ hdirM hT hw hdir ha r
    _ ≤ ENNReal.ofReal (C*((L:ℝ)*r)^S) :=
      parallelCap_large _ hsub' (T a) hrmin hR hC hS (hF (T a))
    _ = _ := by rw [Real.mul_rpow L.coe_nonneg (hrmin.le.trans hr),mul_assoc]

end Falconer
