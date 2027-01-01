import Falconer.ActualRetainedWitnessCount
import Falconer.ForwardAngularCap
import Falconer.Frostman

/-! Quantitative parallel tests: shell counts times the actual spherical
two-cap mass, with the diagonal paid separately. The prepared cap Frostman
bound and the occupied-cell profile are explicit inputs, not conclusions. -/
open Set Metric MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer

theorem angular_twoCap_frostman_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (D : Set E) (w : E)
    {s C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hF : ∀ q : E, ∀ ρ > 0, μ (closedBall q ρ) ≤ ENNReal.ofReal (C * ρ^s))
    (hcap : D ⊆ closedBall w r ∪ closedBall (-w) r) :
    μ D ≤ ENNReal.ofReal (2*C*r^s) := by
  calc
    μ D ≤ μ (closedBall w r) + μ (closedBall (-w) r) :=
      (measure_mono hcap).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C*r^s) + ENNReal.ofReal (C*r^s) :=
      add_le_add (hF _ _ hr) (hF _ _ hr)
    _ = ENNReal.ofReal (2*C*r^s) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Model occupancy count: disjoint child cells have mass at least
mₚ and the containing region at most Mⱼ. -/
theorem occupied_count_le_mass_ratio {L X : Type*} [MeasurableSpace X]
    (s : Finset L) (Q : L → Set X) (U : Set X) (μ : Measure X)
    {mp Mj : ℝ≥0∞} (hp : mp ≠ 0) (hfin : mp ≠ ⊤)
    (hQ : ∀ l ∈ s, MeasurableSet (Q l))
    (hdisj : PairwiseDisjoint (↑s : Set L) Q)
    (hlow : ∀ l ∈ s, mp ≤ μ (Q l))
    (hsub : ∀ l ∈ s, Q l ⊆ U)
    (hup : μ U ≤ Mj) :
    (s.card : ℝ≥0∞) ≤ Mj / mp := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl hfin)).2
  exact (occupied_count_mul_mass s Q U μ mp hQ hdisj hlow hsub).trans hup

/-- The profile exponent is in depth units: (m_j) here is
(N m(j/N)) in the manuscript. The factor from the cap aperture cancels
the baseline slope (S), leaving precisely the A-profile difference. -/
theorem directional_profile_shell {m : ℕ → ℝ} {j p : ℕ}
    {S K C k : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hprof : m p - S*(p:ℝ) - (m j - S*(j:ℝ)) ≤ k) :
    (K * (2:ℝ)^(m p-m j)) * (C * (2:ℝ)^(S*((j:ℝ)-p))) ≤
      K*C*(2:ℝ)^k := by
  calc
    _ = K*C*(2:ℝ)^(m p - S*(p:ℝ) - (m j-S*(j:ℝ))) := by
      calc
        _ = K*C*((2:ℝ)^(m p-m j)*(2:ℝ)^(S*((j:ℝ)-p))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hprof) (mul_nonneg hK hC)

/-- Width proportional to (2^{-p}) yields shell aperture at most a
constant times (2^{j-p}). The center distance lower bound is only
imposed on the nonself shell. -/
theorem directional_shell_aperture {j p : ℕ} {c w d τ : ℝ}
    (hc : 0 ≤ c) (hw : 0 ≤ w) (hd : 0 < d)
    (hlow : (2:ℝ)^(-(j:ℝ)) ≤ d)
    (htau : τ ≤ w*(2:ℝ)^(-(p:ℝ))) :
    c*τ/d ≤ c*w*(2:ℝ)^((j:ℝ)-p) := by
  have hpos : (0:ℝ)<2 := by norm_num
  have hbase : 0 < (2:ℝ)^(-(j:ℝ)) := Real.rpow_pos_of_pos hpos _
  calc
    c*τ/d ≤ (c*(w*(2:ℝ)^(-(p:ℝ))))/d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htau hc) hd.le
    _ ≤ (c*(w*(2:ℝ)^(-(p:ℝ))))/(2:ℝ)^(-(j:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hbase hlow
    _ = _ := by
      rw [← mul_assoc, mul_div_assoc, ← Real.rpow_sub hpos]
      congr 2
      ring

/-- The off-diagonal shell expectation is bounded by a single profile
maximum. A finite shell labelling suffices; no dyadic cube boundary
regularity is assumed. -/
theorem directional_shell_sum {L : Type*} (s : Finset L) (level : L → ℕ)
    (J : Finset ℕ) (bound : L → ℝ≥0∞)
    (m : ℕ → ℝ) (p : ℕ) {S K C k : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hlevels : ∀ l ∈ s, level l ∈ J)
    (hcount : ∀ j ∈ J,
      ((s.filter fun l => level l = j).card : ℝ) ≤ K*(2:ℝ)^(m p-m j))
    (hcap : ∀ l ∈ s, bound l ≤ ENNReal.ofReal (C*(2:ℝ)^(S*((level l:ℝ)-p))))
    (hprof : ∀ j ∈ J, m p-S*(p:ℝ)-(m j-S*(j:ℝ)) ≤ k) :
    ∑ l ∈ s, bound l ≤ (J.card : ℝ≥0∞)*ENNReal.ofReal (K*C*(2:ℝ)^k) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hlevels]
  calc
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (K*C*(2:ℝ)^k) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _l ∈ s.filter (fun l => level l = j),
            ENNReal.ofReal (C*(2:ℝ)^(S*((j:ℝ)-p))) := by
          apply Finset.sum_le_sum
          intro l hl
          have hm := Finset.mem_filter.mp hl
          simpa [hm.2] using hcap l hm.1
        _ = ((s.filter fun l => level l = j).card : ℝ≥0∞)*
            ENNReal.ofReal (C*(2:ℝ)^(S*((j:ℝ)-p))) := by simp [nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (K*C*(2:ℝ)^k) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          exact (mul_le_mul_of_nonneg_right (hcount j hj) (by positivity)).trans
            (directional_profile_shell hK hC (hprof j hj))
    _ = _ := by simp [nsmul_eq_mul]

/-- If the actual two caps satisfy the prepared spherical Frostman
estimate, the bound for the mean and hence bad angular mass has the
manuscript's profile exponent. A self pair is never divided by distance. -/
theorem directional_parallel_bad_mass {L E : Type*} [DecidableEq L]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (s : Finset L) (a : L) (ha : a ∈ s) (D : L → Set E)
    (μ : Measure E) (hm : ∀ l ∈ s, MeasurableSet (D l))
    (q : L → E) (level : L → ℕ) (J : Finset ℕ) (m : ℕ → ℝ) (p : ℕ)
    {S K C A k : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : 0 < A)
    (hF : ∀ x : E, ∀ r > 0, μ (closedBall x r) ≤ ENNReal.ofReal (C*r^S))
    (hcap : ∀ l ∈ s.erase a, D l ⊆
      closedBall (q l) (A*(2:ℝ)^((level l:ℝ)-p)) ∪
      closedBall (-q l) (A*(2:ℝ)^((level l:ℝ)-p)))
    (hlevels : ∀ l ∈ s.erase a, level l ∈ J)
    (hcount : ∀ j ∈ J,
      (((s.erase a).filter fun l => level l = j).card : ℝ) ≤ K*(2:ℝ)^(m p-m j))
    (hprof : ∀ j ∈ J, m p-S*(p:ℝ)-(m j-S*(j:ℝ)) ≤ k)
    (N : ℝ≥0∞) :
    N * μ {ω | N ≤ parallelTestCount s D ω} ≤
      μ univ + (J.card : ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*(2:ℝ)^k) := by
  let b := fun l => ENNReal.ofReal ((2*C*A^S)*(2:ℝ)^(S*((level l:ℝ)-p)))
  have hb : ∀ l ∈ s.erase a, μ (D l) ≤ b l := by
    intro l hl
    have hh := angular_twoCap_frostman_bound μ (D l) (q l) hC
      (show 0 < A*(2:ℝ)^((level l:ℝ)-p) by positivity) hF (hcap l hl)
    unfold b
    refine hh.trans_eq ?_
    congr 1
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm ((level l:ℝ)-p) S]
    ring
  apply (parallelTestCount_bad_mass s D μ hm N).trans
  rw [← Finset.sum_erase_add _ _ ha, add_comm]
  apply add_le_add (measure_mono (subset_univ _))
  exact (Finset.sum_le_sum hb).trans
    (directional_shell_sum (s.erase a) level J b m p hK (by positivity) hlevels hcount (fun _ _ => le_rfl) hprof)

/-- A uniform forward Lipschitz relation transfers prepared directional
Frostman mass to angular caps on the admissible fibre. -/
theorem angular_fibre_frostman_transfer {X A Y : Type*}
    [MeasurableSpace X] [PseudoMetricSpace A] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) {S : Set X} {U : Set A} {w : X → A} {dir : X → Y}
    (hm : Measurable dir) {T : A → Y} {L : NNReal} (hL : 0 < L)
    (hT : LipschitzOnWith L T U) (hw : MapsTo w S U)
    (hdir : ∀ x ∈ S, dir x = T (w x)) {a : A} (ha : a ∈ U)
    {δ s C : ℝ} (hδ : 0 < δ)
    (hF : ∀ y : Y, ∀ r > 0, (Measure.map dir μ) (closedBall y r) ≤ ENNReal.ofReal (C*r^s)) :
    μ (S ∩ w ⁻¹' closedBall a δ) ≤ ENNReal.ofReal (C*((L:ℝ)*δ)^s) :=
  (measure_angularCap_le_directionCap μ hm hT hw hdir ha δ).trans (hF _ _ (by positivity))


/-- Start with the genuine physical angular covector test, and enlarge
its two caps using the shell distance lower bound. This is the direct
interface from the actual phase theorem, not a purported construction
of good directional laws from the endpoint Frostman hypothesis. -/
theorem directional_actual_shell_caps {L E : Type*} [DecidableEq L]
    [NormedAddCommGroup E]
    (s : Finset L) (a : L) (point : L → E) (B : E → L → E)
    (D : L → Set E) (q : L → E) (level : L → ℕ) (p : ℕ)
    {c w τ : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (htau : τ ≤ w*(2:ℝ)^(-(p:ℝ)))
    (hlow : ∀ l ∈ s.erase a, (2:ℝ)^(-(level l:ℝ)) ≤ dist (point l) (point a))
    (hactual : ∀ l ∈ s.erase a, ∀ ω, ‖ω‖ = 1 →
      ‖B ω l-B ω a‖ ≤ τ → dist ω (q l) ≤ c*τ/dist (point l) (point a) ∨
      dist ω (-q l) ≤ c*τ/dist (point l) (point a))
    (hD : ∀ l ∈ s.erase a, ∀ ω ∈ D l, ‖ω‖ = 1 ∧ ‖B ω l-B ω a‖ ≤ τ) :
    ∀ l ∈ s.erase a, D l ⊆
      closedBall (q l) ((c*w)*(2:ℝ)^((level l:ℝ)-p)) ∪
      closedBall (-q l) ((c*w)*(2:ℝ)^((level l:ℝ)-p)) := by
  intro l hl ω hω
  have hd : 0 < dist (point l) (point a) :=
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le (hlow l hl)
  have hR := directional_shell_aperture hc hw hd (hlow l hl) htau
  rcases hactual l hl ω (hD l hl ω hω).1 (hD l hl ω hω).2 with h | h
  · exact Or.inl (mem_closedBall.mpr (h.trans hR))
  · exact Or.inr (mem_closedBall.mpr (h.trans hR))


/-- Absorb the self term and finite number of shells into the test
threshold. This is the exact Markov loss, in dyadic depth units. -/
theorem directional_markov_profile_loss (μ : ℝ≥0∞) {M k ε : ℝ}
    (hM : 0 ≤ M) (hk : 0 ≤ k)
    (h : ENNReal.ofReal ((1+M)*(2:ℝ)^(k+ε))*μ ≤
      1+ENNReal.ofReal (M*(2:ℝ)^k)) :
    μ ≤ ENNReal.ofReal ((2:ℝ)^(-ε)) := by
  have hpos : 0 < (1+M)*(2:ℝ)^(k+ε) := by positivity
  have hthreshold : ENNReal.ofReal ((1+M)*(2:ℝ)^(k+ε)) ≠ 0 := by positivity
  have hfin : ENNReal.ofReal ((1+M)*(2:ℝ)^(k+ε)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : μ ≤ (1+ENNReal.ofReal (M*(2:ℝ)^k)) /
      ENNReal.ofReal ((1+M)*(2:ℝ)^(k+ε)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hthreshold) (Or.inl hfin)).2 (by simpa [mul_comm] using h)
  apply hb.trans
  apply (ENNReal.div_le_iff hthreshold hfin).2
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpow : ((2:ℝ)^(-ε)) * (2:ℝ)^(k+ε) = (2:ℝ)^k := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring
  rw [show (2:ℝ)^(-ε)*((1+M)*(2:ℝ)^(k+ε)) = (1+M)*(2:ℝ)^k by
    rw [mul_left_comm,hpow]]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 1 ≤ (2:ℝ)^k := Real.one_le_rpow (by norm_num) hk
  nlinarith

/-- Conditioning divides the original ball mass by the anchor mass.
No independence of the cells or angular parameter is needed. -/
theorem conditional_ball_mass_le_ratio {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (U : Set X) {mp M : ℝ≥0∞}
    (hp : mp ≤ μ U) (x : X) (r : ℝ)
    (hball : μ (closedBall x r) ≤ M) :
    ((μ U)⁻¹ • μ.restrict U) (closedBall x r) ≤ M / mp := by
  rw [Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm M]
  exact mul_le_mul (ENNReal.inv_le_inv.mpr hp)
    ((Measure.restrict_le_self _).trans hball) (by simp) (by simp)

/-- At a smaller depth j, the rescaled conditional radius is 2^(p-j).
Paying model mass M(j)/M(p) gives precisely the conditional Frostman
loss A(p)-min A. This only converts the prepared profile, not the
directional bootstrap. -/
theorem conditional_profile_radius_loss {m : ℕ → ℝ} {j p : ℕ}
    {S K k : ℝ} (hK : 0 ≤ K)
    (hprof : m p-S*(p:ℝ)-(m j-S*(j:ℝ)) ≤ k) :
    K*(2:ℝ)^(m p-m j) ≤ K*(2:ℝ)^k*((2:ℝ)^((p:ℝ)-j))^S := by
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

end Falconer
