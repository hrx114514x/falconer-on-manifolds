import Falconer.CapPacking
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Actual finite-dimensional covering and annular convolution estimates. -/
open Set Metric MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem frequency_closedBall_unit_cover
    (μ : Measure V) [μ.IsAddHaarMeasure] (u : V) (r : ℝ) (hr : 0 ≤ r) :
    ∃ S : Finset (closedBall u r),
      (∀ x : closedBall u r, ∃ y ∈ S, dist x y ≤ 1) ∧
      (S.card : ℝ) ≤ (2*r+1)^Module.finrank ℝ V := by
  classical
  let U := closedBall u r
  let P (S : Finset U) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 < dist x y
  let K : Set ℕ := {n | ∃ S : Finset U, P S ∧ S.card = n}
  have hpack (S : Finset U) (hS : P S) :
      (S.card : ℝ) ≤ (2*r+1)^Module.finrank ℝ V := by
    have h := card_separated_centers_in_ball μ S (fun x : U => (x : V)) (fun _ _ => rfl)
      u hr zero_lt_one (fun i _ => mem_closedBall.mp i.property)
      (fun i hi j hj hij => (hS i hi j hj hij).le)
    simpa using h
  have hk : BddAbove K := by
    obtain ⟨N,hN⟩ := exists_nat_ge ((2*r+1)^Module.finrank ℝ V)
    refine ⟨N,?_⟩
    rintro n ⟨S,hS,rfl⟩
    exact_mod_cast (hpack S hS).trans hN
  obtain ⟨n,⟨S,hS,hcard⟩,hn⟩ := hk.exists_isGreatest_of_nonempty
    (show K.Nonempty from ⟨0,∅,by simp [P],rfl⟩)
  refine ⟨S,?_,hpack S hS⟩
  intro x
  by_cases hx : ∃ y ∈ S, dist x y ≤ 1
  · exact hx
  exfalso
  have hfar (y : U) (hy : y ∈ S) : 1 < dist x y :=
    lt_of_not_ge (fun h => hx ⟨y,hy,h⟩)
  have hnot : x ∉ S := by
    intro hxS
    have hbad := hfar x hxS
    simp at hbad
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

theorem frequency_closedBall_mass_le
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure V) (M : ℝ≥0∞)
    (hM : ∀ x : V, ν (closedBall x 1) ≤ M) (u : V) (r : ℝ) (hr : 0 ≤ r) :
    ν (closedBall u r) ≤ ENNReal.ofReal ((2*r+1)^Module.finrank ℝ V)*M := by
  obtain ⟨S,hcover,hcard⟩ := frequency_closedBall_unit_cover μ u r hr
  have he : closedBall u r ⊆ ⋃ x ∈ S, closedBall (x:V) 1 := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := hcover ⟨x,hx⟩
    exact mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr hd⟩
  calc
    _ ≤ ν (⋃ x ∈ S, closedBall (x:V) 1) := measure_mono he
    _ ≤ ∑ x ∈ S, ν (closedBall (x:V) 1) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ S, M := Finset.sum_le_sum fun x _ => hM x
    _ = (S.card : ℝ≥0∞)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_right'
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard

theorem frequency_dyadic_mass_le
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure V) (M : ℝ≥0∞)
    (hM : ∀ x : V, ν (closedBall x 1) ≤ M) (u : V) (j : ℕ) :
    ν (closedBall u ((2:ℝ)^(j+1))) ≤
      ENNReal.ofReal ((5:ℝ)^Module.finrank ℝ V) *
      ENNReal.ofReal (((2:ℝ)^Module.finrank ℝ V)^j) * M := by
  apply (frequency_closedBall_mass_le μ ν M hM u _ (by positivity)).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  rw [← pow_mul, Nat.mul_comm (Module.finrank ℝ V) j, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_succ]
  have h : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  linarith

/-- Kernel summands on actual closed balls. No density of the frequency
law is used. -/
def frequencyShellKernel (u : V) (q : ℝ≥0∞) (v : V) : ℝ≥0∞ :=
  ∑' j : ℕ, (closedBall u ((2:ℝ)^(j+1))).indicator (fun _ => q^j) v

theorem frequencyShellKernel_integral_le
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure V) (M q : ℝ≥0∞)
    (hM : ∀ x : V, ν (closedBall x 1) ≤ M) (u : V) :
    ∫⁻ v, frequencyShellKernel u q v ∂ν ≤
      ENNReal.ofReal ((5:ℝ)^Module.finrank ℝ V) * M *
        (∑' j : ℕ, (q * ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ V))^j) := by
  unfold frequencyShellKernel
  rw [lintegral_tsum (fun j => (measurable_const.indicator
    isClosed_closedBall.measurableSet).aemeasurable)]
  calc
    _ = ∑' j : ℕ, q^j * ν (closedBall u ((2:ℝ)^(j+1))) := by
      congr 1
      funext j
      rw [lintegral_indicator isClosed_closedBall.measurableSet, lintegral_const,
        Measure.restrict_apply_univ]
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((5:ℝ)^Module.finrank ℝ V) * M *
        (q * ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ V))^j := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply (mul_le_mul_left' (frequency_dyadic_mass_le μ ν M hM u j) _).trans_eq
      rw [mul_pow]
      simp only [ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)^Module.finrank ℝ V)]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left]


/-- Inverse polynomial bounded pointwise by the actual dyadic ball
sum, with a unit-ball term and no singularity at the origin. -/
theorem frequency_inverse_poly_le_shell (u v : V) (m : ℕ) :
    ENNReal.ofReal ((1+dist v u)⁻¹^m) ≤
      frequencyShellKernel u (ENNReal.ofReal ((2:ℝ)⁻¹^m)) v := by
  classical
  have hex : ∃ j : ℕ, dist v u ≤ (2:ℝ)^(j+1) := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (dist v u) (by norm_num : (1:ℝ)<2)
    refine ⟨j,hj.le.trans ?_⟩
    rw [pow_succ]
    linarith [pow_nonneg (by norm_num : (0:ℝ)≤2) j]
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hlo : (2:ℝ)^j ≤ 1+dist v u := by
    cases hjz : j with
    | zero => simp [dist_nonneg]
    | succ k =>
      have hbad : ¬ dist v u ≤ (2:ℝ)^(k+1) :=
        Nat.find_min hex (by change k < j; omega)
      linarith
  have hpt : ENNReal.ofReal ((1+dist v u)⁻¹^m) ≤
      (ENNReal.ofReal ((2:ℝ)⁻¹^m))^j := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← pow_mul, Nat.mul_comm m j, pow_mul]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (1+dist v u)⁻¹)
      ((inv_le_inv₀ (by positivity) (by positivity)).mpr hlo) m
    simpa only [inv_pow] using h
  apply hpt.trans
  unfold frequencyShellKernel
  have hmem : v ∈ closedBall u ((2:ℝ)^(j+1)) := mem_closedBall.mpr hj
  rw [← Set.indicator_of_mem hmem (fun _ : V => (ENNReal.ofReal ((2:ℝ)⁻¹^m))^j)]
  exact ENNReal.le_tsum j

theorem frequency_inverse_poly_convolution_le
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure V) (M : ℝ≥0∞)
    (hM : ∀ x : V, ν (closedBall x 1) ≤ M) (u : V) (m : ℕ) :
    ∫⁻ v, ENNReal.ofReal ((1+dist v u)⁻¹^m) ∂ν ≤
      ENNReal.ofReal ((5:ℝ)^Module.finrank ℝ V) * M *
        (1-ENNReal.ofReal ((2:ℝ)⁻¹^m)*ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ V))⁻¹ := by
  refine (lintegral_mono fun v => frequency_inverse_poly_le_shell u v m).trans ?_
  simpa only [ENNReal.tsum_geometric] using
    frequencyShellKernel_integral_le μ ν M (ENNReal.ofReal ((2:ℝ)⁻¹^m)) hM u

/-- Outside the doubled support ball all distances are comparable to
the output frequency norm; total input mass controls the tail. -/
theorem frequency_inverse_poly_tail
    (ν : Measure V) (B : ℝ) (hB : 0 ≤ B) (u : V) (hu : 4*B < ‖u‖)
    (hs : ∀ᵐ v ∂ν, ‖v‖ ≤ 2*B) (m : ℕ) :
    ∫⁻ v, ENNReal.ofReal ((1+dist v u)⁻¹^m) ∂ν ≤
      ENNReal.ofReal ((2:ℝ)^m * (1+‖u‖)⁻¹^m) * ν univ := by
  rw [← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hs] with v hv
  have hd : ‖u‖ ≤ ‖v‖ + dist v u := by
    simpa [dist_zero_right,dist_comm,add_comm] using dist_triangle u v (0:V)
  have h : (1+‖u‖)/2 ≤ 1+dist v u := by linarith
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_pow, ← div_eq_mul_inv, ← inv_div]
  exact pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr h) _


theorem frequency_inverse_poly_coefficient_finite (m : ℕ)
    (hm : Module.finrank ℝ V < m) :
    ENNReal.ofReal ((5:ℝ)^Module.finrank ℝ V) *
      (1-ENNReal.ofReal ((2:ℝ)⁻¹^m)*ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ V))⁻¹ < ⊤ := by
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply lt_top_iff_ne_top.mpr
  apply ENNReal.inv_ne_top.mpr
  apply (tsub_pos_iff_lt.mpr ?_).ne'
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
  rw [inv_pow]
  have hp : (2:ℝ)^Module.finrank ℝ V < 2^m :=
    pow_lt_pow_right₀ (by norm_num) hm
  rw [inv_mul_eq_div]
  exact (div_lt_one (by positivity)).mpr hp

theorem frequency_inverse_poly_uniform_convolution
    (μ : Measure V) [μ.IsAddHaarMeasure] (m : ℕ)
    (hm : Module.finrank ℝ V < m) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (ν : Measure V) (M : ℝ≥0∞)
      (hM : ∀ x : V, ν (closedBall x 1) ≤ M) (u : V),
      ∫⁻ v, ENNReal.ofReal ((1+dist v u)⁻¹^m) ∂ν ≤ C*M := by
  refine ⟨_,frequency_inverse_poly_coefficient_finite m hm,?_⟩
  intro ν M hM u
  exact (frequency_inverse_poly_convolution_le μ ν M hM u m).trans_eq (by ac_rfl)


end
end Falconer
