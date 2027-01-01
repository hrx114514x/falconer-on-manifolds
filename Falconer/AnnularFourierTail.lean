import Falconer.FrequencyBallConvolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Local Fourier energy plus a genuinely integrated inverse-polynomial tail.
No global spatial Fourier-energy assumption is used. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dyadic_norm_tail_cover (R : ℝ) (hR : 0 < R) :
    {x : E | R < ‖x‖} ⊆ ⋃ j : ℕ, {x : E | R*2^j ≤ ‖x‖ ∧ ‖x‖ < R*2^(j+1)} := by
  intro x hx
  change R < ‖x‖ at hx
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show (1:ℝ) ≤ ‖x‖/R by
    exact (le_div_iff₀ hR).2 (by simpa using hx.le)) (by norm_num : (1:ℝ)<2)
  apply mem_iUnion.mpr
  exact ⟨j, by
    constructor
    · rw [mul_comm]; exact (le_div_iff₀ hR).1 hj
    · rw [mul_comm]; exact (div_lt_iff₀ hR).1 hj'⟩

/-- Exact inverse-power tail on the complement of a ball, with explicit
geometric ratio. This does not require an integrable Fourier transform. -/
theorem annular_inverse_power_tail
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (m : ℕ) (hm : Module.finrank ℝ E < m)
    (R A : ℝ) (hR : 0 < R) (hA : 0 ≤ A)
    (f : E → ℝ≥0∞)
    (hf : ∀ x, R < ‖x‖ → f x ≤ ENNReal.ofReal (A/‖x‖^m)) :
    (∫⁻ x in {x : E | R < ‖x‖}, f x ∂μ) ≤
      ENNReal.ofReal (A/R^m * (2*R)^Module.finrank ℝ E) *
      μ (ball 0 1) * (1 - ENNReal.ofReal
      ((2:ℝ)^Module.finrank ℝ E / 2^m))⁻¹ := by
  let d := Module.finrank ℝ E
  let q : ℝ := (2:ℝ)^d / 2^m
  let shell (j : ℕ) := {x : E | R*2^j ≤ ‖x‖ ∧ ‖x‖ < R*2^(j+1)}
  -- Keep the strict outside restriction inside each shell (including j=0).
  let t (j : ℕ) := shell j ∩ {x : E | R < ‖x‖}
  have hc : {x : E | R < ‖x‖} ⊆ ⋃ j, t j := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (dyadic_norm_tail_cover R hR hx)
    exact mem_iUnion.mpr ⟨j,hj,hx⟩
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ (by positivity)).2
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) hm
  let C : ℝ≥0∞ := ENNReal.ofReal (A / R^m * (2*R)^d) * μ (ball 0 1)
  have hterm (j : ℕ) : (∫⁻ x in t j, f x ∂μ) ≤ C * ENNReal.ofReal q ^ j := by
    have hrj : 0 < R*2^j := by positivity
    have hU : t j ⊆ closedBall (0:E) (R*2^(j+1)) := by
      intro x hx
      rw [mem_closedBall,dist_zero_right]
      exact hx.1.2.le
    have htm : MeasurableSet (t j) :=
      (((measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)).inter
        (measurableSet_lt measurable_const continuous_norm.measurable))
    have hbound : ∀ᵐ x ∂μ.restrict (t j), f x ≤ ENNReal.ofReal (A/(R*2^j)^m) := by
      filter_upwards [ae_restrict_mem htm] with x hx
      exact (hf x hx.2).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left hA (pow_pos hrj _)
          (pow_le_pow_left₀ hrj.le hx.1.1 _)))
    calc
      _ ≤ ∫⁻ _x in t j, ENNReal.ofReal (A/(R*2^j)^m) ∂μ := lintegral_mono_ae hbound
      _ = ENNReal.ofReal (A/(R*2^j)^m) * μ (t j) := by simp
      _ ≤ ENNReal.ofReal (A/(R*2^j)^m) * μ (closedBall 0 (R*2^(j+1))) :=
        mul_le_mul_left' (measure_mono hU) _
      _ = C * ENNReal.ofReal q ^ j := by
        rw [Measure.addHaar_closedBall μ (0:E) (by positivity)]
        dsimp only [C,q]
        rw [← ENNReal.ofReal_pow hq]
        have he : A/(R*2^j)^m * (R*2^(j+1))^d =
          (A/R^m * (2*R)^d)*q^j := by
          dsimp [q]
          rw [pow_succ, show R * ((2:ℝ)^j * 2) = (2*R)*2^j by ring]
          rw [mul_pow,mul_pow,mul_pow,div_pow,← pow_mul,← pow_mul,Nat.mul_comm j d,Nat.mul_comm j m]
          field_simp
          simp only [pow_mul]
          ring
        change ENNReal.ofReal (A/(R*2^j)^m) *
          (ENNReal.ofReal ((R*2^(j+1))^d) * μ (ball 0 1)) =
          ENNReal.ofReal (A/R^m * (2*R)^d) * μ (ball 0 1) * ENNReal.ofReal (q^j)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),he,
          ENNReal.ofReal_mul (by positivity)]
        ac_rfl

  calc
    _ ≤ ∫⁻ x in ⋃ j, t j, f x ∂μ := lintegral_mono_set hc
    _ ≤ ∑' j, ∫⁻ x in t j, f x ∂μ := lintegral_iUnion_le t f
    _ ≤ ∑' j, C * ENNReal.ofReal q ^ j := ENNReal.tsum_le_tsum hterm
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Exact local cancellation at the half-dimensional endpoint. -/
theorem annular_half_dimension_cancel {K L B d S : ℝ}
    (hB : 0 < B) (hd : d = 2*S) :
    L*B^(-S)*(K*B^(d-S)) = K*L := by
  rw [hd]
  have h : -S + (2*S-S) = 0 := by ring
  calc
    _ = K*L*(B^(-S)*B^(2*S-S)) := by ring
    _ = K*L := by rw [← Real.rpow_add hB,h,Real.rpow_zero,mul_one]

/-- Compose the local and complementary tail bounds for a nonnegative
energy and convolution weight, with the exact local coefficient. -/
theorem annular_local_tail_join
    (τ : Measure E) (F W : E → ℝ≥0∞) (hF : Measurable F)
    (B : ℝ) (U V T : ℝ≥0∞)
    (hloc : ∀ x : E, ‖x‖ ≤ 4*B → W x ≤ U)
    (henergy : (∫⁻ x in {x : E | ‖x‖ ≤ 4*B}, F x ∂τ) ≤ V)
    (htail : (∫⁻ x in {x : E | 4*B < ‖x‖}, F x * W x ∂τ) ≤ T) :
    (∫⁻ x, F x * W x ∂τ) ≤ U*V+T := by
  let A := {x : E | ‖x‖ ≤ 4*B}
  let D := {x : E | 4*B < ‖x‖}
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hD : MeasurableSet D := measurableSet_lt measurable_const continuous_norm.measurable
  have hdis : Disjoint A D := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact (not_lt_of_ge (show ‖x‖ ≤ 4*B from h1)) (show 4*B < ‖x‖ from h2)
  have hwhole : A ∪ D = univ := by
    ext x; simp [A,D,le_or_gt]
  have hloc' : (∫⁻ x in A, F x * W x ∂τ) ≤ U*V := by
    calc
      _ ≤ ∫⁻ x in A, U * F x ∂τ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with x hx
        rw [mul_comm (F x)]
        exact mul_le_mul_right' (hloc x hx) _
      _ = U * ∫⁻ x in A, F x ∂τ := lintegral_const_mul _ hF
      _ ≤ U*V := mul_le_mul_left' henergy _
  rw [← Measure.restrict_univ (μ := τ), ← hwhole, lintegral_union hD hdis]
  exact add_le_add hloc' htail


/-- An abstract local smoothing and tail estimate: after the true spatial
energy is available locally, mass at large output frequencies is absorbed
by a single finite Haar constant. -/
theorem annular_convolution_budget
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F W : E → ℝ≥0∞) (hF : Measurable F)
    (hunit : ∀ x, F x ≤ 1)
    (B K L S : ℝ) (hB : 1 ≤ B) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hd : (Module.finrank ℝ E : ℝ) ≤ 2*S)
    (D : ℝ≥0∞)
    (hlocalW : ∀ x, ‖x‖ ≤ 4*B → W x ≤
      D * ENNReal.ofReal (L*B^(-S)))
    (hlocalF : (∫⁻ x in {x : E | ‖x‖ ≤ 4*B}, F x ∂μ) ≤
      ENNReal.ofReal (K*B^((Module.finrank ℝ E:ℝ)-S)))
    (htailW : ∀ x, 4*B < ‖x‖ →
      W x ≤ ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E+2)*B / ‖x‖^(Module.finrank ℝ E+2))) :
    (∫⁻ x, F x * W x ∂μ) ≤
      (D + ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E+2)*8^Module.finrank ℝ E) *
        μ (ball 0 1) * (1 - (1/4:ℝ≥0∞))⁻¹) * ENNReal.ofReal (K*L) := by
  let d := Module.finrank ℝ E
  let m := d+2
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hrat : (2:ℝ)^d / 2^m = 1/4 := by
    dsimp [m]
    rw [pow_add]
    field_simp
    <;> ring
  have hrat' : ENNReal.ofReal ((2:ℝ)^d/2^m) = (1/4:ℝ≥0∞) := by
    rw [hrat]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
    norm_num
  have hpower : (L*B^(-S))*(K*B^((d:ℝ)-S)) ≤ K*L := by
    calc
      _ = K*L*(B^(-S)*B^((d:ℝ)-S)) := by ring
      _ = K*L*B^((d:ℝ)-2*S) := by rw [← Real.rpow_add hB0]; congr 2; ring
      _ ≤ K*L*1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hB (sub_nonpos.mpr hd)) (by positivity)
      _ = _ := by ring
  have htail : (∫⁻ x in {x : E | 4*B < ‖x‖}, F x * W x ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^m * 8^d) * μ (ball 0 1) * (1-(1/4:ℝ≥0∞))⁻¹ := by
    have h := annular_inverse_power_tail μ m (by dsimp [m]; omega)
      (4*B) ((2:ℝ)^m*B) (by positivity) (by positivity) (fun x => F x * W x)
      (fun x hx => by simpa using
        (mul_le_mul' (hunit x) (htailW x hx)))
    have hcoef : (2:ℝ)^m*B/(4*B)^m*(2*(4*B))^d ≤ (2:ℝ)^m*8^d := by
      have h1 : (1:ℝ) ≤ B := hB
      have h2 : (1:ℝ) ≤ B * (4:ℝ)^m := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))
      have he : (2:ℝ)^m*B/(4*B)^m*(2*(4*B))^d =
        ((2:ℝ)^m * 8^d)/(B*4^m) := by
        rw [show 2*(4*B) = 8*B by ring, mul_pow, mul_pow]
        have hm' : m = d+2 := rfl
        rw [hm', pow_add]
        field_simp
        <;> ring
      rw [he]
      exact div_le_self (by positivity) h2
    apply h.trans
    change ENNReal.ofReal _ * μ (ball 0 1) * (1-ENNReal.ofReal ((2:ℝ)^d/2^m))⁻¹ ≤ _
    rw [hrat']
    exact mul_le_mul_right' (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hcoef) _) _
  have hjoin := annular_local_tail_join μ F W hF B (D*ENNReal.ofReal (L*B^(-S)))
      (ENNReal.ofReal (K*B^((d:ℝ)-S))) _ hlocalW hlocalF htail
  have hL' : (1:ℝ≥0∞) ≤ ENNReal.ofReal (K*L) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hK hL)
  apply hjoin.trans
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal hpower) _
  · exact le_mul_of_one_le_right' hL'


/-- Complete inverse-polynomial smoothing kernel budget for an actual
finite-dimensional Haar law and a possibly singular frequency measure.
The local Fourier energy is used only inside the four-bandwidth ball. -/
theorem annular_actual_convolution_budget
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (ν : Measure E) (F : E → ℝ≥0∞) (B K L S : ℝ),
        Measurable F → (∀ x, F x ≤ 1) →
        1 ≤ B → 1 ≤ K → 1 ≤ L → (Module.finrank ℝ E : ℝ) ≤ 2*S →
        ν univ ≤ ENNReal.ofReal B →
        (∀ᵐ v ∂ν, ‖v‖ ≤ 2*B) →
        (∀ u : E, ν (closedBall u 1) ≤ ENNReal.ofReal (L*B^(-S))) →
        (∫⁻ x in {x : E | ‖x‖ ≤ 4*B}, F x ∂μ) ≤
          ENNReal.ofReal (K*B^((Module.finrank ℝ E:ℝ)-S)) →
        (∫⁻ u, F u * (∫⁻ v, ENNReal.ofReal ((1+dist v u)⁻¹^(Module.finrank ℝ E+2)) ∂ν) ∂μ) ≤
          C * ENNReal.ofReal (K*L) := by
  let d := Module.finrank ℝ E
  let m := d+2
  let D : ℝ≥0∞ := ENNReal.ofReal ((5:ℝ)^d) * (1 - (1/4:ℝ≥0∞))⁻¹
  let T : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^m*8^d) * μ (ball 0 1) *
      (1-(1/4:ℝ≥0∞))⁻¹
  have hfin : (1-(1/4:ℝ≥0∞))⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (by norm_num)
  refine ⟨D+T, ENNReal.add_lt_top.mpr ⟨?_,?_⟩,?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ball_lt_top (μ := μ))) hfin
  intro ν F B K L S hF hunit hB hK hL hd hν hs hcap henergy
  let W (u:E) := ∫⁻ v, ENNReal.ofReal ((1+dist v u)⁻¹^m) ∂ν
  have hrat : ENNReal.ofReal ((2:ℝ)⁻¹^m) * ENNReal.ofReal ((2:ℝ)^d) =
      (1/4:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have he : (2:ℝ)⁻¹^m * 2^d = 1/4 := by
      dsimp [m]; rw [pow_add,inv_pow]
      field_simp
      <;> ring
    rw [he, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
    norm_num
  refine annular_convolution_budget μ F W hF hunit B K L S hB hK hL hd D ?_ henergy ?_
  · intro x _
    have h := frequency_inverse_poly_convolution_le μ ν _ hcap x m
    change W x ≤ _ at h
    rw [hrat] at h
    rw [show D * ENNReal.ofReal (L*B^(-S)) =
      ENNReal.ofReal ((5:ℝ)^d) * ENNReal.ofReal (L*B^(-S)) * (1-(1/4:ℝ≥0∞))⁻¹ by dsimp [D]; ac_rfl]
    exact h
  · intro x hx
    have hx' : 0 < ‖x‖ := by linarith
    have h := frequency_inverse_poly_tail ν B (by linarith) x hx hs m
    apply h.trans
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)^m*(1+‖x‖)⁻¹^m) * ENNReal.ofReal B :=
        mul_le_mul_left' hν _
      _ = ENNReal.ofReal ((2:ℝ)^m*(1+‖x‖)⁻¹^m*B) := by
        exact (ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^m*(1+‖x‖)⁻¹^m)).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hi : (1+‖x‖)⁻¹ ≤ ‖x‖⁻¹ :=
          (inv_le_inv₀ (by positivity) hx').mpr (by linarith)
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (1+‖x‖)⁻¹) hi m
        rw [div_eq_mul_inv, ← inv_pow]
        calc
          _ ≤ (2:ℝ)^m*‖x‖⁻¹^m*B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by linarith)
          _ = _ := by ring

end Falconer
