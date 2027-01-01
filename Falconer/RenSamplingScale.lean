import Falconer.RenFixedScale
import Falconer.RenSamplingMoment

/-! Actual simultaneously good finite samples with a fixed moment.
All test-law bounds may vary with radius, but not the integer moment.
The finite geometric test net is supplied explicitly. -/
namespace Falconer
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators

/-- Exact finite net sampling theorem, in inverse-scale variables. -/
theorem ren_sampling_scale {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {R a u C Cnet D : ℝ} {J : ℕ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hJ : (2:ℝ)*J ≤ R^(4*u))
    (S : I → Set X) (r b : I → ℝ)
    (hS : ∀ i, MeasurableSet (S i))
    (hr : ∀ i, R⁻¹ ≤ r i)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ a)
    (hμ : ∀ i, μ (S i) ≤ ENNReal.ofReal (C*R^(2*u)*(r i)^b i))
    (hnet : (Fintype.card I : ℝ) ≤ Cnet*R^D) :
    let n := ⌈R^a⌉₊
    let T := fun i => ⌈R^(4*u)*(n:ℝ)*(r i)^b i⌉₊
    Measure.pi (fun _ : Fin n => μ)
      {x | ∃ i, T i ≤ renSampleOccupancy (S i) x} ≤
        ENNReal.ofReal ((Cnet*R^D)*(2*C*R^(-2*u))^J) := by
  classical
  dsimp
  let n := ⌈R^a⌉₊
  let T := fun i => ⌈R^(4*u)*(n:ℝ)*(r i)^b i⌉₊
  let B := 2*C*R^(-2*u)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR0 : 0 < R := by linarith
  have hnr (i : I) : 1 ≤ (n:ℝ)*(r i)^b i :=
    ren_sample_radius hR (hb i).1 (hb i).2 (hr i)
  have ht (i : I) := ren_sampling_threshold (n:=(n:ℝ)) (r:=r i) (b:=b i) hR hu (hnr i) hJ
  have hTl (i : I) : R^(4*u)*(n:ℝ)*(r i)^b i ≤ (T i:ℝ) := (ht i).2.1
  have hTp (i : I) : 0 < T i := by
    have hp := (Real.one_le_rpow hR (show 0 ≤ 4*u by positivity))
    have hq : R^(4*u) ≤ R^(4*u)*(n:ℝ)*(r i)^b i := by rw [mul_assoc]; nlinarith [hnr i]
    exact_mod_cast (show (0:ℝ) < T i from (lt_of_lt_of_le zero_lt_one (hp.trans (hq.trans (hTl i)))))
  have hbudget (i : I) :
      ((n : ℝ≥0∞)*μ (S i))^J ≤
      ((((T i+1)/2 : ℕ):ℝ≥0∞)^J)*ENNReal.ofReal (B^J) := by
    have hhalf : (T i:ℝ)/2 ≤ (((T i+1)/2 : ℕ):ℝ) := by
      have hnat : T i ≤ 2*((T i+1)/2) := by omega
      have hreal : (T i:ℝ) ≤ 2*(((T i+1)/2 : ℕ):ℝ) := by exact_mod_cast hnat
      linarith
    have hpower : R^(-2*u)*R^(4*u) = R^(2*u) := by
      rw [← Real.rpow_add hR0]; congr 1 <;> ring
    have hreal : (n:ℝ)*(C*R^(2*u)*(r i)^b i) ≤
        (((T i+1)/2 : ℕ):ℝ)*B := by
      calc
        _ = (R^(4*u)*(n:ℝ)*(r i)^b i/2)*B := by
          dsimp [B]
          calc
            _ = C*(R^(-2*u)*R^(4*u))*(n:ℝ)*(r i)^b i := by rw [hpower]; ring
            _ = _ := by ring
        _ ≤ ((T i:ℝ)/2)*B :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hTl i) (by norm_num)) hB
        _ ≤ _ := mul_le_mul_of_nonneg_right hhalf hB
    have hr0 : 0 ≤ r i := (inv_nonneg.mpr hR0.le).trans (hr i)
    have hcp : 0 ≤ C*R^(2*u)*(r i)^b i := by positivity
    have hcast := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcast
    simp only [ENNReal.ofReal_natCast] at hcast
    calc
      _ ≤ ((n : ℝ≥0∞)*ENNReal.ofReal (C*R^(2*u)*(r i)^b i))^J :=
        pow_le_pow_left' (mul_le_mul_left' (hμ i) _) _
      _ ≤ ((((T i+1)/2 : ℕ):ℝ≥0∞)*ENNReal.ofReal B)^J :=
        pow_le_pow_left' hcast _
      _ = _ := by rw [mul_pow, ENNReal.ofReal_pow hB]
  change Measure.pi (fun _ : Fin n => μ) {x | ∃ i, T i ≤ renSampleOccupancy (S i) x} ≤ _
  calc
    _ ≤ ∑ _i : I, ENNReal.ofReal (B^J) :=
      renSampleOccupancy_union μ S T (fun _ => ENNReal.ofReal (B^J)) hS
        (fun i => (ht i).1) hbudget hTp
    _ = (Fintype.card I : ℝ≥0∞)*ENNReal.ofReal (B^J) := by simp
    _ ≤ ENNReal.ofReal ((Cnet*R^D)*(2*C*R^(-2*u))^J) := by
      have hnet0 : 0 ≤ Cnet*R^D := (Nat.cast_nonneg _).trans hnet
      rw [ENNReal.ofReal_mul hnet0]
      exact mul_le_mul_right' (by simpa using ENNReal.ofReal_le_ofReal hnet) _

end
end Falconer
