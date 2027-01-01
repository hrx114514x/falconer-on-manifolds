import Falconer.ActualWholeSphereSplit
import Falconer.ActualNearAmbientJets
import Falconer.UniformMorseAngularSplit

/-! A common stationary remainder for the actual finite weighted
near and remote cap decomposition. The Gaussian prefactor is included,
so this is the absolute (not normalized) remainder. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators Nat
namespace Falconer
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem morseFourierConstant_nonneg {K : Set V} {k : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ morseFourierConstant V K k B := by
  unfold morseFourierConstant
  dsimp only
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _))

/-- Rewrite the exact per-cap Gaussian error in the same power scale as
the manuscript's stationary remainder. -/
theorem actualNear_error_frequency_power (K : Set V) (j : ℕ) {B W freq : ℝ}
    (hB : 0 ≤ B) (hW : 1 ≤ W) (hf : 0 < freq) :
    let n := Module.finrank ℝ V
    let C := (2*Real.pi)^((n:ℝ)/2) * ((2*Real.pi^2)^(j+1)/(j ! : ℝ)) *
      morseFourierConstant V K (2*(j+1)) B
    (Real.pi / |freq/2|) ^ ((n:ℝ) / 2) *
      ((Real.pi^2 / |freq/2|) ^ (j+1) / (j ! : ℝ)) *
        (morseFourierConstant V K (2*(j+1)) B * W^(2*(j+1)+(n+1))) ≤
      C * (freq ^ (-((n:ℝ)/2) - (j+1:ℕ)) * W^(2*(j+1)+n+3)) := by
  dsimp only
  let n := Module.finrank ℝ V
  have he₁ : Real.pi / |freq/2| = (2*Real.pi)/freq := by
    rw [abs_of_pos (half_pos hf)]
    ring
  have he₂ : Real.pi^2 / |freq/2| = (2*Real.pi^2)/freq := by
    rw [abs_of_pos (half_pos hf)]
    ring
  have heq : (Real.pi / |freq/2|) ^ ((n:ℝ)/2) *
      ((Real.pi^2 / |freq/2|) ^ (j+1) / (j ! : ℝ)) *
        (morseFourierConstant V K (2*(j+1)) B * W^(2*(j+1)+(n+1))) =
      ((2*Real.pi)^((n:ℝ)/2) * ((2*Real.pi^2)^(j+1)/(j ! : ℝ)) *
        morseFourierConstant V K (2*(j+1)) B) *
      (freq ^ (-((n:ℝ)/2) - (j+1:ℕ)) * W^(2*(j+1)+(n+1))) := by
    rw [he₁,he₂,Real.div_rpow (by positivity) hf.le,div_pow,div_eq_mul_inv,
      ← Real.rpow_neg hf.le,← Real.rpow_natCast freq (j+1)]
    rw [show -((n:ℝ)/2) - (j+1:ℕ) = -((n:ℝ)/2) + -((j+1:ℕ):ℝ) by push_cast <;> ring,
      Real.rpow_add hf]
    simp only [Real.rpow_neg hf.le]
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW (by omega)) (Real.rpow_nonneg hf.le _)
  · exact mul_nonneg (by positivity) (morseFourierConstant_nonneg hB)

/-- The finite sum of approximate positive/negative integrals and the
actual remote remainder preserves the same absolute power budget. -/
theorem finite_near_remote_error {ι : Type*} (s : Finset ι) (I : ℂ)
    (P Q U V : ι → ℂ) (R : ℝ) (C : ι → ℝ) (ε : ℝ)
    (hR : ‖I - ∑ i ∈ s, (P i + Q i)‖ ≤ R * ε)
    (hp : ∀ i ∈ s, ‖P i - U i‖ ≤ C i * ε)
    (hq : ∀ i ∈ s, ‖Q i - V i‖ ≤ C i * ε) :
    ‖I - ∑ i ∈ s, (U i + V i)‖ ≤ (R+2*∑ i ∈ s, C i)*ε := by
  have he : I - ∑ i ∈ s, (U i + V i) =
      (I - ∑ i ∈ s, (P i + Q i)) +
        ∑ i ∈ s, ((P i-U i)+(Q i-V i)) := by
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    _ ≤ ‖I - ∑ i ∈ s, (P i + Q i)‖ + ∑ i ∈ s, ‖(P i-U i)+(Q i-V i)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ ≤ R*ε + ∑ i ∈ s, (C i*ε+C i*ε) := by
      exact add_le_add hR (Finset.sum_le_sum (fun i hi => (norm_add_le _ _).trans (add_le_add (hp i hi) (hq i hi))))
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.sum_mul]; ring

end
end Falconer
