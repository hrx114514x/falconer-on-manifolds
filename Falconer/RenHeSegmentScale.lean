import Falconer.RenHeIntervalStitch
import Falconer.RenScalarRefinedInterval

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators Pointwise Topology
open Classical

/-- A single real segment at exponent α with relative precision β.
The input α may vary with the original set. No division of ring
generators is permitted; divisions below are target computations. -/
def renHeSegment (S : Set ℝ) (j : ℕ) (δ α β : ℝ) : Prop :=
  ∀ x:ℝ, |x|≤δ^α →
    ∃ a∈renScalarGenerated S j, |x-a|≤δ^(α+β)

/-- Exact product rescaling of a segment. A generated c approximating
2δ^ℓ raises the segment length exponent to a uniform target mℓ, and
preserves a positive relative precision gap. -/
theorem renHe_segment_rescale (S : Set ℝ) (j n : ℕ)
    {δ α β ℓ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hαℓ : α≤ℓ) (hℓβ : ℓ≤α+β)
    (hfit : 2*δ^ℓ≤δ^α)
    (hseg : renHeSegment S j δ α β) :
    ∀ x:ℝ, |x|≤δ^(((n+1:ℕ):ℝ)*ℓ) →
      ∃ a∈renScalarGenerated S (j+n+1),
      |x-a|≤(3:ℝ)^n*δ^(((n+1:ℕ):ℝ)*ℓ+(α+β-ℓ)) := by
  let t := δ^ℓ
  have ht : 0<t := Real.rpow_pos_of_pos hδ _
  have herr : δ^(α+β)≤t := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hℓβ
  obtain ⟨c,hc,hce⟩ := hseg (2*t) (by rw [abs_of_pos (by positivity)]; exact hfit)
  have hc₁ : t≤c := by linarith [(abs_le.mp hce).1,(abs_le.mp hce).2]
  have hc₂ : c≤3*t := by linarith [(abs_le.mp hce).1,(abs_le.mp hce).2]
  have hcpos : 0<c := ht.trans_le hc₁
  intro x hx
  have hx' : |x|≤t^n*δ^α := by
    apply hx.trans
    have he : δ^(((n+1:ℕ):ℝ)*ℓ)=t^n*t := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.rpow_add hδ,
        mul_comm (n:ℝ) ℓ,Real.rpow_mul_natCast hδ.le]
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hαℓ) (by positivity)
  have hscaled : |x/(c^n)|≤δ^α := by
    rw [abs_div,abs_of_pos (show 0<c^n by positivity),div_le_iff₀ (show 0<c^n by positivity)]
    calc
      _ ≤ t^n*δ^α := hx'
      _ ≤ c^n*δ^α := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hc₁ _) (by positivity)
      _ = _ := by ring
  obtain ⟨a,ha,herr'⟩ := hseg (x/(c^n)) hscaled
  have hprod : c^n*a∈renScalarGenerated S (j+n+1) := by
    cases n with
    | zero =>
      simp only [pow_zero,one_mul,Nat.add_zero]
      exact Or.inl ha
    | succ n =>
      have hpow := renScalarGenerated_power_stage S j n hc
      exact Or.inl (Or.inr ⟨c^(n+1),hpow,a,
        renScalarGenerated_mono_stage S (Nat.le_add_right j n) ha,Or.inr (Or.inr rfl)⟩)
  refine ⟨c^n*a,hprod,?_⟩
  have he : x-c^n*a=c^n*(x/(c^n)-a) := by field_simp <;> ring
  rw [he,abs_mul,abs_of_pos (by positivity)]
  calc
    _ ≤ c^n*δ^(α+β) := mul_le_mul_of_nonneg_left herr' (by positivity)
    _ ≤ (3*t)^n*δ^(α+β) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hcpos.le hc₂ _) (by positivity)
    _ = _ := by
      unfold t
      rw [mul_pow,←Real.rpow_mul_natCast hδ.le, mul_assoc,←Real.rpow_add hδ]
      congr 1
      push_cast
      ring

end
end Falconer
