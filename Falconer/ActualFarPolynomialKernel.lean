import Falconer.ActualFarUnbalancedCoefficient

open Set MeasureTheory
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section

theorem farStationaryTerm_continuousOn (n k : ℕ) (V D sign : ℝ) (c : ℂ)
    (hV : 0<V) (hD : 0<D) :
    ContinuousOn (fun t : ℝ => farStationaryTerm n k V D sign t c) (Icc (1/4:ℝ) 4) := by
  unfold farStationaryTerm
  have hpos (t : ℝ) (ht : t ∈ Icc (1/4:ℝ) 4) : 0<V*t*D :=
    mul_pos (mul_pos hV (by linarith [ht.1])) hD
  exact ((by fun_prop : Continuous (fun t : ℝ => Complex.exp ((((V*sign*D:ℝ):ℂ)*Complex.I)*(t:ℂ)))).continuousOn.mul
    (Complex.continuous_ofReal.continuousOn.comp
      ((by fun_prop : Continuous (fun t : ℝ => V*t*D)).continuousOn.rpow_const
        (fun t ht => Or.inl (hpos t ht).ne')) (fun _ _ => mem_univ _))).mul continuousOn_const

/-- Finite expansion of the actual two angular sums, with frame, sign
and order indexed together. No coefficient-count dependence on the
dyadic depth is introduced: the constant is the sum over the fixed
finite stationary polynomial. -/
theorem far_stationary_polynomial_pair {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (n : ℕ) (k : I₁ → ℕ) (l : I₂ → ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {V P c D₁ D₂ S B₁ B₂ : ℝ}
      (sign₁ : I₁ → ℝ) (sign₂ : I₂ → ℝ) (a₁ : I₁ → ℂ) (a₂ : I₂ → ℂ),
      0 < V → 0 < P → 0 < c → c/P ≤ D₁ → c/P ≤ D₂ →
      1 ≤ S → S^2 ≤ V*D₁ → S^2 ≤ V*D₂ → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ i, ‖a₁ i‖ ≤ B₁*S^(k i+k i)) → (∀ i, ‖a₂ i‖ ≤ B₂*S^(l i+l i)) →
      (∀ i, sign₁ i = 1 ∨ sign₁ i = -1) → (∀ i, sign₂ i = 1 ∨ sign₂ i = -1) →
      ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
        (∑ i, farStationaryTerm n (k i) V D₁ (sign₁ i) t (a₁ i)) *
        (∑ i, farStationaryTerm n (l i) V D₂ (sign₂ i) t (a₂ i))‖ ≤
        C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ))) *
          TranslatedBinCollision.collisionKernel V⁻¹ (D₁,D₂) := by
  classical
  choose C hC HC using fun (ij : I₁ × I₂) => far_stationary_coefficient_pair n (k ij.1) (l ij.2)
  refine ⟨∑ ij : I₁ × I₂, C ij, Finset.sum_nonneg (fun _ _ => hC _), ?_⟩
  intro V P c D₁ D₂ S B₁ B₂ s₁ s₂ a₁ a₂ hV hP hc hd₁ hd₂ hS hf₁ hf₂ hB₁ hB₂ ha₁ ha₂ hs₁ hs₂
  let F := fun (ij : I₁ × I₂) t => (graphShellBump t:ℂ) *
    farStationaryTerm n (k ij.1) V D₁ (s₁ ij.1) t (a₁ ij.1) *
    farStationaryTerm n (l ij.2) V D₂ (s₂ ij.2) t (a₂ ij.2)
  have he (t : ℝ) : (graphShellBump t:ℂ) *
        (∑ i, farStationaryTerm n (k i) V D₁ (s₁ i) t (a₁ i)) *
        (∑ i, farStationaryTerm n (l i) V D₂ (s₂ i) t (a₂ i)) =
        ∑ ij : I₁ × I₂, F ij t := by
    simp only [F,Finset.mul_sum,Finset.sum_mul,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  simp_rw [he]
  have hI (ij : I₁ × I₂) (_ : ij ∈ Finset.univ) : IntervalIntegrable (F ij) volume (1/4) 4 := by
    have hh : ContinuousOn (F ij) (Icc (1/4:ℝ) 4) := by
      dsimp [F]
      exact ((Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul
        (farStationaryTerm_continuousOn n (k ij.1) V D₁ (s₁ ij.1) (a₁ ij.1) hV ((div_pos hc hP).trans_le hd₁))).mul
        (farStationaryTerm_continuousOn n (l ij.2) V D₂ (s₂ ij.2) (a₂ ij.2) hV ((div_pos hc hP).trans_le hd₂))
    rw [← uIcc_of_le (by norm_num : (1/4:ℝ)≤4)] at hh
    exact hh.intervalIntegrable
  rw [intervalIntegral.integral_finset_sum hI]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ ij : I₁ × I₂, C ij*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ))) *
          TranslatedBinCollision.collisionKernel V⁻¹ (D₁,D₂) :=
      Finset.sum_le_sum fun ij _ => HC ij hV hP hc hd₁ hd₂ hS hf₁ hf₂ hB₁ hB₂
          (ha₁ ij.1) (ha₂ ij.2) (hs₁ ij.1) (hs₂ ij.2)
    _ = _ := by simp only [Finset.sum_mul]
end
end Falconer
