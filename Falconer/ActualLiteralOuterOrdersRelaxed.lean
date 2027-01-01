import Falconer.ActualLiteralJointOrders
namespace Falconer
noncomputable section
/-- The common order choice also gives the outer inequalities for every
effective slack between sigma-zero and one, not just the rounded interval.
The high-frequency bounds are affine in slack and error. -/
theorem actualLiteral_outer_orders_relaxed (n j J:ℕ) (σ₀ target:ℝ)
    (hσ₀:0<σ₀) (hσ₁:σ₀≤1)
    (H :
       (target+2)+σ₀≤target+3 ∧ (target+2)+4*σ₀+σ₀≤target+7 ∧
       target+2*σ₀≤target+2 ∧ target+2*σ₀≤target+2 ∧
       ((3*(n+2)+1:ℕ):ℝ)+(target+7)≤(26*σ₀)*(J:ℝ) ∧
       2*(n+3:ℕ)+2+4*σ₀+σ₀+(target+3)≤32*σ₀*(j+1:ℕ)) :
    ∀ σ err:ℝ,σ₀≤σ→σ≤1→0≤err→err≤σ→
       (target+2)+σ≤target+3 ∧ (target+2)+4*err+σ≤target+7 ∧
       target+2*σ≤target+2 ∧ target+2*σ≤target+2 ∧
       ((3*(n+2)+1:ℕ):ℝ)+(target+7)≤(26*σ)*(J:ℝ) ∧
       2*(n+3:ℕ)+2+4*err+σ+(target+3)≤32*σ*(j+1:ℕ) := by
  intro σ err hσ hσ1 herr herrσ
  obtain ⟨_,_,_,_,hB,hA⟩ := H
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · exact hB.trans (by gcongr)
  · have hJ : 0≤32*((j+1:ℕ):ℝ)-5 := by
      have : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast (show 1≤j+1 by omega)
      linarith
    have hMono := mul_le_mul_of_nonneg_right hσ hJ
    nlinarith only [hA,hMono,herrσ]
end
end Falconer
