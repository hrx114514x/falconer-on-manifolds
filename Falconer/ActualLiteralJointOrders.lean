import Falconer.ActualLiteralHighUniformNumeric
import Falconer.ActualLiteralOuterFixedBudgets
namespace Falconer
noncomputable section
/-- The very same fixed A and B orders serve both actual inner
recursion and actual nonunit outer physical shell. All inverse
word, chart and far coefficient constants may be selected afterwards. -/
theorem actualLiteral_joint_orders (n:ℕ) (σ₀ target:ℝ) (hσ₀:0<σ₀) (hT:0≤target) :
    ∃ j J:ℕ,0<J∧∀ σ err:ℝ,σ₀≤σ→σ≤2*σ₀→σ≤1→0≤err→err≤σ→
      (let TA:=target+4*σ₀
       let TB:=target+4*σ₀
       let TlossB:=target+14*σ₀
       ((3*(n+2)+1:ℕ):ℝ)+TlossB≤(26*σ)*(J:ℝ) ∧
       TB+4*err+σ≤TlossB ∧ target+2*σ≤TA ∧ target+2*σ≤TB ∧
       2*(n+3:ℕ)+2+4*err+TA≤32*σ*(j+1:ℕ)) ∧
      (let TA:=target+3
       let TB:=target+7
       let TAp:=target+2
       let TBp:=target+2
       TAp+σ≤TA ∧ TBp+4*err+σ≤TB ∧ target+2*σ≤TAp ∧ target+2*σ≤TBp ∧
       ((3*(n+2)+1:ℕ):ℝ)+TB≤(26*σ)*(J:ℝ) ∧
       2*(n+3:ℕ)+2+4*err+σ+TA≤32*σ*(j+1:ℕ)) := by
  obtain ⟨Ji,ji,hJi,HI⟩:=actualLiteral_high_orders_fixed n σ₀ target hσ₀ hT
  obtain ⟨jo,Jo,HO⟩:=actualLiteral_outer_orders n σ₀ target hσ₀
  let j:=max ji jo
  let J:=max Ji Jo
  refine ⟨j,J,hJi.trans_le (le_max_left _ _),?_⟩
  intro σ err hσ hσ₂ hσ₁ herr herrσ
  have hσp:0≤σ:=hσ₀.le.trans hσ
  have hji:((ji+1:ℕ):ℝ)≤(j+1:ℕ):=by exact_mod_cast Nat.succ_le_succ (le_max_left ji jo)
  have hjo:((jo+1:ℕ):ℝ)≤(j+1:ℕ):=by exact_mod_cast Nat.succ_le_succ (le_max_right ji jo)
  have hJI:(Ji:ℝ)≤J:=by exact_mod_cast le_max_left Ji Jo
  have hJO:(Jo:ℝ)≤J:=by exact_mod_cast le_max_right Ji Jo
  obtain ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩:=HI σ err hσ hσ₂ herr herrσ
  obtain ⟨ho₁,ho₂,ho₃,ho₄,ho₅,ho₆⟩:=HO σ err hσ hσ₁ herr herrσ
  exact ⟨⟨hi₁.trans (mul_le_mul_of_nonneg_left hJI (by positivity)),hi₂,hi₃,hi₄,
      hi₅.trans (mul_le_mul_of_nonneg_left hji (by positivity))⟩,
    ⟨ho₁,ho₂,ho₃,ho₄,ho₅.trans (mul_le_mul_of_nonneg_left hJO (by positivity)),
      ho₆.trans (mul_le_mul_of_nonneg_left hjo (by positivity))⟩⟩
end
end Falconer
