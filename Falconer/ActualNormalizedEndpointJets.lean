import Falconer.ActualInverseWordExtension
import Falconer.ActualWordProductBudget
import Falconer.ActualShellGlobalChartJets
open Set
open scoped ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Dividing a differentiated endpoint symbol by exactly its word
scale preserves the original derivative scale for every additional
derivative. -/
theorem normalizedEndpointWord_jet_le (axis : I→V) (haxis : ∀ i, ‖axis i‖=1)
    (word : List I) (a : V→ℂ) (ha : ContDiff ℝ ∞ a)
    {W B : ℝ} (hW : 1≤W) (hB : 0≤B) (n : ℕ)
    (hj : ∀ x, ∀ k≤n+word.length, ‖iteratedFDeriv ℝ k a x‖≤B*W^k)
    (x : V) (k : ℕ) (hk : k≤n) :
    ‖iteratedFDeriv ℝ k (normalizedEndpointWord axis word a W) x‖≤B*W^k := by
  let g := directionalWord (fun i _ => axis i) word a
  have hg : ContDiff ℝ ∞ g := contDiff_directionalWord _ (fun _ => contDiff_const) word a ha
  have hEq : normalizedEndpointWord axis word a W = fun y => (W^word.length)⁻¹ • g y := by
    funext y
    simp [normalizedEndpointWord,g,div_eq_mul_inv,Complex.real_smul,mul_comm]
  rw [hEq,iteratedFDeriv_const_smul_apply' (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine (norm_smul_le ((W^word.length)⁻¹:ℝ) (iteratedFDeriv ℝ k g x)).trans ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(W^word.length)⁻¹)]
  have H := directionalWord_const_jet_le axis ha word k x
  have hp : (word.map (fun i => ‖axis i‖)).prod=1 := by
    induction word with
    | nil => rfl
    | cons i w ih => simp [haxis,ih]
  rw [hp,one_mul] at H
  have hJ := (H.trans (hj x _ (by omega)))
  change (W^word.length)⁻¹ * ‖iteratedFDeriv ℝ k g x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp [show W≠0 by linarith]
  ring
end
end Falconer
