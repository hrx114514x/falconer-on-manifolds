import Falconer.RadialActualOuterChart
import Falconer.RadialActualTrimBudget

/-! One explicit positive slack choice for both actual outer contact
intervals, with dimension, coordinate/cap constants, and number of
annuli absorbed by large R. The preliminary witness loss remains
independent and may be arbitrarily smaller than the contact budget. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem radialFixedConstant_eventual (M : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, M ≤ ((2:ℝ)^N)^a := by
  let B := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hl : 0 < a*Real.log 2 := mul_pos ha (Real.log_pos (by norm_num))
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (Real.log B/(a*Real.log 2))
  refine ⟨N₀,fun N hN => ?_⟩
  have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hm := (div_le_iff₀ hl).mp (hN₀.le.trans hN')
  calc
    M ≤ B := le_max_right _ _
    _ = Real.exp (Real.log B) := (Real.exp_log hB).symm
    _ ≤ Real.exp (Real.log 2*((N:ℝ)*a)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = ((2:ℝ)^N)^a := by rw [← Real.rpow_natCast (2:ℝ) N,
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_def_of_pos (by norm_num)]

theorem radialLinearCost_eventual {a : ℝ} (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N:ℝ)+1 ≤ ((2:ℝ)^N)^a := by
  obtain ⟨N₀,hN₀⟩ := FrostmanCube.radialFixedMesh_polynomial_absorb (lam:=2*a) (by positivity) 0
  refine ⟨N₀,fun N hN => ?_⟩
  let R := (2:ℝ)^N
  have hR0 : 0 < R := by positivity
  have hh := hN₀ N hN
  simp only [Nat.cast_zero,zero_mul,add_zero] at hh
  have he : R^(-(2*a)/2) = R^(-a) := by congr 1; ring
  change ((N:ℝ)+1)^2*R^(-(2*a)) ≤ R^(-(2*a)/2) at hh
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hR0.le (2*a))
  rw [mul_assoc,← Real.rpow_add hR0,neg_add_cancel,Real.rpow_zero,mul_one,
    ← Real.rpow_add hR0,show -a+2*a=a by ring] at hm
  exact (by nlinarith [Nat.cast_nonneg (α:=ℝ) N] : (N:ℝ)+1 ≤ ((N:ℝ)+1)^2).trans hm

/-- Explicit choice e=l=θ/8, fixed factor cost θ/16, and
λ≤θ/400. Both outer contact profiles fit the same available slack. -/
theorem radialActualOuterSlack_choose (d : ℕ) {θ lam err ε q Ccap : ℝ}
    (hθ : 0 < θ) (hlam : 0 < lam) (hlamθ : lam ≤ θ/400)
    (herr : err ≤ θ/32) (hε : 0 ≤ ε) (hεθ : ε ≤ θ/16)
    (hq : 0 ≤ q) (hC : 1 ≤ Ccap) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2*Ccap^q ≤ ((2:ℝ)^N)^(θ/8-ε) ∧
      (7^d:ℕ) ≤ ((2:ℝ)^N)^(θ/16) ∧
      err+lam+9*lam+θ/16 ≤ θ/8 ∧
      q/N+2*lam+9*lam+θ/16 ≤ θ/8 ∧
      (N:ℝ)+1 ≤ ((2:ℝ)^N)^(θ/2-θ/8-θ/8) := by
  obtain ⟨n₁,hn₁⟩ := radialFixedConstant_eventual (2*Ccap^q) (a:=θ/16) (by positivity)
  obtain ⟨n₂,hn₂⟩ := radialFixedConstant_eventual ((7^d:ℕ):ℝ) (a:=θ/16) (by positivity)
  obtain ⟨n₃,hn₃⟩ := radialLinearCost_eventual (a:=θ/4) (by positivity)
  obtain ⟨n₄,hn₄⟩ := exists_nat_gt (max 1 (32*q/θ))
  refine ⟨max (max n₁ n₂) (max n₃ n₄),fun N hN => ?_⟩
  have h₁ := (le_max_left n₁ n₂).trans ((le_max_left _ _).trans hN)
  have h₂ := (le_max_right n₁ n₂).trans ((le_max_left _ _).trans hN)
  have h₃ := (le_max_left n₃ n₄).trans ((le_max_right _ _).trans hN)
  have h₄ := (le_max_right n₃ n₄).trans ((le_max_right _ _).trans hN)
  have hN' : (n₄:ℝ) ≤ N := by exact_mod_cast h₄
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans (hn₄.le.trans hN'))
  have hh := (div_le_iff₀ hθ).mp ((le_max_right _ _).trans (hn₄.le.trans hN'))
  have hqN : q/(N:ℝ) ≤ θ/32 := (div_le_iff₀ hNp).mpr (by nlinarith)
  refine ⟨(hn₁ N h₁).trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)),
    hn₂ N h₂,by linarith,by linarith,?_⟩
  convert hn₃ N h₃ using 2 <;> ring

end
end Falconer
