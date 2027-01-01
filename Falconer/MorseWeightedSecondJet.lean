import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! One-dimensional first nonleading Gaussian jet. Freezing coefficients
before differentiating would discard the curvature of the inverse chart. -/
namespace Falconer

/-- Formula for the first nonleading weighted Gaussian derivative, for a
real symbol in one angle. All hypotheses are on the actual transported
functions, before the coefficient table is frozen. -/
theorem morse_weighted_second_deriv {b Q k : ℝ → ℝ}
    (hb : Differentiable ℝ b) (hQ : Differentiable ℝ Q) (hk : Differentiable ℝ k)
    (hDb : Differentiable ℝ (deriv b)) (hDQ : Differentiable ℝ (deriv Q))
    (hDk : Differentiable ℝ (deriv k)) (t : ℝ) :
    deriv (deriv (fun v => k v * b (Q v))) t =
      deriv (deriv k) t * b (Q t) +
        (2 * deriv k t * deriv Q t + k t * deriv (deriv Q) t) * deriv b (Q t) +
        k t * (deriv Q t)^2 * deriv (deriv b) (Q t) := by
  have hBQ : Differentiable ℝ (b ∘ Q) := hb.comp hQ
  have hDBQ : Differentiable ℝ (deriv b ∘ Q) := hDb.comp hQ
  simp only [Function.comp_def] at hBQ hDBQ
  have h1 : deriv (fun v => k v * b (Q v)) =
      fun v => deriv k v * b (Q v) + k v * (deriv b (Q v) * deriv Q v) := by
    funext v
    rw [deriv_mul (hk v) (hBQ v)]
    rw [show deriv (fun v => b (Q v)) v = _ from deriv_comp v (hb _) (hQ _)]
  rw [h1, deriv_add ((hDk t).mul (hBQ t)) ((hk t).mul ((hDBQ t).mul (hDQ t))),
    deriv_mul (hDk t) (hBQ t), deriv_mul (hk t) ((hDBQ t).mul (hDQ t)),
    deriv_mul (hDBQ t) (hDQ t)]
  rw [show deriv (fun v => b (Q v)) t = _ from deriv_comp t (hb _) (hQ _),
    show deriv (fun v => deriv b (Q v)) t = _ from deriv_comp t (hDb _) (hQ _)]
  ring

/-- A nonlinear local model (Q'(0)=1 but Q''(0)=2) detects dropping the
inverse-chart curvature from the order-two table. -/
theorem morse_weighted_second_deriv_curved_example :
    deriv (deriv (fun v : ℝ => (1 + v) * (v + v^2))) 0 = 4 := by
  have he : (fun v : ℝ => (1 + v) * (v + v^2)) =
      fun v => v + 2 * v^2 + v^3 := by funext v; ring
  rw [he]
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => v + 2 * v^2 + v^3)
      (1 + 2 * (2 * v) + 3 * v^2) v := by
    convert (((hasDerivAt_id v).add (((hasDerivAt_id v).pow 2).const_mul 2)).add
      ((hasDerivAt_id v).pow 3)) using 1; simp
  rw [show deriv (fun v : ℝ => v + 2 * v^2 + v^3) =
      fun v => 1 + 2 * (2 * v) + 3 * v^2 from funext fun v => (hd v).deriv]
  have hd' := (((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul 2).const_add 1).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 3)).deriv
  convert hd' using 1; norm_num

end Falconer
