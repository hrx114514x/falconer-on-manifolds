import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The scalar Gauss identity in an open coordinate chart. The metric is an
operator field with respect to one fixed ambient inner product. -/

open scoped InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Only the diagonal Koszul contraction is needed in Gauss and speed. -/
def DiagonalKoszul (G : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] E)
    (Γ : E →L[ℝ] E →L[ℝ] E) : Prop :=
  ∀ T J, 2 * ⟪G (Γ T T), J⟫_ℝ =
    2 * ⟪A T T, J⟫_ℝ - ⟪A J T,T⟫_ℝ

/-- The coordinate metric pairing has a three-term product rule. -/
theorem hasDerivAt_metric_pair {G : E → E →L[ℝ] E}
    {x V W : ℝ → E} {t : ℝ} {u v w : E} {A : E →L[ℝ] E →L[ℝ] E}
    (hG : HasFDerivAt G A (x t)) (hx : HasDerivAt x u t)
    (hV : HasDerivAt V v t) (hW : HasDerivAt W w t) :
    HasDerivAt (fun s ↦ ⟪G (x s) (V s), W s⟫_ℝ)
      (⟪A u (V t), W t⟫_ℝ + ⟪G (x t) v, W t⟫_ℝ + ⟪G (x t) (V t), w⟫_ℝ) t := by
  have h := ((hG.comp_hasDerivAt t hx).clm_apply hV).inner ℝ hW
  simpa only [inner_add_left, add_comm] using h

/-- Direct differential proof that speed squared is constant along the spray. -/
theorem hasDerivAt_metric_speed_zero {G : E → E →L[ℝ] E}
    {x T : ℝ → E} {t : ℝ} {A Γ : E →L[ℝ] E →L[ℝ] E}
    (hG : HasFDerivAt G A (x t)) (hx : HasDerivAt x (T t) t)
    (hT : HasDerivAt T (-Γ (T t) (T t)) t)
    (hsym : ∀ v w, ⟪G (x t) v,w⟫_ℝ = ⟪G (x t) w,v⟫_ℝ)
    (hK : DiagonalKoszul (G (x t)) A Γ) :
    HasDerivAt (fun s ↦ ⟪G (x s) (T s),T s⟫_ℝ) 0 t := by
  convert hasDerivAt_metric_pair hG hx hT hT using 1
  rw [map_neg, inner_neg_left, hsym (T t) (-Γ (T t) (T t)), map_neg, inner_neg_left]
  linarith [hK (T t) (T t)]

/-- Given the equality of the mixed partials, the time derivative of the
metric pairing of velocity and variation is half the variation derivative
of the speed squared. The selected spray sign is acceleration = -Γ(T,T). -/
theorem hasDerivAt_coordinate_gauss {G : E → E →L[ℝ] E}
    {xt xs Tt Ts Jt : ℝ → E} {t s : ℝ} {A Γ : E →L[ℝ] E →L[ℝ] E} {M : E}
    (hx0 : xs s = xt t) (hT0 : Ts s = Tt t)
    (hG : HasFDerivAt G A (xt t))
    (hxt : HasDerivAt xt (Tt t) t) (hxs : HasDerivAt xs (Jt t) s)
    (hTt : HasDerivAt Tt (-Γ (Tt t) (Tt t)) t)
    (hTs : HasDerivAt Ts M s) (hJt : HasDerivAt Jt M t)
    (hsym : ∀ v w, ⟪G (xt t) v,w⟫_ℝ = ⟪G (xt t) w,v⟫_ℝ)
    (hK : DiagonalKoszul (G (xt t)) A Γ) :
    HasDerivAt (fun r ↦ ⟪G (xt r) (Tt r),Jt r⟫_ℝ)
      ((1/2 : ℝ) * deriv (fun r ↦ ⟪G (xs r) (Ts r),Ts r⟫_ℝ) s) t := by
  have hGs : HasFDerivAt G A (xs s) := hx0 ▸ hG
  rw [(hasDerivAt_metric_pair hGs hxs hTs hTs).deriv, hx0, hT0]
  convert hasDerivAt_metric_pair hG hxt hTt hJt using 1
  rw [map_neg, inner_neg_left, hsym M (Tt t)]
  linarith [hK (Tt t) (Jt t)]

end Falconer
