import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! Local radial geometry, point 2: compare endpoint z' to a point
on the ray from x through z, with the radial parameter of z' unchanged.
Only the geometric endpoint estimate and the quantitative inverse
direction estimate away from the diagonal are hypotheses. -/

namespace Falconer
open Set Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- A comparison point displaced by less than half the chord cannot
coincide with the other endpoint. -/
theorem radial_twoCap_comparison_distance (z z' z'' : E)
    {K h : ℝ} (hfar : 2*K*h < dist z z')
    (hcompare : dist z' z'' ≤ K*h) :
    dist z z'/2 < dist z z'' ∧ z'' ≠ z := by
  have ht := dist_triangle z z'' z'
  rw [dist_comm z'' z'] at ht
  have hd : dist z z'/2 < dist z z'' := by linarith
  refine ⟨hd, ?_⟩
  intro he
  subst z''
  rw [dist_self] at hd
  linarith [dist_nonneg (x := z) (y := z')]

/-- Unit vectors always belong to a radius-two cap; near the diagonal
there is no need for an inverse chart or a noncoincident comparison point. -/
theorem radial_twoCap_near (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {d K h C : ℝ} (hd : 0 < d) (hnear : d ≤ 2*K*h)
    (hC : 4*K ≤ C) (hh : 0 ≤ h) :
    dist u v ≤ C*h/d := by
  have hdist : dist u v ≤ 2 := by rw [dist_eq_norm]; linarith [norm_sub_le u v]
  apply hdist.trans
  apply (le_div_iff₀ hd).2
  have hc := mul_le_mul_of_nonneg_right hC hh
  linarith

/-- Far from the diagonal, reverse directions along the common ray
are exactly one of the two choices. The inverse direction Lipschitz
bound is evaluated only at a comparison point in the half-chord ball. -/
theorem radial_twoCap_far (dir : E → E → E) (x z z' z'' : E)
    {K L h : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hfar : 2*K*h < dist z z')
    (hcompare : dist z' z'' ≤ K*h)
    (hsame : z'' ≠ z → dir z x = dir z z'' ∨ dir z x = -dir z z'')
    (hinv : ∀ y, dist y z' ≤ dist z z'/2 → y ≠ z →
      dist (dir z y) (dir z z') ≤ L * dist y z'/dist z z') :
    dist (dir z x) (dir z z') ≤ (L*K)*h/dist z z' ∨
      dist (dir z x) (-dir z z') ≤ (L*K)*h/dist z z' := by
  have hdist := radial_twoCap_comparison_distance z z' z'' hfar hcompare
  have hd : 0 < dist z z' := lt_of_le_of_lt (by positivity) hfar
  have hb : dist z'' z' ≤ dist z z'/2 := by
    rw [dist_comm z'' z']; linarith
  have hi := hinv z'' hb hdist.2
  have hi' : dist (dir z z'') (dir z z') ≤ (L*K)*h/dist z z' := by
    apply hi.trans
    apply div_le_div_of_nonneg_right _ hd.le
    rw [mul_assoc, dist_comm z'' z']
    exact mul_le_mul_of_nonneg_left hcompare hL
  rcases hsame hdist.2 with h|h
  · exact Or.inl (by rwa [h])
  · exact Or.inr (by rwa [h, dist_neg_neg])

/-- The actual comparison point is constructed from the same radial
parameter and the changed angular parameter, not independently chosen
from a second unrelated ray. -/
theorem radial_twoCap_same_ray (dir : E → E → E)
    (endpoint : E → ℝ → E → E) (x z z' : E) (t' : ℝ)
    {K L h : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hzz : z ≠ z') (hu : ‖dir z x‖ = 1) (hv : ‖dir z z'‖ = 1)
    (hclose : dist (dir x z) (dir x z') ≤ h)
    (hendpoint : endpoint x t' (dir x z') = z')
    (hang : dist (endpoint x t' (dir x z')) (endpoint x t' (dir x z)) ≤
      K * dist (dir x z) (dir x z'))
    (hsame : endpoint x t' (dir x z) ≠ z →
      dir z x = dir z (endpoint x t' (dir x z)) ∨
        dir z x = -dir z (endpoint x t' (dir x z)))
    (hinv : ∀ y, dist y z' ≤ dist z z'/2 → y ≠ z →
      dist (dir z y) (dir z z') ≤ L * dist y z'/dist z z') :
    dist (dir z x) (dir z z') ≤ (4*K+L*K)*h/dist z z' ∨
      dist (dir z x) (-dir z z') ≤ (4*K+L*K)*h/dist z z' := by
  have hd := dist_pos.mpr hzz
  by_cases hnear : dist z z' ≤ 2*K*h
  · exact Or.inl (radial_twoCap_near _ _ hu hv hd hnear (by linarith [mul_nonneg hL hK]) hh)
  · let z'' := endpoint x t' (dir x z)
    have hcomp : dist z' z'' ≤ K*h := by
      rw [← hendpoint]
      exact hang.trans (mul_le_mul_of_nonneg_left hclose hK)
    have hf := radial_twoCap_far dir x z z' z'' hK hL hh (lt_of_not_ge hnear) hcomp hsame hinv
    have hbig : (L*K)*h/dist z z' ≤ (4*K+L*K)*h/dist z z' := by
      apply div_le_div_of_nonneg_right _ hd.le
      apply mul_le_mul_of_nonneg_right _ hh
      linarith
    exact hf.imp (fun h => h.trans hbig) (fun h => h.trans hbig)

/-- Image of all pins satisfying angular closeness is contained in one
fixed pair of antipodal reverse-direction caps. No measurable choice
of the comparison point is needed for this containment. -/
theorem radial_twoCap_pin_images (dir : E → E → E) (P : Set E) (z z' : E)
    {C h : ℝ}
    (hlocal : ∀ x ∈ P, dist (dir x z) (dir x z') ≤ h →
      dist (dir z x) (dir z z') ≤ C*h/dist z z' ∨
      dist (dir z x) (-dir z z') ≤ C*h/dist z z') :
    (dir z) '' {x ∈ P | dist (dir x z) (dir x z') ≤ h} ⊆
      closedBall (dir z z') (C*h/dist z z') ∪
        closedBall (-dir z z') (C*h/dist z z') := by
  rintro _ ⟨x, hx, rfl⟩
  exact hlocal x hx.1 hx.2

end Falconer
