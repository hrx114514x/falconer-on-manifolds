import Falconer.CoordinateMetricInverse
import Falconer.CoordinateKoszul
import Falconer.GaussFamily

/-! Instantiation of the scalar Gauss law with the concrete coordinate
Christoffel coefficient. No manifold connection object is needed. -/
open Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem diagonalKoszul_coordinateChristoffel (G K : E →L[ℝ] E)
    (D : E →L[ℝ] E →L[ℝ] E) (hinv : ∀ w, G (K w) = w) :
    DiagonalKoszul G D (coordinateChristoffel K D) := by
  intro T J
  rw [coordinateChristoffel_pairing G K D T T J hinv, real_inner_comm (D J T) T]
  ring

theorem hasDerivAt_gaussFamily_of_metric
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {s t : ℝ}
    {D : E →L[ℝ] E →L[ℝ] E} (K : E →L[ℝ] E)
    (hq : ContDiffAt ℝ 2 q (s,t)) (hG : HasFDerivAt G D (q (s,t)))
    (hinv : ∀ w, G (q (s,t)) (K w) = w)
    (hode : HasDerivAt (rayVelocity q s)
      (-coordinateChristoffel K D (rayVelocity q s t) (rayVelocity q s t)) t)
    (hsym : ∀ v w, ⟪G (q (s,t)) v,w⟫_ℝ = ⟪G (q (s,t)) w,v⟫_ℝ) :
    HasDerivAt (rayGaussPair G q s)
      ((1/2 : ℝ) * deriv (fun r ↦ raySpeedSq G q r t) s) t :=
  hasDerivAt_gaussFamily hq hG hode hsym
    (diagonalKoszul_coordinateChristoffel (G (q (s,t))) K D hinv)

section Finite
variable [FiniteDimensional ℝ E]

/-- For a (C^2) family solving the actual coordinate spray of a smooth
positive metric, the signed-time Gauss pairing is affine, with its slope
computed solely from the variation of the initial speed squared. -/
theorem metric_gauss_family_from_initial_speed
    {G : E → E →L[ℝ] E} {q : ℝ × ℝ → E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hpos : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {I O : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hO : IsOpen O)
    {s t₀ a : ℝ} (hs : s ∈ O) (ht₀ : t₀ ∈ I)
    (hq : ∀ r ∈ O, ∀ t ∈ I, ContDiffAt ℝ 2 q (r,t) ∧ q (r,t) ∈ U)
    (hode : ∀ r ∈ O, ∀ t ∈ I,
      HasDerivAt (rayVelocity q r)
        (-coordinateChristoffel (G (q (r,t))).inverse (fderiv ℝ G (q (r,t)))
          (rayVelocity q r t) (rayVelocity q r t)) t)
    (hinit : HasDerivAt (fun r ↦ raySpeedSq G q r t₀) (2*a) s) :
    EqOn (rayGaussPair G q s) (fun t ↦ rayGaussPair G q s t₀ + (t-t₀)*a) I := by
  have hG' (r t : ℝ) (hr : r ∈ O) (ht : t ∈ I) :
      HasFDerivAt G (fderiv ℝ G (q (r,t))) (q (r,t)) :=
    (((hG.contDiffAt (hU.mem_nhds (hq r hr t ht).2))).differentiableAt
      (by simp)).hasFDerivAt
  apply gaussFamily_from_initial_speed hI hIc ht₀ _ _ hinit
  · intro t ht
    have hx := (hq s hs t ht).2
    exact hasDerivAt_gaussFamily_of_metric (G (q (s,t))).inverse (hq s hs t ht).1
      (hG' s t hs ht) (metric_inverse_spec _ (hpos _ hx)) (hode s hs t ht) (hsym _ hx)
  · filter_upwards [hO.mem_nhds hs] with r hr
    apply raySpeedSq_eq_initial_of_spray hI hIc ht₀
    intro t ht
    have hx := (hq r hr t ht).2
    refine ⟨fderiv ℝ G (q (r,t)), coordinateChristoffel (G (q (r,t))).inverse
      (fderiv ℝ G (q (r,t))), (hq r hr t ht).1.differentiableAt (by norm_num),
      hG' r t hr ht, hode r hr t ht, hsym _ hx, ?_⟩
    exact diagonalKoszul_coordinateChristoffel (G (q (r,t))) _
      (fderiv ℝ G (q (r,t))) (metric_inverse_spec _ (hpos _ hx))

end Finite

end Falconer
