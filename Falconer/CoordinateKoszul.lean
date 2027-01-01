import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

open scoped InnerProductSpace ContDiff
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def coordinateAdjoint : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).toLinearIsometry.toContinuousLinearMap

noncomputable def coordinateKoszulLower
    (D : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  (2 : ℝ)⁻¹ • (D + D.flip - coordinateAdjoint.comp D.flip)

noncomputable def coordinateChristoffel (K : E →L[ℝ] E)
    (D : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E) K).comp (coordinateKoszulLower D)

theorem coordinateChristoffel_pairing (G K : E →L[ℝ] E)
    (D : E →L[ℝ] E →L[ℝ] E) (u v z : E)
    (hGK : ∀ w, G (K w) = w) :
    ⟪G (coordinateChristoffel K D u v), z⟫_ℝ =
      (⟪D u v, z⟫_ℝ + ⟪D v u, z⟫_ℝ - ⟪v, D z u⟫_ℝ) / 2 := by
  change ⟪G (K (coordinateKoszulLower D u v)), z⟫_ℝ = _
  rw [hGK]
  change ⟪(2 : ℝ)⁻¹ • (D u v + D v u - ContinuousLinearMap.adjoint (D.flip u) v), z⟫_ℝ = _
  rw [real_inner_smul_left, inner_sub_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]
  rw [div_eq_mul_inv, mul_comm]
  rfl

set_option maxHeartbeats 1000000 in
theorem contDiffOn_coordinateChristoffel
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {n : WithTop ℕ∞}
    {K : X → E →L[ℝ] E} {D : X → E →L[ℝ] E →L[ℝ] E}
    (hK : ContDiffOn ℝ n K s) (hD : ContDiffOn ℝ n D s) :
    ContDiffOn ℝ n (fun x => coordinateChristoffel (K x) (D x)) s := by
  let L : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).toLinearIsometry.toContinuousLinearMap
  have hLc : ContDiff ℝ n L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E) (F := E →L[ℝ] E →L[ℝ] E) L
  have hF : ContDiffOn ℝ n (fun x => (D x).flip) s :=
    hLc.comp_contDiffOn hD
  have hA : ContDiffOn ℝ n (fun x => coordinateAdjoint.comp ((D x).flip)) s :=
    contDiffOn_const.clm_comp hF
  have hB : ContDiffOn ℝ n (fun x => coordinateKoszulLower (D x)) s :=
    contDiffOn_const.smul ((hD.add hF).sub hA)
  exact (((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hK).clm_comp hB)

theorem contDiffOn_coordinateChristoffel_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {n : WithTop ℕ∞}
    {K : X → E →L[ℝ] E} {D : X → E →L[ℝ] E →L[ℝ] E} {u v : X → E}
    (hK : ContDiffOn ℝ n K s) (hD : ContDiffOn ℝ n D s)
    (hu : ContDiffOn ℝ n u s) (hv : ContDiffOn ℝ n v s) :
    ContDiffOn ℝ n (fun x => coordinateChristoffel (K x) (D x) (u x) (v x)) s := by
  exact ((contDiffOn_coordinateChristoffel hK hD).clm_apply hu).clm_apply hv

end Falconer
