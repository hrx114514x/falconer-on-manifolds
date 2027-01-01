import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace Falconer
set_option linter.unusedSectionVars false

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]

private def sqDerivative (a : A) : A →L[ℝ] A :=
  a • ContinuousLinearMap.id ℝ A + (ContinuousLinearMap.id ℝ A).smulRight a

private theorem sqDerivative_apply (a x : A) : sqDerivative a x = a * x + x * a := by
  rfl

private theorem hasFDerivAt_square (a : A) :
    HasFDerivAt (fun x : A => x * x) (sqDerivative a) a :=
  (hasFDerivAt_id a).mul' (hasFDerivAt_id a)

private theorem sqDerivative_injective {a : A} (ha : ‖a - 1‖ < 1) :
    Function.Injective (sqDerivative a) := by
  intro x y h
  have hz : sqDerivative a (x-y) = 0 := by rw [map_sub, h, sub_self]
  suffices hzero : x-y = 0 from sub_eq_zero.mp hzero
  by_contra hh
  let z := x-y
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hh
  rw [sqDerivative_apply] at hz
  change a*z + z*a = 0 at hz
  have he : (a-1)*z + z*(a-1) = -(z+z) := by
    calc
      _ = a*z + z*a - (z+z) := by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
      _ = _ := by rw [hz, zero_sub]
  have hb := (norm_add_le ((a-1)*z) (z*(a-1))).trans
    (add_le_add (norm_mul_le (a-1) z) (norm_mul_le z (a-1)))
  rw [he, norm_neg, ← two_smul ℝ z, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
  nlinarith

private noncomputable def sqDerivativeEquiv (a : A) (ha : ‖a-1‖ < 1) : A ≃L[ℝ] A :=
  (LinearMap.linearEquivOfInjective (sqDerivative a).toLinearMap
      (sqDerivative_injective ha) (rfl : Module.finrank ℝ A = Module.finrank ℝ A)
    ).toContinuousLinearEquiv

/-- Squaring admits a local smooth inverse around the identity, with
image contained in the original injectivity domain. -/
theorem exists_local_square_homeomorph :
    ∃ e : PartialHomeomorph A A, ⇑e = (fun x => x*x) ∧ (1 : A) ∈ e.source ∧
      (1 : A) ∈ e.target ∧ e.symm 1 = 1 ∧
      ∀ B ∈ e.target, ‖e.symm B - 1‖ < 1 → ContDiffAt ℝ ∞ e.symm B := by
  let E := sqDerivativeEquiv (1 : A) (by simp)
  have hf : ContDiff ℝ ∞ (fun x : A => x*x) := contDiff_id.mul contDiff_id
  have hD : HasFDerivAt (fun x : A => x*x) (E : A →L[ℝ] A) 1 := hasFDerivAt_square 1
  let e := hf.contDiffAt.toPartialHomeomorph _ hD (by simp)
  have he : (e : A → A) = (fun x => x*x) := rfl
  have hs : (1 : A) ∈ e.source := hf.contDiffAt.mem_toPartialHomeomorph_source hD (by simp)
  have hx : e (1 : A) = 1 := by simp [he]
  have ht : (1 : A) ∈ e.target := hx ▸ e.map_source hs
  refine ⟨e, he, hs, ht, ?_, ?_⟩
  · exact congrArg e.symm hx.symm |>.trans (e.left_inv hs)
  · intro B hB hclose
    let L := sqDerivativeEquiv (e.symm B) hclose
    apply e.contDiffAt_symm (f₀' := L) hB
    · rw [he]
      exact hasFDerivAt_square _
    · rw [he]
      exact hf.contDiffAt

/-- The local square root of a self-adjoint endomorphism is self-adjoint.
Both the root and its adjoint lie in the same uniqueness domain. -/
theorem exists_local_selfAdjoint_squareRoot
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] :
    ∃ U : Set (V →L[ℝ] V), IsOpen U ∧ 1 ∈ U ∧
      ∃ S : (V →L[ℝ] V) → (V →L[ℝ] V),
        ContDiffOn ℝ ∞ S U ∧ S 1 = 1 ∧
        ∀ B ∈ U, S B * S B = B ∧ (adjoint B = B → adjoint (S B) = S B) ∧ ‖S B - 1‖ < 1 := by
  let E := V →L[ℝ] V
  obtain ⟨e,he,hs,ht,hbase,hreg⟩ := exists_local_square_homeomorph (A := E)
  have hadj1 : adjoint (1 : E) = 1 := adjoint_id
  have hadj : Continuous (fun x : E => adjoint x) := adjoint.continuous
  let T : Set E := {x | ‖x - 1‖ < 1} ∩ (fun x : E => adjoint x) ⁻¹' e.source
  have hT : IsOpen T := (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    (e.open_source.preimage hadj)
  let U := e.target ∩ e.symm ⁻¹' T
  have hU : IsOpen U := by
    rw [show U = e.symm.source ∩ e.symm ⁻¹' T from rfl]
    exact e.symm.isOpen_inter_preimage hT
  have hu : (1 : E) ∈ U := ⟨ht, by simp [T, hbase, hadj1, hs]⟩
  refine ⟨U,hU,hu,e.symm,?_,hbase,?_⟩
  · intro B hB
    exact (hreg B hB.1 hB.2.1).contDiffWithinAt
  · intro B hB
    have hh := e.right_inv hB.1
    have hsq : e.symm B * e.symm B = B := by
      rwa [he] at hh
    refine ⟨hsq, fun hb => e.injOn hB.2.2 (e.map_target hB.1) ?_, hB.2.1⟩
    have hh' := congrArg (fun x : E => adjoint x) hsq
    change adjoint (e.symm B ∘L e.symm B) = adjoint B at hh'
    rw [adjoint_comp, hb] at hh'
    rw [he]
    exact hh'.trans hsq.symm

theorem inner_squareRoot_eq_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    {S B : V →L[ℝ] V} (hs : adjoint S = S) (hB : S*S = B) (u : V) :
    @inner ℝ V _ (B u) u = ‖S u‖ ^ 2 := by
  rw [apply_norm_sq_eq_inner_adjoint_left, hs]
  rw [← hB]
  rfl

end Falconer
