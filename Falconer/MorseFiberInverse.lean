import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Falconer.NormalChartDifferential
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The second change of variables in the local definite Morse construction
is a triangular inverse of a smoothly varying linear map evaluated at the fiber. -/

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology
namespace Falconer

theorem exists_morse_fiber_inverse
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (S : P × A → A →L[ℝ] A) (p : P) (L : A ≃L[ℝ] A)
    (hS : ContDiffAt ℝ ∞ S (p,0)) (hL : S (p,0) = L.toContinuousLinearMap) :
    ∃ e : PartialHomeomorph (P × A) (P × A),
      (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧
      (e : P × A → P × A) = (fun z => (z.1,S z z.2)) ∧
      ContDiffAt ℝ ∞ e.symm (p,0) ∧ ∀ y ∈ e.target, (e.symm y).1 = y.1 := by
  let D := L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P A)
  have hSd := (hS.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun z : P × A => S z z.2) D (p,0) := by
    have hder := hSd.clm_apply (hasFDerivAt_snd (p := (p, (0 : A))))
    have heq : (S (p,0)).comp (ContinuousLinearMap.snd ℝ P A) +
        (fderiv ℝ S (p,0)).flip (p, (0 : A)).2 = D := by
      apply ContinuousLinearMap.ext
      intro z
      simp [D, hL]
    rwa [heq] at hder
  obtain ⟨e, he, ht, hF, hc, hp⟩ :=
    exists_joint_local_inverse_of_fiber_derivative (fun z : P × A => S z z.2)
      (p,0) L (by simp) (hS.clm_apply contDiffAt_snd) hd (fun _ => rfl)
  exact ⟨e, he, by simpa using ht, hF, by simpa using hc, hp⟩

theorem exists_morse_fiber_inverse_of_close
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    (S : P × A → A →L[ℝ] A) (p : P)
    (hS : ContDiffAt ℝ ∞ S (p,0)) (hclose : ‖S (p,0) - ContinuousLinearMap.id ℝ A‖ < 1) :
    ∃ e : PartialHomeomorph (P × A) (P × A),
      (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧
      (e : P × A → P × A) = (fun z => (z.1,S z z.2)) ∧
      ContDiffAt ℝ ∞ e.symm (p,0) ∧ ∀ y ∈ e.target, (e.symm y).1 = y.1 := by
  have hinj : Function.Injective (S (p,0)).toLinearMap := by
    intro v w hv
    have hz : S (p,0) (v - w) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hv
    have hb := (S (p,0) - ContinuousLinearMap.id ℝ A).le_opNorm (v - w)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hz,
      zero_sub, norm_neg] at hb
    by_contra hn
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have hh := mul_lt_mul_of_pos_right hclose hpos
    exact (not_lt_of_ge hb) (by simpa using hh)
  let L := (LinearMap.linearEquivOfInjective (S (p,0)).toLinearMap hinj
    (rfl : Module.finrank ℝ A = Module.finrank ℝ A)).toContinuousLinearEquiv
  exact exists_morse_fiber_inverse S p L hS (by ext; rfl)

/-- For a self-adjoint square root, the averaged Hessian quadratic form becomes
the squared norm in the new fiber coordinate. -/
theorem inner_square_eq_norm_sq
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    {B S : A →L[ℝ] A} (hS : S.adjoint = S) (hB : S * S = B) (u : A) :
    ⟪B u,u⟫ = ‖S u‖ ^ 2 := by
  rw [← hB]
  change ⟪S (S u),u⟫ = _
  calc
    _ = ⟪S.adjoint (S u),u⟫ := by rw [hS]
    _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Pull the exact quadratic equality back through the triangular chart. -/
theorem phase_eq_quadratic_on_morse_target
    {P A : Type*} [TopologicalSpace P]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    (e : PartialHomeomorph (P × A) (P × A))
    (S B : P × A → A →L[ℝ] A) (h : P × A → ℝ) (c : ℝ)
    (he : (e : P × A → P × A) = fun z => (z.1, S z z.2))
    (hphase : ∀ z ∈ e.source, h z = h (z.1,0) + c * ⟪B z z.2,z.2⟫)
    (hsq : ∀ z ∈ e.source, S z * S z = B z)
    (hsa : ∀ z ∈ e.source, (S z).adjoint = S z)
    (y : P × A) (hy : y ∈ e.target) :
    h (e.symm y) = h (y.1,0) + c * ‖y.2‖ ^ 2 := by
  have hz := e.map_target hy
  have hv : ((e.symm y).1, S (e.symm y) (e.symm y).2) = y := by
    have hright := e.right_inv hy
    rw [he] at hright
    exact hright
  have hv₂ : S (e.symm y) (e.symm y).2 = y.2 := congrArg Prod.snd hv
  rw [hphase _ hz, inner_square_eq_norm_sq (hsa _ hz) (hsq _ hz), congrArg Prod.fst hv, hv₂]

/-- Local exact equality needs local Hessian data only, not a global
extension preserving its symmetry or the Taylor identity. -/
theorem exists_local_morse_chart_of_square
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    (S B : P × A → A →L[ℝ] A) (h : P × A → ℝ) (p : P) (c : ℝ)
    (hS : ContDiffAt ℝ ∞ S (p,0))
    (hclose : ‖S (p,0) - ContinuousLinearMap.id ℝ A‖ < 1)
    (hphase : ∀ᶠ z in 𝓝 (p,(0 : A)), h z = h (z.1,0) + c * ⟪B z z.2,z.2⟫)
    (hsq : ∀ᶠ z in 𝓝 (p,(0 : A)), S z * S z = B z)
    (hsa : ∀ᶠ z in 𝓝 (p,(0 : A)), (S z).adjoint = S z) :
    ∃ e : PartialHomeomorph (P × A) (P × A),
      (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧
      (e : P × A → P × A) = (fun z => (z.1,S z z.2)) ∧
      ContDiffAt ℝ ∞ e.symm (p,0) ∧
      (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
      (∀ᶠ y in 𝓝 (p,(0 : A)), h (e.symm y) = h (y.1,0) + c * ‖y.2‖ ^ 2) := by
  obtain ⟨e, he, ht, hf, hc, hp⟩ := exists_morse_fiber_inverse_of_close S p hS hclose
  refine ⟨e, he, ht, hf, hc, hp, ?_⟩
  have hf0 : e (p,0) = (p,0) := by simp [hf]
  have hback := e.left_inv he
  rw [hf0] at hback
  have hcont := hc.continuousAt.tendsto
  rw [hback] at hcont
  filter_upwards [e.open_target.mem_nhds ht, hcont.eventually hphase,
    hcont.eventually hsq, hcont.eventually hsa] with y hy hpy hsy hay
  have hex := e.right_inv hy
  have hy₂ : S (e.symm y) (e.symm y).2 = y.2 := by
    rw [hf] at hex
    exact congrArg Prod.snd hex
  rw [hpy, inner_square_eq_norm_sq hay hsy, hp y hy, hy₂]

end Falconer
