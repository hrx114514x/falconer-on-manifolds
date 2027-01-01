import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Signed normal time
The endpoint orthogonality and speed identities identify the differential of
the inverse chart's time component. Constructing orthogonal geodesic normals
is separate from this linear and differential argument. -/

open scoped InnerProductSpace

namespace Falconer

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Endpoint orthogonality and unit normal speed determine the time covector,
even when the transported foot directions are not orthonormal. -/
theorem inner_normalChartDifferential_eq_snd
    (L : (H × ℝ) →L[ℝ] V) (v : V)
    (hfoot : ∀ h, ⟪v, L (h, 0)⟫_ℝ = 0)
    (htime : ⟪v, L (0, 1)⟫_ℝ = 1) (u : H × ℝ) :
    ⟪v, L u⟫_ℝ = u.2 := by
  rcases u with ⟨h, t⟩
  have hd : (h, t) = (h, 0) + t • (0, 1) := by
    ext <;> simp
  calc
    ⟪v, L (h, t)⟫_ℝ = ⟪v, L ((h, 0) + t • (0, 1))⟫_ℝ :=
      congrArg (fun u => ⟪v, L u⟫_ℝ) hd
    _ = t := by
      rw [map_add, map_smul, inner_add_right, real_inner_smul_right, hfoot, htime]
      simp

/-- For an inverse normal chart with the specified derivative, the signed-time
differential is the metric covector of the final normal velocity. -/
theorem signedTime_hasFDerivAt_covector
    (L : (H × ℝ) ≃L[ℝ] V) (v : V) {G : V → H × ℝ} {x : V}
    (hG : HasFDerivAt G (L.symm : V →L[ℝ] H × ℝ) x)
    (hfoot : ∀ h, ⟪v, L (h, 0)⟫_ℝ = 0)
    (htime : ⟪v, L (0, 1)⟫_ℝ = 1) :
    ∃ dφ : V →L[ℝ] ℝ, HasFDerivAt (fun y => (G y).2) dφ x ∧
      ∀ w, dφ w = ⟪v, w⟫_ℝ := by
  refine ⟨(ContinuousLinearMap.snd ℝ H ℝ).comp (L.symm : V →L[ℝ] H × ℝ),
    hG.snd, fun w => ?_⟩
  change (L.symm w).2 = ⟪v, w⟫_ℝ
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
    (inner_normalChartDifferential_eq_snd (L : (H × ℝ) →L[ℝ] V) v hfoot htime (L.symm w)).symm

/-- If the final normal velocity has unit length, evaluating the time
differential on it gives unit calibration. -/
theorem signedTime_unit_calibration_of_covector {v : V} {dφ : V →L[ℝ] ℝ}
    (hφ : ∀ w, dφ w = ⟪v, w⟫_ℝ) (hv : ‖v‖ = 1) :
    dφ v = 1 := by
  rw [hφ, real_inner_self_eq_norm_sq, hv]
  simp


/-- From a differentiable normal chart with invertible derivative, its inverse
time function has derivative equal to the velocity covector and has unit
operator norm. Orthogonality must be furnished by the geometry. -/
theorem signedTime_local_eikonal [CompleteSpace H]
    {F : H × ℝ → V} {x : H × ℝ}
    (L : (H × ℝ) ≃L[ℝ] V) (v : V) (hF : HasStrictFDerivAt F
      (L : (H × ℝ) →L[ℝ] V) x)
    (hfoot : ∀ h, ⟪v, L (h, 0)⟫_ℝ = 0)
    (htime : ⟪v, L (0, 1)⟫_ℝ = 1) (hv : ‖v‖ = 1) :
    HasFDerivAt (fun y => (hF.localInverse F L x y).2) (innerSL ℝ v) (F x) ∧
      ‖innerSL ℝ v‖ = 1 := by
  obtain ⟨dφ, hdφ, heq⟩ := signedTime_hasFDerivAt_covector L v
    hF.to_localInverse.hasFDerivAt hfoot htime
  have he : dφ = innerSL ℝ v := by
    ext w
    exact heq w
  exact ⟨he ▸ hdφ, (innerSL_apply_norm ℝ v).trans hv⟩

/-- A joint local inverse preserves the parameter on its open target, rather
than supplying unrelated inverses separately at each parameter. -/
theorem exists_joint_local_inverse_preserving_parameter
    {P A B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : P × A → P × B) (p : P × A) (L : (P × A) ≃L[ℝ] (P × B))
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hF : ContDiffAt ℝ n F p) (hL : HasFDerivAt F (L : (P × A) →L[ℝ] P × B) p)
    (hparam : ∀ z, (F z).1 = z.1) :
    ∃ e : PartialHomeomorph (P × A) (P × B),
      p ∈ e.source ∧ F p ∈ e.target ∧ (e : P × A → P × B) = F ∧
      ContDiffAt ℝ n e.symm (F p) ∧ ∀ y ∈ e.target, (e.symm y).1 = y.1 := by
  let e := hF.toPartialHomeomorph F hL hn
  refine ⟨e, hF.mem_toPartialHomeomorph_source hL hn,
    hF.image_mem_toPartialHomeomorph_target hL hn, rfl, hF.to_localInverse hL hn, ?_⟩
  intro y hy
  calc
    (e.symm y).1 = (F (e.symm y)).1 := (hparam _).symm
    _ = y.1 := congrArg Prod.fst (e.right_inv hy)

/-- In a family of maps, invertibility is needed only in the fiber.
The derivative of the augmented map is lower triangular, with identity
on the parameter block. -/
theorem exists_joint_local_inverse_of_fiber_derivative
    {P A B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : P × A → B) (p : P × A) (L : A ≃L[ℝ] B)
    {D : (P × A) →L[ℝ] B} {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ n f p) (hD : HasFDerivAt f D p)
    (hL : ∀ u : A, D (0, u) = L u) :
    ∃ e : PartialHomeomorph (P × A) (P × B),
      p ∈ e.source ∧ (p.1, f p) ∈ e.target ∧
      (e : P × A → P × B) = (fun z => (z.1, f z)) ∧
      ContDiffAt ℝ n e.symm (p.1, f p) ∧ ∀ y ∈ e.target, (e.symm y).1 = y.1 := by
  let K := D.comp (ContinuousLinearMap.inl ℝ P A)
  let T := (ContinuousLinearEquiv.refl ℝ P).skewProd L K
  have hT : (T : (P × A) →L[ℝ] P × B) =
      (ContinuousLinearMap.fst ℝ P A).prod D := by
    apply ContinuousLinearMap.ext
    intro z
    change T z = (z.1, D z)
    rw [ContinuousLinearEquiv.skewProd_apply]
    change (z.1, L z.2 + D (z.1, 0)) = (z.1, D z)
    rw [← hL, ← map_add]
    rcases z with ⟨p₀, a₀⟩
    simp
  apply exists_joint_local_inverse_preserving_parameter _ _ T hn
    (contDiffAt_fst.prodMk hf) _ (fun _ => rfl)
  rw [hT]
  exact hasFDerivAt_fst.prodMk hD

end Falconer
