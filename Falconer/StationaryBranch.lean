import Falconer.NormalChartDifferential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Smooth parameter-dependent zeros from a nonsingular partial derivative.
The augmented inverse preserves the parameter, so evaluating it on the
zero section preserves the original family rather than rechoosing it. -/

open Set Filter
open scoped Topology ContDiff
namespace Falconer

theorem exists_smooth_zero_branch
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    {f : P × A → A} {p : P} {u : A} {D : P × A →L[ℝ] A}
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ n f (p,u)) (hD : HasFDerivAt f D (p,u))
    (hz : f (p,u) = 0) (hi : Function.Injective (fun v : A ↦ D (0,v))) :
    ∃ b : P → A, b p = u ∧ ContDiffAt ℝ n b p ∧
      (∀ᶠ q in 𝓝 p, f (q,b q) = 0) ∧
      (∀ᶠ z in 𝓝 (p,u), f z = 0 → z.2 = b z.1) := by
  let D' := D.comp (ContinuousLinearMap.inr ℝ P A)
  have hi' : Function.Injective D'.toLinearMap := hi
  let L := (LinearMap.linearEquivOfInjective D'.toLinearMap hi'
    (rfl : Module.finrank ℝ A = Module.finrank ℝ A)).toContinuousLinearEquiv
  obtain ⟨e,he,ht,hF,hs,hparam⟩ :=
    exists_joint_local_inverse_of_fiber_derivative f (p,u) L hn hf hD (fun _ ↦ rfl)
  rw [hz] at ht hs
  let j : P → P × A := fun q ↦ (q,0)
  let b : P → A := fun q ↦ (e.symm (j q)).2
  have hj : ContDiff ℝ n j := contDiff_id.prodMk contDiff_const
  have hbase : e (p,u) = j p := by rw [hF]; simp [j,hz]
  refine ⟨b, ?_, (hs.comp p hj.contDiffAt).snd, ?_, ?_⟩
  · have hh := e.left_inv he
    rw [hbase] at hh
    exact congrArg Prod.snd hh
  · filter_upwards [hj.continuous.continuousAt.eventually_mem (e.open_target.mem_nhds ht)]
      with q hq
    have hright := e.right_inv hq
    have heq : (q,b q) = e.symm (j q) := Prod.ext (hparam _ hq).symm rfl
    rw [heq]
    rw [hF] at hright
    exact congrArg Prod.snd hright
  · filter_upwards [e.open_source.mem_nhds he] with z hze hz'
    have heq : e z = j z.1 := by rw [hF]; simp [j,hz']
    have hh := e.left_inv hze
    rw [heq] at hh
    exact (congrArg Prod.snd hh).symm

/-- Once a branch is obtained, its critical value has the same local regularity
as the branch and the scalar phase. -/
theorem contDiffAt_value_on_stationary_branch
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : P × A → ℝ} {p : P} {b : P → A} {n : WithTop ℕ∞}
    (hF : ContDiffAt ℝ n F (p,b p)) (hb : ContDiffAt ℝ n b p) :
    ContDiffAt ℝ n (fun q ↦ F (q,b q)) p :=
  hF.comp p (contDiffAt_id.prodMk hb)

noncomputable def stationaryFiberGradient
    {P A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    (F : P × A → ℝ) (z : P × A) : A :=
  (InnerProductSpace.toDual ℝ A).symm (fderiv ℝ (fun v ↦ F (z.1,v)) z.2)

theorem contDiffAt_stationaryFiberGradient
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    {F : P × A → ℝ} {z : P × A} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n F z) (hmn : m+1 ≤ n) :
    ContDiffAt ℝ m (stationaryFiberGradient F) z := by
  have h : ContDiffAt ℝ n
      (Function.uncurry (fun (p : P × A) (v : A) ↦ F (p.1,v))) (z,z.2) :=
    hf.comp _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (InnerProductSpace.toDual ℝ A).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (h.fderiv contDiffAt_snd hmn)

/-- A locally nonsingular fiber Hessian produces a smooth critical-point
branch, with local uniqueness inherited from the augmented inverse. -/
theorem exists_smooth_stationary_branch
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    {F : P × A → ℝ} {p : P} {u : A} {D : P × A →L[ℝ] A}
    {m n : WithTop ℕ∞} (hm : 1 ≤ m) (hmn : m+1 ≤ n)
    (hF : ContDiffAt ℝ n F (p,u))
    (hD : HasFDerivAt (stationaryFiberGradient F) D (p,u))
    (hz : stationaryFiberGradient F (p,u) = 0)
    (hi : Function.Injective (fun v : A ↦ D (0,v))) :
    ∃ b : P → A, b p = u ∧ ContDiffAt ℝ m b p ∧
      (∀ᶠ q in 𝓝 p, fderiv ℝ (fun v ↦ F (q,v)) (b q) = 0) ∧
      (∀ᶠ z in 𝓝 (p,u), fderiv ℝ (fun v ↦ F (z.1,v)) z.2 = 0 → z.2 = b z.1) := by
  obtain ⟨b,hb,hcont,he,heu⟩ :=
    exists_smooth_zero_branch hm (contDiffAt_stationaryFiberGradient hF hmn) hD hz hi
  refine ⟨b,hb,hcont,?_,?_⟩
  · filter_upwards [he] with q hq
    apply (InnerProductSpace.toDual ℝ A).symm.injective
    simpa only [map_zero] using hq
  · filter_upwards [heu] with z hz h
    exact hz (by simp [stationaryFiberGradient,h])

/-- The same strict operator-norm budget used for cap localization is
sufficient for the nonsingularity required by the stationary branch. -/
theorem stationaryDerivative_injective_of_near_neg_id
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : A →L[ℝ] A) (h : ‖L + ContinuousLinearMap.id ℝ A‖ < 1) :
    Function.Injective L := by
  intro v w he
  have hz : L (v-w) = 0 := by simp [map_sub,he]
  have hb := (L + ContinuousLinearMap.id ℝ A).le_opNorm (v-w)
  simp only [ContinuousLinearMap.add_apply, hz, ContinuousLinearMap.id_apply, zero_add] at hb
  by_contra hn
  exact (not_lt_of_ge hb) (by simpa using mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

/-- The scalar phase and a strict Hessian perturbation at the base point
supply all derivative data needed for a smooth stationary value. -/
theorem exists_smooth_stationary_branch_of_hessian_close
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    {F : P × A → ℝ} {p : P} {u : A}
    (hF : ContDiffAt ℝ ∞ F (p,u))
    (hz : fderiv ℝ (fun v ↦ F (p,v)) u = 0)
    (hh : ‖fderiv ℝ (fun v ↦ stationaryFiberGradient F (p,v)) u +
      ContinuousLinearMap.id ℝ A‖ < 1) :
    ∃ b : P → A, b p = u ∧ ContDiffAt ℝ ∞ b p ∧
      ContDiffAt ℝ ∞ (fun q ↦ F (q,b q)) p ∧
      (∀ᶠ q in 𝓝 p, fderiv ℝ (fun v ↦ F (q,v)) (b q) = 0) ∧
      (∀ᶠ z in 𝓝 (p,u), fderiv ℝ (fun v ↦ F (z.1,v)) z.2 = 0 → z.2 = b z.1) := by
  have hg : ContDiffAt ℝ ∞ (stationaryFiberGradient F) (p,u) :=
    contDiffAt_stationaryFiberGradient hF (by simp)
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  have hpartial := (hd.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) p u)).fderiv
  have hi := stationaryDerivative_injective_of_near_neg_id _ hh
  obtain ⟨b,hb,hbs,hbe,hbu⟩ := exists_smooth_stationary_branch (by simp)
    (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞) hF hd (by simp [stationaryFiberGradient,hz])
    (by
      intro x y hxy
      apply hi
      change (fderiv ℝ (stationaryFiberGradient F ∘ Prod.mk p) u) x =
        (fderiv ℝ (stationaryFiberGradient F ∘ Prod.mk p) u) y
      rw [hpartial]
      exact hxy)
  exact ⟨b,hb,hbs,contDiffAt_value_on_stationary_branch (by rwa [hb]) hbs,hbe,hbu⟩

end Falconer
