import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic

/-! Fixed-size projection formula, without choosing a basis of the moving kernel. -/
namespace Falconer
section Algebra
variable {R : Type*} [Ring R] [StarRing R]

def plateProjB (P A : R) : R := (1-P)*A
def plateProjS (P A : R) : R := P + plateProjB P A * star (plateProjB P A)
def plateProjT (P A J : R) : R := 1 - star (plateProjB P A) * J * plateProjB P A

theorem plateProjB_orthogonal (P A : R) (hp : P * P = P) :
    P * plateProjB P A = 0 := by
  unfold plateProjB
  rw [← mul_assoc, mul_sub, mul_one, hp, sub_self, zero_mul]

theorem plateProjS_mul_complement (P A : R) (hp : P * P = P) (hs : star P = P) :
    plateProjS P A * (1-P) = plateProjB P A * star (plateProjB P A) := by
  have h := congrArg star (plateProjB_orthogonal P A hp)
  rw [star_mul, hs, star_zero] at h
  unfold plateProjS
  rw [add_mul, mul_sub P, mul_one, hp, sub_self, zero_add, mul_assoc, mul_sub, mul_one, h, sub_zero]

theorem plateProjS_selfadjoint (P A : R) (hs : star P = P) :
    star (plateProjS P A) = plateProjS P A := by
  simp [plateProjS, hs]

theorem plateProj_inverse_selfadjoint (S J : R) (hs : star S = S)
    (hl : J*S=1) (hr : S*J=1) : star J=J := by
  have h := congrArg star hl
  rw [star_mul, hs, star_one] at h
  calc
    star J = (J*S)*star J := by rw [hl, one_mul]
    _ = J := by rw [mul_assoc, h, mul_one]

theorem plateProjT_selfadjoint (P A J : R) (hs : star J=J) :
    star (plateProjT P A J) = plateProjT P A J := by
  simp [plateProjT, hs, mul_assoc]

theorem plateProjT_annihilate (P A J : R) (hp : P*P=P) (hs : star P=P)
    (hr : plateProjS P A * J = 1) (hl : J * plateProjS P A = 1) :
    plateProjB P A * plateProjT P A J = 0 := by
  have hB := plateProjB_orthogonal P A hp
  have hstar := congrArg star hB
  rw [star_mul, hs, star_zero] at hstar
  have hPS : P * plateProjS P A = P := by
    unfold plateProjS
    rw [mul_add, hp, ← mul_assoc, hB, zero_mul, add_zero]
  have hPJ : P * J = P := by
    calc P * J = (P * plateProjS P A) * J := by rw [hPS]
      _ = P := by rw [mul_assoc, hr, mul_one]
  have hBB : plateProjB P A * star (plateProjB P A) * J = 1-P := by
    have h := hr
    unfold plateProjS at h
    rw [add_mul, hPJ] at h
    exact eq_sub_of_add_eq' h
  unfold plateProjT
  rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, hBB, sub_mul, one_mul, hB, sub_zero, sub_self]

theorem plateProjT_idempotent (P A J : R)
    (h : plateProjB P A * plateProjT P A J = 0) :
    plateProjT P A J * plateProjT P A J = plateProjT P A J := by
  conv_lhs => lhs; unfold plateProjT
  rw [sub_mul, one_mul, mul_assoc, h, mul_zero, sub_zero]

end Algebra
section Hilbert
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem plateProjT_apply_eq_orthogonalProjection (P A J : E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P)
    (hr : plateProjS P A * J = 1) (hl : J * plateProjS P A = 1)
    [(LinearMap.ker (plateProjB P A).toLinearMap).HasOrthogonalProjection] (v : E) :
    plateProjT P A J v = ((LinearMap.ker (plateProjB P A).toLinearMap).orthogonalProjection v : E) := by
  symm
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · have h := congrArg (fun f : E →L[ℝ] E => f v) (plateProjT_annihilate P A J hp hs hr hl)
    exact h
  · intro w hw
    change plateProjB P A w = 0 at hw
    have hres : v - plateProjT P A J v = star (plateProjB P A) (J (plateProjB P A v)) := by
      simp [plateProjT, ContinuousLinearMap.mul_apply]
    rw [hres, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hw, inner_zero_right]

theorem plateProjS_quadratic (P A : E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P) (z : E) :
    ⟪plateProjS P A z, z⟫_ℝ = ‖P z‖^2 + ‖star (plateProjB P A) z‖^2 := by
  have hP : ⟪P z, z⟫_ℝ = ‖P z‖^2 := by
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left P z
    rw [← ContinuousLinearMap.star_eq_adjoint, hs] at h
    change ‖P z‖^2 = ⟪(P*P) z,z⟫_ℝ at h
    rw [hp] at h
    exact h.symm
  simp only [plateProjS, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, inner_add_left, hP]
  rw [ContinuousLinearMap.star_eq_adjoint]
  rw [← ContinuousLinearMap.adjoint_inner_right (plateProjB P A), real_inner_self_eq_norm_sq]

theorem plateProjS_kernel_trivial (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P) (hAC : A*C=1) (z : E)
    (hz : plateProjS P A z = 0) : z=0 := by
  have h := plateProjS_quadratic P A hp hs z
  rw [hz, inner_zero_left] at h
  have hP : P z = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P z‖,sq_nonneg ‖star (plateProjB P A) z‖])
  have hB : star (plateProjB P A) z = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P z‖,sq_nonneg ‖star (plateProjB P A) z‖])
  have hCA := congrArg star hAC
  rw [star_mul, star_one] at hCA
  have hzA : star A z = 0 := by
    simpa [plateProjB, star_mul, star_sub, hs, ContinuousLinearMap.mul_apply, hP] using hB
  have h' := congrArg (fun f : E →L[ℝ] E => f z) hCA
  simpa [ContinuousLinearMap.mul_apply, hzA] using h'.symm

theorem plateProjS_has_inverse [FiniteDimensional ℝ E] (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P) (hAC : A*C=1) :
    ∃ J : E →L[ℝ] E, plateProjS P A * J=1 ∧ J * plateProjS P A=1 := by
  let S := plateProjS P A
  have hinj : Function.Injective S.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    exact plateProjS_kernel_trivial P A C hp hs hAC z hz
  let L := (LinearEquiv.ofBijective S.toLinearMap ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  refine ⟨L.symm.toContinuousLinearMap, ?_, ?_⟩
  · ext z
    exact L.apply_symm_apply z
  · ext z
    exact L.symm_apply_apply z
end Hilbert

section Actual
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (H : Submodule ℝ E) [H.HasOrthogonalProjection]

noncomputable def plateProjP : E →L[ℝ] E := H.subtypeL.comp H.orthogonalProjection

theorem plateProjP_idempotent : plateProjP H * plateProjP H = plateProjP H := by
  ext z
  simp [plateProjP, ContinuousLinearMap.mul_apply, H.orthogonalProjection_mem_subspace_eq_self]

theorem plateProjP_selfadjoint : star (plateProjP H) = plateProjP H := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr H.inner_orthogonalProjection_left_eq_right

theorem plateProjP_complement [Hᗮ.HasOrthogonalProjection] :
    1 - plateProjP H = Hᗮ.subtypeL.comp Hᗮ.orthogonalProjection := by
  ext z
  simp [plateProjP, H.orthogonalProjection_orthogonal_val]

theorem plateProjB_right_correction (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hac : A*C=1) :
    plateProjB P A * C * plateProjB P A = plateProjB P A := by
  unfold plateProjB
  rw [mul_assoc (1-P) A C, hac, mul_one]
  have hQ : (1-P)*(1-P)=1-P := by
    noncomm_ring [hp]
  rw [← mul_assoc, hQ]

theorem plateProjB_kernel_correction (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hac : A*C=1) (v : E) :
    v - C (plateProjB P A v) ∈ LinearMap.ker (plateProjB P A).toLinearMap := by
  have h := congrArg (fun f : E →L[ℝ] E => f v) (plateProjB_right_correction P A C hp hac)
  change plateProjB P A (C (plateProjB P A v)) = plateProjB P A v at h
  change plateProjB P A (v - C (plateProjB P A v)) = 0
  rw [map_sub,h,sub_self]

theorem plateProjB_kernel_distance (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hac : A*C=1) (v : E) :
    Metric.infDist v ((LinearMap.ker (plateProjB P A).toLinearMap) : Set E) ≤
      ‖C‖ * ‖plateProjB P A v‖ := by
  apply (Metric.infDist_le_dist_of_mem (plateProjB_kernel_correction P A C hp hac v)).trans
  rw [dist_eq_norm]
  convert C.le_opNorm (plateProjB P A v) using 1
  congr 1
  abel

theorem plateProjS_quantitative (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P) (hac : A*C=1) {M : ℝ}
    (hM : 0 < M) (hC : ‖C‖ ≤ M) (z : E) :
    min 1 (M⁻¹ ^ 2) * ‖z‖^2 ≤ ⟪plateProjS P A z,z⟫_ℝ := by
  have hcstar := congrArg star hac
  rw [star_mul, star_one] at hcstar
  have hstar : star (plateProjB P A) = star A * (1-P) := by simp [plateProjB,hs]
  have hrep : (1-P) z = star C (star (plateProjB P A) z) := by
    rw [hstar, ← ContinuousLinearMap.mul_apply, ← mul_assoc, hcstar, one_mul]
  have hc : ‖(1-P) z‖ ≤ M * ‖star (plateProjB P A) z‖ := by
    rw [hrep]
    have hCstar : ‖star C‖ ≤ M := by
      rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
      exact hC
    exact ((star C).le_opNorm _).trans (mul_le_mul_of_nonneg_right hCstar (norm_nonneg _))
  have hq : ‖(1-P) z‖ * M⁻¹ ≤ ‖star (plateProjB P A) z‖ := by
    calc
      _ ≤ (M * ‖star (plateProjB P A) z‖) * M⁻¹ := mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hM.le)
      _ = _ := by field_simp
  have hq2 : (M⁻¹)^2 * ‖(1-P) z‖^2 ≤ ‖star (plateProjB P A) z‖^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hM.le)) hq 2
    nlinarith only [h]
  have hsplit : ‖z‖^2 = ‖P z‖^2 + ‖(1-P) z‖^2 := by
    have horth : ⟪P z,(1-P) z⟫_ℝ = 0 := by
      have hmul : P*(1-P)=0 := by rw [mul_sub, mul_one, hp,sub_self]
      calc
        ⟪P z,(1-P) z⟫_ℝ = ⟪star P z,(1-P) z⟫_ℝ := by rw [hs]
        _ = ⟪z,(P*(1-P)) z⟫_ℝ := by rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]; rfl
        _ = 0 := by rw [hmul]; simp
    have hz : z = P z + (1-P) z := by simp [ContinuousLinearMap.sub_apply]
    conv_lhs => rw [hz]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [plateProjS_quadratic P A hp hs, hsplit, mul_add]
  exact add_le_add
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 (M⁻¹ ^ 2)) (sq_nonneg ‖P z‖))
    ((mul_le_mul_of_nonneg_right (min_le_right 1 (M⁻¹ ^ 2)) (sq_nonneg ‖(1-P) z‖)).trans hq2)

end Actual

section Smoke
variable {R : Type*} [Ring R] [StarRing R]

theorem plateProjT_identity (P : R) (hp : P*P=P) (hs : star P=P) :
    plateProjT P 1 1 = P := by
  simp [plateProjT, plateProjB, hs]
  noncomm_ring [hp]

theorem plateProjS_identity (P : R) (hp : P*P=P) (hs : star P=P) :
    plateProjS P 1 = 1 := by
  simp [plateProjS, plateProjB, hs]
  noncomm_ring [hp]

theorem plateProjT_top (A J : R) : plateProjT 1 A J = 1 := by
  simp [plateProjT,plateProjB]

theorem plateProjT_bot (A J : R) (hr : plateProjS 0 A * J=1)
    (hl : J * plateProjS 0 A=1) (Z : R) (hZA : Z*A=1) :
    plateProjT 0 A J=0 := by
  have h := plateProjT_annihilate 0 A J (by simp) (by simp) hr hl
  simp [plateProjB] at h
  calc
    plateProjT 0 A J = (Z*A)*plateProjT 0 A J := by rw [hZA,one_mul]
    _ = 0 := by rw [mul_assoc,h,mul_zero]

end Smoke

section Moving
open scoped InnerProductSpace
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem plateProjS_isUnit (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P) (hac : A*C=1) : IsUnit (plateProjS P A) := by
  obtain ⟨J,hj,hj'⟩ := plateProjS_has_inverse P A C hp hs hac
  exact ⟨⟨_,J,hj,hj'⟩,rfl⟩

noncomputable def plateProjMoving (P A : E →L[ℝ] E) : E →L[ℝ] E :=
  plateProjT P A (Ring.inverse (plateProjS P A))

theorem plateProjMoving_apply_eq (P A C : E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P) (hac : A*C=1) (v : E) :
    plateProjMoving P A v = ((LinearMap.ker (plateProjB P A).toLinearMap).orthogonalProjection v : E) := by
  have h := plateProjS_isUnit P A C hp hs hac
  exact plateProjT_apply_eq_orthogonalProjection P A _ hp hs (Ring.mul_inverse_cancel _ h)
    (Ring.inverse_mul_cancel _ h) v

theorem plateProjMoving_contDiffAt (P : E →L[ℝ] E) (A : X → E →L[ℝ] E)
    (hp : P*P=P) (hs : star P=P) {x : X} {n : WithTop ℕ∞}
    (C : E →L[ℝ] E) (hac : A x*C=1) (hA : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => plateProjMoving P (A y)) x := by
  let B := fun y => plateProjB P (A y)
  have hB : ContDiffAt ℝ n B x := contDiffAt_const.mul hA
  let adj : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hBs : ContDiffAt ℝ n (fun y => star (B y)) x :=
    adj.contDiff.contDiffAt.comp x hB
  have hS : ContDiffAt ℝ n (fun y => plateProjS P (A y)) x :=
    contDiffAt_const.add (hB.mul hBs)
  obtain ⟨u,hu⟩ := plateProjS_isUnit P (A x) C hp hs hac
  have hi : ContDiffAt ℝ n Ring.inverse (plateProjS P (A x)) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hJ := hi.comp x hS
  exact contDiffAt_const.sub ((hBs.mul hJ).mul hB)

end Moving

section MatrixTransport
open Matrix
open scoped Matrix.L2OpNorm
variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev plateMatrixE := EuclideanSpace ℝ d
noncomputable abbrev plateMatrixCLM := Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ)

theorem plateProj_transport_B (P A : Matrix d d ℝ) :
    plateMatrixCLM (plateProjB P A) = plateProjB (plateMatrixCLM P) (plateMatrixCLM A) := by
  simp [plateProjB]

theorem plateProj_transport_S (P A : Matrix d d ℝ) :
    plateMatrixCLM (plateProjS P A) = plateProjS (plateMatrixCLM P) (plateMatrixCLM A) := by
  simp [plateProjS,map_star,plateProj_transport_B]

theorem plateProj_transport_T (P A J : Matrix d d ℝ) :
    plateMatrixCLM (plateProjT P A J) =
      plateProjT (plateMatrixCLM P) (plateMatrixCLM A) (plateMatrixCLM J) := by
  simp [plateProjT,map_star,plateProj_transport_B]

theorem plateProj_matrix_normalGram_nonsingular (P A : Matrix d d ℝ)
    (hp : P*P=P) (hs : Pᵀ=P) (ha : A.det ≠ 0) :
    (plateProjS P A).det ≠ 0 := by
  have hp' : plateMatrixCLM P * plateMatrixCLM P = plateMatrixCLM P := by
    rw [← map_mul,hp]
  have hs' : star (plateMatrixCLM P) = plateMatrixCLM P := by
    rw [← map_star]
    congr 1
  have hac : plateMatrixCLM A * plateMatrixCLM A⁻¹=1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), map_one]
  have h := plateProjS_isUnit _ _ _ hp' hs' hac
  rw [← plateProj_transport_S] at h
  have h' : IsUnit (plateProjS P A) := by
    simpa using h.map (plateMatrixCLM (d := d)).symm.toMonoidHom
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h')

theorem plateProj_matrix_kernel_projection (P A : Matrix d d ℝ)
    (hp : P*P=P) (hs : Pᵀ=P) (ha : A.det ≠ 0) (v : EuclideanSpace ℝ d) :
    plateMatrixCLM (plateProjT P A ((plateProjS P A)⁻¹)) v =
      ((LinearMap.ker (plateMatrixCLM (plateProjB P A)).toLinearMap).orthogonalProjection v :
        EuclideanSpace ℝ d) := by
  rw [plateProj_transport_T, plateProj_transport_B]
  apply plateProjT_apply_eq_orthogonalProjection
  · rw [← map_mul,hp]
  · rw [← map_star]
    congr 1
  · rw [← plateProj_transport_S, ← map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (plateProj_matrix_normalGram_nonsingular P A hp hs ha)), map_one]
  · rw [← plateProj_transport_S, ← map_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (plateProj_matrix_normalGram_nonsingular P A hp hs ha)), map_one]

end MatrixTransport
end Falconer
