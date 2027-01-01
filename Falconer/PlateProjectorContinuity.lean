import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! The moving kernel projector is quantitatively stable under uniformly
bounded right corrections. No choice of frames or differentiated
eigenvectors is needed. -/
namespace Falconer
noncomputable section
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

def plateKernelProjection (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (LinearMap.ker A.toLinearMap).subtypeL.comp
    (LinearMap.ker A.toLinearMap).orthogonalProjection

theorem plateKernelProjection_apply_norm (A : E →L[ℝ] E) (v : E) :
    ‖plateKernelProjection A v‖ ≤ ‖v‖ := by
  let V := LinearMap.ker A.toLinearMap
  change ‖V.orthogonalProjection v‖ ≤ ‖v‖
  calc
    _ ≤ ‖V.orthogonalProjection‖ * ‖v‖ := V.orthogonalProjection.le_opNorm _
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right V.orthogonalProjection_norm_le (norm_nonneg _)
    _ = _ := one_mul _

theorem plateKernelProjection_annihilate (A : E →L[ℝ] E) (v : E) :
    A (plateKernelProjection A v) = 0 :=
  (LinearMap.ker A.toLinearMap).orthogonalProjection v |>.property

theorem plateKernelProjection_star (A : E →L[ℝ] E) :
    star (plateKernelProjection A) = plateKernelProjection A := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    (LinearMap.ker A.toLinearMap).inner_orthogonalProjection_left_eq_right

/-- Orthogonal minimality bounds distance to the actual kernel using
only a right correction on the image, not a global inverse of A. -/
theorem plateKernelProjection_residual (A C : E →L[ℝ] E)
    (h : A*C*A = A) (v : E) :
    ‖v - plateKernelProjection A v‖ ≤ ‖C‖ * ‖A v‖ := by
  let V := LinearMap.ker A.toLinearMap
  have hk : v - C (A v) ∈ V := by
    change A (v - C (A v)) = 0
    have hv := congrArg (fun f : E →L[ℝ] E => f v) h
    change A (C (A v)) = A v at hv
    rw [map_sub,hv,sub_self]
  change ‖v - (V.orthogonalProjection v : E)‖ ≤ _
  calc
    _ ≤ ‖v - (⟨v-C (A v),hk⟩ : V)‖ := by
      rw [Submodule.orthogonalProjection_minimal]
      exact
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ _
    _ = ‖C (A v)‖ := by congr 1; simp
    _ ≤ _ := C.le_opNorm _

theorem plateKernelProjection_cross (A B C : E →L[ℝ] E)
    (h : A*C*A = A) :
    ‖(1 - plateKernelProjection A) * plateKernelProjection B‖ ≤
      ‖C‖ * ‖A-B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := plateKernelProjection B v
  change ‖w - plateKernelProjection A w‖ ≤ _
  have hw : B w = 0 := plateKernelProjection_annihilate B v
  have heq : A w = (A-B) w := by rw [ContinuousLinearMap.sub_apply, hw, sub_zero]
  calc
    _ ≤ ‖C‖ * ‖A w‖ := plateKernelProjection_residual A C h w
    _ = ‖C‖ * ‖(A-B) w‖ := by rw [heq]
    _ ≤ ‖C‖ * (‖A-B‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((A-B).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖C‖ * (‖A-B‖ * ‖v‖) := by
      gcongr
      exact plateKernelProjection_apply_norm B v
    _ = _ := by ring

/-- Off-diagonal projector identity, with the second block controlled
by its adjoint. Both actual kernel projections may vary independently. -/
theorem plateKernelProjection_diff_le (A B C D : E →L[ℝ] E)
    (hA : A*C*A = A) (hB : B*D*B = B) :
    ‖plateKernelProjection A - plateKernelProjection B‖ ≤
      (‖C‖ + ‖D‖) * ‖A-B‖ := by
  let P := plateKernelProjection A
  let Q := plateKernelProjection B
  change ‖P-Q‖ ≤ _
  have heq : P-Q = (1-Q)*P - Q*(1-P) := by noncomm_ring
  have hstar : star ((1-P)*Q) = Q*(1-P) := by
    simp [P,Q,plateKernelProjection_star,star_mul,star_sub]
  have hnorm : ‖Q*(1-P)‖ = ‖(1-P)*Q‖ := by
    rw [← hstar, ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]
  calc
    _ = ‖(1-Q)*P - Q*(1-P)‖ := by rw [heq]
    _ ≤ ‖(1-Q)*P‖ + ‖Q*(1-P)‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖B-A‖ + ‖C‖ * ‖A-B‖ := by
      rw [hnorm]
      exact add_le_add (plateKernelProjection_cross B A D hB)
        (plateKernelProjection_cross A B C hA)
    _ = _ := by rw [norm_sub_rev B A]; ring

/-- Uniform Lipschitz bound for actual moving kernels after bounding
the inverse-log correction at each of two unrelated anchors. -/
theorem plateKernelProjection_uniform (A B C D : E →L[ℝ] E)
    (hA : A*C*A = A) (hB : B*D*B = B) {M : ℝ}
    (hC : ‖C‖ ≤ M) (hD : ‖D‖ ≤ M) :
    ‖plateKernelProjection A - plateKernelProjection B‖ ≤ 2*M*‖A-B‖ :=
  (plateKernelProjection_diff_le A B C D hA hB).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- For A=(1-P)T and C=T⁻¹ the right-correction equation holds
because P is an orthogonal projector. -/
theorem plateKernelProjection_log_correction (P T C : E →L[ℝ] E)
    (hP : P*P = P) (hTC : T*C = 1) :
    ((1-P)*T)*C*((1-P)*T) = (1-P)*T := by
  have h : (1-P)*(1-P)=1-P := by noncomm_ring [hP]
  rw [mul_assoc (1-P) T C,hTC,mul_one,← mul_assoc,h]

/-- Joint stability allowing both H (encoded by P) and the log
derivative to vary. -/
theorem plateKernelProjection_log_stability (P Q T S C D : E →L[ℝ] E)
    (hP : P*P=P) (hQ : Q*Q=Q) (hTC : T*C=1) (hSD : S*D=1)
    {M : ℝ} (hC : ‖C‖ ≤ M) (hD : ‖D‖ ≤ M) :
    ‖plateKernelProjection ((1-P)*T) -
        plateKernelProjection ((1-Q)*S)‖ ≤ 2*M*‖(1-P)*T-(1-Q)*S‖ :=
  plateKernelProjection_uniform _ _ C D
    (plateKernelProjection_log_correction P T C hP hTC)
    (plateKernelProjection_log_correction Q S D hQ hSD) hC hD

/-- Separate variation in the plate projection and the log derivative:
the bound needs only norms and product estimates in fixed frames. -/
theorem plateKernelProjection_joint_le (P Q T S C D : E →L[ℝ] E)
    (hP : P*P=P) (hQ : Q*Q=Q) (hTC : T*C=1) (hSD : S*D=1)
    {M : ℝ} (hC : ‖C‖ ≤ M) (hD : ‖D‖ ≤ M) :
    ‖plateKernelProjection ((1-P)*T) -
        plateKernelProjection ((1-Q)*S)‖ ≤
      2*M*(‖1-P‖*‖T-S‖+‖P-Q‖*‖S‖) := by
  have hM := (norm_nonneg C).trans hC
  refine (plateKernelProjection_log_stability P Q T S C D hP hQ hTC hSD hC hD).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have heq : (1-P)*T-(1-Q)*S = (1-P)*(T-S)+(Q-P)*S := by noncomm_ring
  rw [heq]
  calc
    _ ≤ ‖(1-P)*(T-S)‖+‖(Q-P)*S‖ := norm_add_le _ _
    _ ≤ ‖1-P‖*‖T-S‖+‖Q-P‖*‖S‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by rw [norm_sub_rev Q P]

/-- Actual projection onto H, and the projected log derivative's kernel
projector, with the log inverse supplied by an equivalence. -/
def plateLogPlaneProjection (H : Submodule ℝ E) : E →L[ℝ] E :=
  H.subtypeL.comp H.orthogonalProjection

theorem plateLogPlaneProjection_idempotent (H : Submodule ℝ E) :
    plateLogPlaneProjection H * plateLogPlaneProjection H = plateLogPlaneProjection H := by
  ext z
  simp [plateLogPlaneProjection, ContinuousLinearMap.mul_apply,
    H.orthogonalProjection_mem_subspace_eq_self]

/-- The endomorphism used for stability has exactly the geometric
kernel tested by the orthogonal complement component of the log. -/
theorem plateKernelProjection_same_normal (H : Submodule ℝ E)
    (T : E →L[ℝ] E) :
    LinearMap.ker ((1-plateLogPlaneProjection H)*T).toLinearMap =
      LinearMap.ker (Hᗮ.orthogonalProjection.comp T).toLinearMap := by
  ext z
  change (1-plateLogPlaneProjection H) (T z)=0 ↔ Hᗮ.orthogonalProjection (T z)=0
  have h : (1-plateLogPlaneProjection H) (T z) = (Hᗮ.orthogonalProjection (T z) : E) := by
    simp [plateLogPlaneProjection, H.orthogonalProjection_orthogonal_val]
  rw [h]
  exact Submodule.coe_eq_zero

theorem plateKernelProjection_actual_log (H K : Submodule ℝ E)
    (T S : E ≃L[ℝ] E) {M : ℝ}
    (hT : ‖T.symm.toContinuousLinearMap‖ ≤ M)
    (hS : ‖S.symm.toContinuousLinearMap‖ ≤ M) :
    ‖plateKernelProjection ((1-plateLogPlaneProjection H)*T.toContinuousLinearMap) -
      plateKernelProjection ((1-plateLogPlaneProjection K)*S.toContinuousLinearMap)‖ ≤
      2*M*(‖1-plateLogPlaneProjection H‖*‖T.toContinuousLinearMap-S.toContinuousLinearMap‖+
        ‖plateLogPlaneProjection H-plateLogPlaneProjection K‖*‖S.toContinuousLinearMap‖) := by
  have hTC : T.toContinuousLinearMap*T.symm.toContinuousLinearMap=1 := by
    ext z
    exact T.apply_symm_apply z
  have hSC : S.toContinuousLinearMap*S.symm.toContinuousLinearMap=1 := by
    ext z
    exact S.apply_symm_apply z
  exact plateKernelProjection_joint_le _ _ _ _ _ _
    (plateLogPlaneProjection_idempotent H) (plateLogPlaneProjection_idempotent K)
    hTC hSC hT hS


/-- Quantitative Lipschitz continuity on the actual parameter set; no
smooth selection of moving bases or continuity of the inverses needed. -/
theorem plateKernelProjection_lipschitzOn {X : Type*} [PseudoMetricSpace X]
    (U : Set X) (A C : X → E →L[ℝ] E) (K M : ℝ≥0)
    (hA : LipschitzOnWith K A U)
    (hcor : ∀ x ∈ U, A x*C x*A x=A x)
    (hC : ∀ x ∈ U, ‖C x‖ ≤ (M:ℝ)) :
    LipschitzOnWith ((2:ℝ≥0)*M*K) (fun x => plateKernelProjection (A x)) U := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hA ⊢
  intro x hx y hy
  rw [dist_eq_norm]
  have h := hA x hx y hy
  rw [dist_eq_norm] at h
  refine (plateKernelProjection_uniform (A x) (A y) (C x) (C y)
    (hcor x hx) (hcor y hy) (hC x hx) (hC y hy)).trans ?_
  simp only [NNReal.coe_mul,NNReal.coe_ofNat]
  calc
    _ ≤ 2*(M:ℝ)*((K:ℝ)*dist x y) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem plateKernelProjection_continuousOn_of_lipschitz {X : Type*} [PseudoMetricSpace X]
    (U : Set X) (A C : X → E →L[ℝ] E) (K M : ℝ≥0)
    (hA : LipschitzOnWith K A U)
    (hcor : ∀ x ∈ U, A x*C x*A x=A x)
    (hC : ∀ x ∈ U, ‖C x‖ ≤ (M:ℝ)) :
    ContinuousOn (fun x => plateKernelProjection (A x)) U :=
  (plateKernelProjection_lipschitzOn U A C K M hA hcor hC).continuousOn

/-- At an exact tangent vector, the moving projector retains it
without any residual error. -/
theorem plateKernelProjection_exact (A : E →L[ℝ] E) (v : E) (hv : A v = 0) :
    plateKernelProjection A v = v := by
  change ((LinearMap.ker A.toLinearMap).orthogonalProjection v : E) = v
  exact congrArg Subtype.val ((LinearMap.ker A.toLinearMap).orthogonalProjection_mem_subspace_eq_self ⟨v,hv⟩)


end
end Falconer
