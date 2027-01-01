import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic

/-! Quantitative row selection for a transverse pair of plates.
The tangent projections are genuine orthogonal projections (encoded as
self-adjoint idempotent contractions). The geometric derivative estimate
then uses a first normal block and one appended normal row, completed
by coordinates on their common kernel. -/
namespace Falconer
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem plate_projection_cross_identity (P Q : E →L[ℝ] E) :
    P-Q = P.comp (ContinuousLinearMap.id ℝ E-Q) -
      (ContinuousLinearMap.id ℝ E-P).comp Q := by
  ext x
  simp

theorem plate_projection_cross_large (P Q : E →L[ℝ] E) {δ : ℝ}
    (h : δ < ‖P-Q‖) :
    δ/2 < ‖P.comp (ContinuousLinearMap.id ℝ E-Q)‖ ∨
      δ/2 < ‖(ContinuousLinearMap.id ℝ E-P).comp Q‖ := by
  by_contra! hn
  have H := norm_sub_le (P.comp (ContinuousLinearMap.id ℝ E-Q))
    ((ContinuousLinearMap.id ℝ E-P).comp Q)
  rw [← plate_projection_cross_identity P Q] at H
  linarith

theorem plate_projection_swapped_cross_norm [CompleteSpace E] (P Q : E →L[ℝ] E)
    (hP : ContinuousLinearMap.adjoint P = P) (hQ : ContinuousLinearMap.adjoint Q = Q) :
    ‖(ContinuousLinearMap.id ℝ E-P).comp Q‖ =
      ‖Q.comp (ContinuousLinearMap.id ℝ E-P)‖ := by
  let A := (ContinuousLinearMap.id ℝ E-P).comp Q
  have he : ContinuousLinearMap.adjoint A = Q.comp (ContinuousLinearMap.id ℝ E-P) := by
    simp [A, ContinuousLinearMap.adjoint_comp, map_sub, hP, hQ,
      ContinuousLinearMap.adjoint_id]
  rw [← he]
  exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A).symm

theorem plate_projection_normal_witness (P Q : E →L[ℝ] E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : Q.comp Q = Q)
    (hQc : ‖ContinuousLinearMap.id ℝ E-Q‖ ≤ 1)
    (h : δ < ‖P.comp (ContinuousLinearMap.id ℝ E-Q)‖) :
    ∃ n : E, ‖n‖ = 1 ∧ Q n = 0 ∧ δ < ‖P n‖ := by
  by_contra! hn
  apply (not_le_of_gt h)
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro x
  let v := (ContinuousLinearMap.id ℝ E-Q) x
  have hv : Q v = 0 := by
    dsimp [v]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub]
    have hx := congrArg (fun T : E →L[ℝ] E => T x) hQ
    simpa only [ContinuousLinearMap.comp_apply] using sub_eq_zero.mpr hx.symm
  change ‖P v‖ ≤ δ * ‖x‖
  by_cases hz : v = 0
  · simp [hz, mul_nonneg hδ (norm_nonneg x)]
  · have hp : 0 < ‖v‖ := norm_pos_iff.mpr hz
    let n := ‖v‖⁻¹ • v
    have hn1 : ‖n‖ = 1 := by rw [show n = ‖v‖⁻¹ • v from rfl,norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    have hn0 : Q n = 0 := by simp [n,hv]
    have hnp := hn n hn1 hn0
    have he : v = ‖v‖ • n := by simp [n, smul_smul, mul_inv_cancel₀ hp.ne']
    have hbound : ‖v‖ ≤ ‖x‖ := by
      exact (ContinuousLinearMap.le_opNorm _ x).trans (by nlinarith [norm_nonneg x])
    calc
      ‖P v‖ = ‖v‖ * ‖P n‖ := by nth_rw 1 [he]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
      _ ≤ ‖v‖ * δ := mul_le_mul_of_nonneg_left hnp (norm_nonneg _)
      _ ≤ δ * ‖x‖ := by rw [mul_comm ‖v‖]; exact mul_le_mul_of_nonneg_left hbound hδ

theorem plate_projection_transverse_normal [CompleteSpace E]
    (P Q : E →L[ℝ] E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : P.comp P = P) (hq : Q.comp Q = Q)
    (hp' : ContinuousLinearMap.adjoint P = P) (hq' : ContinuousLinearMap.adjoint Q = Q)
    (hpC : ‖ContinuousLinearMap.id ℝ E-P‖ ≤ 1) (hqC : ‖ContinuousLinearMap.id ℝ E-Q‖ ≤ 1)
    (h : δ < ‖P-Q‖) :
    (∃ n : E, ‖n‖ = 1 ∧ Q n = 0 ∧ δ/2 < ‖P n‖) ∨
      (∃ n : E, ‖n‖ = 1 ∧ P n = 0 ∧ δ/2 < ‖Q n‖) := by
  rcases plate_projection_cross_large P Q h with h1 | h2
  · exact Or.inl (plate_projection_normal_witness P Q (by positivity) hq hqC h1)
  · rw [plate_projection_swapped_cross_norm P Q hp' hq'] at h2
    exact Or.inr (plate_projection_normal_witness Q P (by positivity) hp hpC h2)

/-- The tangent component of the selected normal gives a unit tangent
direction with exactly its transverse coupling as the appended row. -/
theorem plate_selected_tangent [CompleteSpace E] (P : E →L[ℝ] E)
    (hp : P.comp P = P) (hs : ContinuousLinearMap.adjoint P = P)
    (n : E) (h : 0 < ‖P n‖) :
    ∃ v : E, ‖v‖ = 1 ∧ P v = v ∧ ⟪n,v⟫_ℝ = ‖P n‖ := by
  let v := ‖P n‖⁻¹ • P n
  have hh : P (P n) = P n := congrArg (fun T : E →L[ℝ] E => T n) hp
  have hi : ⟪n,P n⟫_ℝ = ‖P n‖^2 := by
    have ha := ContinuousLinearMap.adjoint_inner_right P n (P n)
    rw [hs, hh] at ha
    exact ha.trans (real_inner_self_eq_norm_sq _)
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [show v = ‖P n‖⁻¹ • P n from rfl,norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  · simp [v,hh]
  · rw [show v = ‖P n‖⁻¹ • P n from rfl,real_inner_smul_right,hi]
    field_simp
    <;> ring

/-- Solving the augmented normal row: after removing the first normal
block, the remaining unit tangent coordinate is determined by the
extra row with coefficient at least Delta; the common kernel coordinates
are already controlled. -/
theorem plate_augmented_rows_inverse (D : E →L[ℝ] F) (n v a z x : E)
    (t : ℝ) {c Δ B : ℝ} (hc : 0 < c) (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1) (hn : ‖n‖ = 1) (hv : ‖v‖ = 1)
    (hdecomp : x = a + t • v + z) (hz : ⟪n,z⟫_ℝ = 0)
    (hcross : Δ ≤ |⟪n,v⟫_ℝ|) (hblock : c * ‖a‖ ≤ ‖D x‖)
    (hD : ‖D x‖ ≤ B) (hrow : |⟪n,x⟫_ℝ| ≤ B) (hZ : ‖z‖ ≤ B) :
    ‖x‖ ≤ ((2/c+2)*B)/Δ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hD
  have ha : ‖a‖ ≤ B/c := by apply (le_div_iff₀ hc).mpr; nlinarith
  have hnab : |⟪n,a⟫_ℝ| ≤ ‖a‖ := by
    simpa [hn] using abs_real_inner_le_norm n a
  have he : t * ⟪n,v⟫_ℝ = ⟪n,x⟫_ℝ-⟪n,a⟫_ℝ := by
    rw [hdecomp,inner_add_right,inner_add_right,real_inner_smul_right,hz]
    ring
  have htb : |t| * Δ ≤ B+B/c := by
    calc
      _ ≤ |t| * |⟪n,v⟫_ℝ| := mul_le_mul_of_nonneg_left hcross (abs_nonneg _)
      _ = |t * ⟪n,v⟫_ℝ| := (abs_mul _ _).symm
      _ = |⟪n,x⟫_ℝ-⟪n,a⟫_ℝ| := by rw [he]
      _ ≤ |⟪n,x⟫_ℝ|+|⟪n,a⟫_ℝ| := by simpa only [Real.norm_eq_abs] using norm_sub_le ⟪n,x⟫_ℝ ⟪n,a⟫_ℝ
      _ ≤ _ := add_le_add hrow (hnab.trans ha)
  have hx : ‖x‖ ≤ ‖a‖+|t|+‖z‖ := by
    rw [hdecomp]
    have H := norm_add_le (a+t•v) z
    have H' := norm_add_le a (t•v)
    rw [norm_smul, Real.norm_eq_abs,hv,mul_one] at H'
    linarith
  apply (le_div_iff₀ hΔ).mpr
  have hAΔ : ‖a‖*Δ ≤ B/c := (mul_le_of_le_one_right (norm_nonneg _) hΔ1).trans ha
  have hZΔ : ‖z‖*Δ ≤ B := (mul_le_of_le_one_right (norm_nonneg _) hΔ1).trans hZ
  have hh := mul_le_mul_of_nonneg_right hx hΔ.le
  calc
    ‖x‖*Δ ≤ (‖a‖+|t|+‖z‖)*Δ := hh
    _ = ‖a‖ * Δ + |t| * Δ + ‖z‖ * Δ := by ring
    _ ≤ B/c+(B+B/c)+B := add_le_add (add_le_add hAΔ htb) hZΔ
    _ = (2/c+2)*B := by ring

/-- The abstract projection identities apply to the actual Hilbert
orthogonal projection on a closed tangent subspace. -/
noncomputable def plateOrthProj (K : Submodule ℝ E) [K.HasOrthogonalProjection] : E →L[ℝ] E :=
  K.subtypeL.comp K.orthogonalProjection

theorem plateOrthProj_idem (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    (plateOrthProj K).comp (plateOrthProj K) = plateOrthProj K := by
  ext x
  simp [plateOrthProj, Submodule.orthogonalProjection_mem_subspace_eq_self]

theorem plateOrthProj_selfAdjoint [CompleteSpace E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    ContinuousLinearMap.adjoint (plateOrthProj K) = plateOrthProj K := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  exact K.inner_orthogonalProjection_left_eq_right

theorem plateOrthProj_complement_norm (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    ‖ContinuousLinearMap.id ℝ E-plateOrthProj K‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hx := K.orthogonalProjection_add_orthogonalProjection_orthogonal x
  have he : x - (K.orthogonalProjection x : E) = Kᗮ.orthogonalProjection x := by
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hx.symm)
  change ‖x-(K.orthogonalProjection x : E)‖ ≤ 1 * ‖x‖
  rw [he]
  change ‖Kᗮ.orthogonalProjection x‖ ≤ 1 * ‖x‖
  exact (ContinuousLinearMap.le_opNorm Kᗮ.orthogonalProjection x).trans
    (mul_le_mul_of_nonneg_right Kᗮ.orthogonalProjection_norm_le (norm_nonneg x))

theorem plateOrthProj_ker (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (n : E) (hn : plateOrthProj K n = 0) : n ∈ Kᗮ := by
  apply Submodule.orthogonalProjection_eq_zero_iff.mp
  apply Subtype.ext
  exact hn

theorem plateOrthProj_range (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (v : E) (hv : plateOrthProj K v = v) : v ∈ K := by
  rw [← hv]
  exact (K.orthogonalProjection v).property

/-- Actual transverse unit normal and tangent for orthogonal plane
projections with a prescribed operator norm gap. -/
theorem plate_actual_transverse_row [CompleteSpace E]
    (K L : Submodule ℝ E) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    {δ : ℝ} (hδ : 0 ≤ δ) (hgap : δ < ‖plateOrthProj K - plateOrthProj L‖) :
    (∃ n ∈ Lᗮ, ∃ v ∈ K, ‖n‖ = 1 ∧ ‖v‖ = 1 ∧ δ/2 < ⟪n,v⟫_ℝ) ∨
      (∃ n ∈ Kᗮ, ∃ v ∈ L, ‖n‖ = 1 ∧ ‖v‖ = 1 ∧ δ/2 < ⟪n,v⟫_ℝ) := by
  rcases plate_projection_transverse_normal (plateOrthProj K) (plateOrthProj L) hδ
    (plateOrthProj_idem K) (plateOrthProj_idem L)
    (plateOrthProj_selfAdjoint K) (plateOrthProj_selfAdjoint L)
    (plateOrthProj_complement_norm K) (plateOrthProj_complement_norm L) hgap with
    ⟨n,hn,hn0,hp⟩ | ⟨n,hn,hn0,hp⟩
  · obtain ⟨v,hv,hvf,hinner⟩ := plate_selected_tangent (plateOrthProj K)
      (plateOrthProj_idem K) (plateOrthProj_selfAdjoint K) n
      (lt_of_le_of_lt (by positivity : 0 ≤ δ/2) hp)
    refine Or.inl ⟨n,plateOrthProj_ker L n hn0,v,plateOrthProj_range K v hvf,hn,hv,?_⟩
    rwa [hinner]
  · obtain ⟨v,hv,hvf,hinner⟩ := plate_selected_tangent (plateOrthProj L)
      (plateOrthProj_idem L) (plateOrthProj_selfAdjoint L) n
      (lt_of_le_of_lt (by positivity : 0 ≤ δ/2) hp)
    refine Or.inr ⟨n,plateOrthProj_ker K n hn0,v,plateOrthProj_range L v hvf,hn,hv,?_⟩
    rwa [hinner]

/-- Actual complementary coordinates to the appended row. The residual
belongs to the common kernel of the first normal block and the new row. -/
theorem plate_actual_augmented_decomposition [CompleteSpace E]
    (P : E →L[ℝ] E) (hp : P.comp P = P) (hs : ContinuousLinearMap.adjoint P = P)
    (n x : E) (hn : 0 < ‖P n‖) :
    let v := ‖P n‖⁻¹ • P n
    let a := x - P x
    let t := ⟪v,P x⟫_ℝ
    let z := P x - t • v
    x = a + t • v + z ∧ P a = 0 ∧ P z = z ∧
      ⟪n,z⟫_ℝ = 0 ∧ ‖v‖ = 1 ∧ ⟪n,v⟫_ℝ = ‖P n‖ := by
  let v := ‖P n‖⁻¹ • P n
  let a := x - P x
  let t := ⟪v,P x⟫_ℝ
  let z := P x - t • v
  have hp' (w : E) : P (P w) = P w := congrArg (fun T : E →L[ℝ] E => T w) hp
  have hv : P v = v := by simp [v,hp']
  have hunit : ‖v‖ = 1 := by
    rw [show v = ‖P n‖⁻¹ • P n from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hnp : ⟪n,P n⟫_ℝ = ‖P n‖^2 := by
    have H := ContinuousLinearMap.adjoint_inner_right P n (P n)
    rw [hs,hp'] at H
    exact H.trans (real_inner_self_eq_norm_sq _)
  have hnv : ⟪n,v⟫_ℝ = ‖P n‖ := by
    rw [show v = ‖P n‖⁻¹ • P n from rfl,real_inner_smul_right,hnp]
    field_simp
    ring
  have hnt : ⟪n,P x⟫_ℝ = ‖P n‖ * t := by
    have H := ContinuousLinearMap.adjoint_inner_right P n (P x)
    rw [hs,hp'] at H
    rw [show t = ⟪‖P n‖⁻¹ • P n,P x⟫_ℝ from rfl,real_inner_smul_left,← H]
    rw [← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  change x = a+t•v+z ∧ P a = 0 ∧ P z = z ∧
    ⟪n,z⟫_ℝ=0 ∧ ‖v‖=1 ∧ ⟪n,v⟫_ℝ=‖P n‖
  refine ⟨?_,?_,?_,?_,hunit,hnv⟩
  · dsimp [a,z]
    abel
  · simp [a,hp']
  · simp [z,hp',hv]
  · rw [show z = P x-t•v from rfl,inner_sub_right,real_inner_smul_right,hnt,hnv]
    ring

/-- Quantitative inverse estimate for the actual frozen normal block,
appended row, and common-kernel coordinate vector. -/
theorem plate_frozen_full_map_inverse [CompleteSpace E] (P : E →L[ℝ] E)
    (hp : P.comp P = P) (hs : ContinuousLinearMap.adjoint P = P)
    (D : E →L[ℝ] F) (n x : E) (hn : ‖n‖ = 1)
    {c Δ B : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hcross : Δ ≤ ‖P n‖) (hblock : c * ‖x - P x‖ ≤ ‖D x‖)
    (hD : ‖D x‖ ≤ B) (hrow : |⟪n,x⟫_ℝ| ≤ B)
    (hZ : ‖P x - ⟪‖P n‖⁻¹ • P n,P x⟫_ℝ • (‖P n‖⁻¹ • P n)‖ ≤ B) :
    ‖x‖ ≤ ((2/c+2)*B)/Δ := by
  have H := plate_actual_augmented_decomposition P hp hs n x (hΔ.trans_le hcross)
  dsimp only at H
  rcases H with ⟨hx,_,_,hz,hv,hi⟩
  exact plate_augmented_rows_inverse D n _ (x-P x) _ x _ hc hΔ hΔ1 hn hv hx hz
    (by rw [hi,abs_of_nonneg (norm_nonneg _)]; exact hcross) hblock hD hrow hZ

end Falconer
