import Falconer.RenWeakCVFrame

namespace Falconer
noncomputable section
open Set Matrix
open scoped BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 2000000
variable {d : ℕ}

/-- Actual Euclidean forward and inverse chart of the completed frame. -/
def renWeakCV_forward (w : Fin d → RenKakeyaSpace d) :
    (Fin d → ℝ) →L[ℝ] RenKakeyaSpace d :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toContinuousLinearMap.comp
    ((renBasisMatrix w).toLin'.toContinuousLinearMap)

def renWeakCV_inverse (w : Fin d → RenKakeyaSpace d) :
    RenKakeyaSpace d →L[ℝ] (Fin d → ℝ) :=
  (((renBasisMatrix w)⁻¹).toLin'.toContinuousLinearMap).comp
    ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).toContinuousLinearMap)

theorem renWeakCV_forward_eq (w : Fin d → RenKakeyaSpace d) (x : Fin d → ℝ) :
    renWeakCV_forward w x = renBasisMap w x := by
  apply (EuclideanSpace.measurableEquiv (Fin d)).injective
  rw [renBasisMap_coord]
  rfl

theorem renWeakCV_forward_bound (w : Fin d → RenKakeyaSpace d)
    (hw : ∀ i, ‖w i‖=1) : ‖renWeakCV_forward w‖ ≤ (d:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [renWeakCV_forward_eq,renBasisMap]
  calc
    _ ≤ ∑ i, ‖x i • w i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,hw, mul_one]
      exact norm_le_pi_norm x i
    _ = _ := by simp [nsmul_eq_mul]

theorem renWeakCV_inverse_apply (w : Fin d → RenKakeyaSpace d) (x : RenKakeyaSpace d)
    (i : Fin d) :
    renWeakCV_inverse w x i = ∑ j, (renBasisMatrix w)⁻¹ i j * x j := rfl

theorem renWeakCV_inverse_bound (w : Fin d → RenKakeyaSpace d)
    (hw : ∀ i, ‖w i‖=1) {D : ℝ} (hD : 0 < D)
    (hdet : D ≤ |(renBasisMatrix w).det|) :
    ‖renWeakCV_inverse w‖ ≤ (d:ℝ)*(d.factorial:ℝ)/D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,renWeakCV_inverse_apply]
  have hm (i j : Fin d) : |renBasisMatrix w i j| ≤ 1 := by
    rw [renBasisMatrix,← Real.norm_eq_abs,← hw j]
    exact PiLp.norm_apply_le _ _
  calc
    _ ≤ ∑ j, |(renBasisMatrix w)⁻¹ i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d, ((d.factorial:ℝ)/D)*‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (renWeakCV_inverse_entry _ hm hD hdet i j)
        (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem renWeakCV_forward_inverse (w : Fin d → RenKakeyaSpace d)
    (h : (renBasisMatrix w).det ≠ 0) (x : RenKakeyaSpace d) :
    renWeakCV_forward w (renWeakCV_inverse w x) = x := by
  apply (EuclideanSpace.measurableEquiv (Fin d)).injective
  change (renBasisMatrix w).mulVec ((renBasisMatrix w)⁻¹.mulVec (fun j => x j)) = (fun j => x j)
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

theorem renWeakCV_inverse_axis (w : Fin d → RenKakeyaSpace d)
    (h : (renBasisMatrix w).det ≠ 0) (i : Fin d) :
    renWeakCV_inverse w (w i) = Pi.single i 1 := by
  change (renBasisMatrix w)⁻¹.mulVec (fun j => w i j) = _
  have he : (fun j => w i j) = (renBasisMatrix w).mulVec (Pi.single i 1) := by
    funext j
    simp [Matrix.mulVec, dotProduct,renBasisMatrix,Pi.single_apply]
  rw [he,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

/-- Quantitative coordinate normalization with an exact original-to-frame inverse,
and no dependence on the cardinal of the original tube families. -/
theorem renWeakCV_normalize_frame {m l : ℕ}
    (v : Fin m → RenKakeyaSpace (m+l)) (hv : ∀ i, ‖v i‖=1)
    {D : ℝ} (hD : 0 < D) (hGram : D^2 ≤ (renGram v).det) :
    ∃ F : (Fin (m+l) → ℝ) →L[ℝ] RenKakeyaSpace (m+l),
    ∃ G : RenKakeyaSpace (m+l) →L[ℝ] (Fin (m+l) → ℝ),
      (∀ x, F (G x)=x) ∧
      (∀ i, G (v i)=Pi.single (Fin.castAdd l i) 1) ∧
      ‖F‖ ≤ ((m+l:ℕ):ℝ) ∧
      ‖G‖ ≤ ((m+l:ℕ):ℝ)*((m+l).factorial:ℝ)/D := by
  have hg0 : (renGram v).det ≠ 0 := by
    exact ne_of_gt ((sq_pos_of_pos hD).trans_le hGram)
  obtain ⟨w,hw,hwn,hwd⟩ := renWeakCV_complete_frame (l:=l) v (by simp [RenKakeyaSpace]) hv hg0
  have he : (renGram w).det = ((renBasisMatrix w).det)^2 := by
    rw [renBasisMatrix_gram,Matrix.det_mul,Matrix.det_transpose,pow_two]
  have hA : D ≤ |(renBasisMatrix w).det| := by
    rw [← hwd,he] at hGram
    by_contra H
    have H' : |(renBasisMatrix w).det| < D := lt_of_not_ge H
    have hh := mul_pos (sub_pos.mpr H') (show 0 < D + |(renBasisMatrix w).det| by positivity)
    have he' := sq_abs (renBasisMatrix w).det
    nlinarith
  have hne : (renBasisMatrix w).det ≠ 0 := abs_pos.mp (hD.trans_le hA)
  refine ⟨renWeakCV_forward w,renWeakCV_inverse w,renWeakCV_forward_inverse _ hne,?_,
      renWeakCV_forward_bound _ hwn,renWeakCV_inverse_bound _ hwn hD hA⟩
  intro i
  rw [← hw i]
  exact renWeakCV_inverse_axis _ hne _

/-- A near-axis direction becomes a genuine graph with slopes O(Cη)
in the normalized coordinate frame. -/
theorem renWeakCV_axis_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] (Fin d → ℝ)) (v q : E) (i : Fin d) {C η : ℝ}
    (hC : ‖G‖ ≤ C) (hη : 0 ≤ η) (hq : G q = Pi.single i 1)
    (hv : ‖v-q‖ ≤ η) (hsmall : C*η ≤ 1/2) :
    1/2 ≤ G v i ∧ ∀ j, j≠i → |G v j/G v i| ≤ 2*C*η := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have H : ‖G v-G q‖ ≤ C*η := by
    rw [← map_sub]
    exact (G.le_opNorm _).trans (mul_le_mul hC hv (norm_nonneg _) hC0)
  have H' (j : Fin d) : |G v j-(Pi.single i 1 : Fin d → ℝ) j| ≤ C*η := by
    rw [← hq,← Real.norm_eq_abs]
    exact (norm_le_pi_norm (G v-G q) j).trans H
  have Hi : 1/2 ≤ G v i := by
    have h := H' i
    simp at h
    linarith [(neg_le_of_abs_le h)]
  refine ⟨Hi,?_⟩
  intro j hj
  have HJ := H' j
  simp [Pi.single_apply,hj] at HJ
  rw [abs_div,abs_of_pos (by linarith : 0 < G v i)]
  apply (div_le_iff₀ (by linarith : 0 < G v i)).mpr
  nlinarith [mul_nonneg (mul_nonneg hC0 hη) (show 0 ≤ G v i-1/2 by linarith)]

/-- Actual physical whole-axis tube hit in the normalized graph strip:
width at most twice the inverse chart bound times the original radius. -/
theorem renWeakCV_actual_tube_graph {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (G : E →L[ℝ] (Fin d → ℝ)) (v a x : E) (i : Fin d) {C δ : ℝ}
    (hC : ‖G‖ ≤ C) (hδ : 0 ≤ δ) (hi : 1/2 ≤ G v i)
    (hsl : ∀ j, j≠i → |G v j/G v i| ≤ 1)
    (hx : ‖renPerpendicular v (x-a)‖ ≤ δ) :
    ∀ j, j≠i →
      |(G x j-G a j) - (G v j/G v i)*(G x i-G a i)| ≤ 2*C*δ := by
  intro j hj
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  let r := renPerpendicular v (x-a)
  have Hr : ‖G r‖ ≤ C*δ := (G.le_opNorm r).trans (mul_le_mul hC hx (norm_nonneg _) hC0)
  have Hr' (k : Fin d) : |G r k| ≤ C*δ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (G r) k).trans Hr
  have hr (k : Fin d) : G r k = G x k-G a k-⟪x-a,v⟫*G v k := by
    simp [r,renPerpendicular,map_sub,map_smul]
  have he :
      (G x j-G a j) - (G v j/G v i)*(G x i-G a i) =
        G r j-(G v j/G v i)*G r i := by
    rw [hr,hr]
    field_simp [show G v i ≠ 0 by linarith]
    <;> ring
  rw [he]
  calc
    _ ≤ |G r j| + |(G v j/G v i)*G r i| := by simpa using abs_sub_le (G r j) 0 ((G v j/G v i)*G r i)
    _ = |G r j| + |G v j/G v i| * |G r i| := by rw [abs_mul]
    _ ≤ C*δ + 1*(C*δ) := add_le_add (Hr' _) (mul_le_mul (hsl j hj) (Hr' _) (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end
end Falconer
