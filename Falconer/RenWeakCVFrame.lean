import Falconer.RenBasisGeom
import Falconer.RenGramWitness

namespace Falconer
noncomputable section
open Set Matrix
open scoped BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 2000000
variable {d : ℕ}

/-- Leibniz and cofactor estimates, with explicit dimension-only constants. -/
theorem renWeakCV_matrix_det_bound (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (d.factorial:ℝ) := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin d), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      have hs : |((Equiv.Perm.sign σ : ℤˣ):ℤ).cast| = (1:ℝ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> rw [he] <;> norm_num
      rw [hs,one_mul]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hA _ _)
    _ = _ := by simp [Fintype.card_perm]

theorem renWeakCV_adjugate_bound (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (i j : Fin d) :
    |A.adjugate i j| ≤ (d.factorial:ℝ) := by
  rw [Matrix.adjugate_apply]
  apply renWeakCV_matrix_det_bound
  intro k l
  by_cases h : k=j
  · subst k
    rw [Matrix.updateRow_self]
    by_cases e : l=i <;> simp [Pi.single_apply,e]
  · rw [Matrix.updateRow_ne h]
    exact hA _ _

theorem renWeakCV_inverse_entry (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) {D : ℝ} (hD : 0 < D)
    (hdet : D ≤ |A.det|) (i j : Fin d) :
    |A⁻¹ i j| ≤ (d.factorial:ℝ)/D := by
  have hne : A.det ≠ 0 := abs_pos.mp (hD.trans_le hdet)
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul,abs_inv]
  calc
    _ ≤ D⁻¹ * (d.factorial:ℝ) :=
      mul_le_mul (inv_le_inv₀ (hD.trans_le hdet) hD |>.mpr hdet)
        (renWeakCV_adjugate_bound A hA i j) (abs_nonneg _) (by positivity)
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]

theorem renWeakCV_gram_independent {m : ℕ} (v : Fin m → E)
    (h : (renGram v).det ≠ 0) : LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have haz : (renGram v).mulVec a = 0 := by
    funext j
    change ∑ k, renGram v j k * a k = 0
    have he : ⟪v j,∑ k, a k • v k⟫ = 0 := by rw [ha,inner_zero_right]
    simp only [inner_sum,real_inner_smul_right] at he
    unfold renGram
    simpa only [mul_comm] using he
  have hh := congrArg (fun z => ((renGram v)⁻¹).mulVec z) haz
  dsimp at hh
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact congrFun hh i

/-- Complete a transverse m-frame using an orthonormal basis of its
actual orthogonal complement. The completed squared volume is unchanged. -/
theorem renWeakCV_complete_frame {m l : ℕ} (v : Fin m → E)
    (hd : Module.finrank ℝ E=m+l) (hv : ∀ i, ‖v i‖=1)
    (h : (renGram v).det ≠ 0) :
    ∃ w : Fin (m+l) → E, (∀ i, w (Fin.castAdd l i)=v i) ∧
      (∀ i, ‖w i‖=1) ∧ (renGram w).det=(renGram v).det := by
  let W := Submodule.span ℝ (Set.range v)
  have hW : Module.finrank ℝ W=m := by
    simp [W,finrank_span_eq_card (renWeakCV_gram_independent v h)]
  have hO : Module.finrank ℝ Wᗮ=l := by
    have H := W.finrank_add_finrank_orthogonal
    omega
  let b : OrthonormalBasis (Fin l) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hO)
  let w : Fin (m+l) → E := fun i => Sum.elim v (fun j => (b j:E)) (finSumFinEquiv.symm i)
  refine ⟨w,fun i => by simp [w],?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j|j
    · simp [w,hv]
    · simp only [w,Equiv.symm_apply_apply,Sum.elim_inr]
      exact b.orthonormal.norm_eq_one j
  · have hblock : (renGram w).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (renGram v) 0 0 (1 : Matrix (Fin l) (Fin l) ℝ) := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · simp [w,renGram]
      · have ho : ⟪v i,(b j:E)⟫=0 :=
          (Submodule.mem_orthogonal _ _).mp (b j).property _ (Submodule.subset_span (Set.mem_range_self i))
        simpa [w,renGram] using ho
      · have ho : ⟪v j,(b i:E)⟫=0 :=
          (Submodule.mem_orthogonal _ _).mp (b i).property _ (Submodule.subset_span (Set.mem_range_self j))
        simpa [w,renGram,real_inner_comm] using ho
      · change ⟪w (finSumFinEquiv (.inr i)),w (finSumFinEquiv (.inr j))⟫ = _
        simp [w,← Submodule.coe_inner,(orthonormal_iff_ite.mp b.orthonormal),Matrix.one_apply]
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (renGram w),hblock,
      Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

end
end Falconer
