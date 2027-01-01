import Falconer.RenGramVolume
import Falconer.RenKakeyaPairGeometry

namespace Falconer
noncomputable section
open Classical Set Matrix Submodule
open scoped InnerProductSpace BigOperators
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact determinant invariance under subtracting any original
vector combination from the first member of the Gram tuple. -/
theorem renGram_cons_sub_combo (u : E) (v : Fin n → E) (c : Fin n → ℝ) :
    (renGram (Fin.cons (u-∑ i,c i • v i) v)).det=(renGram (Fin.cons u v)).det := by
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j=>
    Fin.cases (Fin.cases 1 (fun k=> -c k) i) (fun j' => if i=j'.succ then 1 else 0) j
  have hC : C.det=1 := by
    rw [Matrix.det_of_lowerTriangular]
    · apply Finset.prod_eq_one
      intro i hi
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [C]
      · simp [C]
    · intro i j hij
      change i<j at hij
      revert hij
      refine Fin.cases ?_ (fun j' =>?_) j
      · intro hij
        have h : i<0 := hij
        exact (Fin.not_lt_zero i h).elim
      · intro hij
        change (if i=j'.succ then 1 else 0)=0
        have h : i≠j'.succ := by
          intro he
          exact hij.ne he
        simp [h]
  have he : Fin.cons (u-∑ i,c i • v i) v =
      fun j=>∑ i,C i j • ((Fin.cons u v : Fin (n+1) → E) i) := by
    funext j
    refine Fin.cases ?_ (fun j'=>?_) j
    · rw [Fin.sum_univ_succ]
      simp [C,Finset.sum_neg_distrib,sub_eq_add_neg]
    · simp only [C,Fin.cases_succ,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.cons_succ]
  rw [he,renGram_linear_combo,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hC,one_mul,mul_one]

/-- A Gram tuple with a first vector orthogonal to every other
member has an exact product determinant. -/
theorem renGram_cons_orthogonal (u : E) (v : Fin n → E)
    (h : ∀ i,⟪u,v i⟫_ℝ=0) :
    (renGram (Fin.cons u v)).det=‖u‖^2*(renGram v).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have h0 : (renGram (Fin.cons u v) 0 0)=‖u‖^2 := by
    change ⟪u,u⟫_ℝ=‖u‖^2
    exact real_inner_self_eq_norm_sq _
  have hM : (renGram (Fin.cons u v)).submatrix Fin.succ (Fin.succAbove 0)=renGram v := by
    ext i j
    simp [renGram]
  rw [h0,hM]
  simp [renGram,h]

/-- Exact determinant invariance under subtracting independent
multiples of the first member from every other member. -/
theorem renGram_cons_sub_first (u : E) (v : Fin n → E) (c : Fin n → ℝ) :
    (renGram (Fin.cons u (fun i=>v i-c i • u))).det=(renGram (Fin.cons u v)).det := by
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j=>
    Fin.cases (if i=0 then 1 else 0) (fun j' => Fin.cases (-c j') (fun i' => if i'=j' then 1 else 0) i) j
  have hC : C.det=1 := by
    rw [Matrix.det_of_upperTriangular]
    · apply Finset.prod_eq_one
      intro i hi
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [C]
      · simp [C]
    · intro i j hij
      change j < i at hij
      revert hij
      refine Fin.cases ?_ (fun i' =>?_) i
      · intro hij
        exact (Fin.not_lt_zero j hij).elim
      · refine Fin.cases ?_ (fun j'=>?_) j
        · intro hj
          simp [C]
        · intro hj
          change (if i'=j' then 1 else 0)=0
          have h : i'≠j' := by
            intro he
            subst j'
            exact lt_irrefl _ hj
          simp [h]
  have he : Fin.cons u (fun i=>v i-c i • u) =
      fun j=>∑ i,C i j • ((Fin.cons u v : Fin (n+1) → E) i) := by
    funext j
    refine Fin.cases ?_ (fun j'=>?_) j
    · simp only [C,Fin.cases_zero,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Fin.cons_zero]
    · rw [Fin.sum_univ_succ]
      simp [C,Finset.sum_ite_eq',sub_eq_add_neg,add_comm]
  rw [he,renGram_linear_combo,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hC,one_mul,mul_one]

/-- Exact Gram determinant factor when adjoining any vector:
the factor is its normal projection onto the complement of the
true span of the original tuple. No independence assumption. -/
theorem renGram_cons_span_normal (u : E) (v : Fin n → E) :
    let W := Submodule.span ℝ (Set.range v)
    (renGram (Fin.cons u v)).det=
      ‖Wᗮ.orthogonalProjection u‖^2*(renGram v).det := by
  let W := Submodule.span ℝ (Set.range v)
  let w : E := (Wᗮ.orthogonalProjection u:E)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℝ)).mp (W.orthogonalProjection u).property
  have hw : u-∑ i,c i • v i=w := by
    rw [hc,←W.orthogonalProjection_orthogonal_val u]
  have horth (i : Fin n) : ⟪w,v i⟫_ℝ=0 := by
    have hW : v i∈W := Submodule.subset_span (Set.mem_range_self i)
    have hw' : w∈Wᗮ := (Wᗮ.orthogonalProjection u).property
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal W w).mp hw' _ hW
  calc
    _ = (renGram (Fin.cons (u-∑ i,c i • v i) v)).det := (renGram_cons_sub_combo u v c).symm
    _ = _ := by rw [hw,renGram_cons_orthogonal w v horth]; rfl

/-- The exact projected wedge equals original wedge times sine of
the projection direction to the original tuple's true span.
This is the geometric identity in Ren Proposition 4.3. -/
theorem ren_wedge_projection_factor (u : E) (v : Fin n → E) (hu : ‖u‖=1) :
    let W := Submodule.span ℝ (Set.range v)
    renWedgeMagnitude (fun i=>renPerpendicular u (v i))=
      renWedgeMagnitude v * ‖Wᗮ.orthogonalProjection u‖ := by
  let W := Submodule.span ℝ (Set.range v)
  have he := renGram_cons_sub_first u v (fun i=>⟪v i,u⟫_ℝ)
  change (renGram (Fin.cons u (fun i=>renPerpendicular u (v i)))).det=(renGram (Fin.cons u v)).det at he
  rw [renGram_cons_orthogonal u _ (fun i=>by rw [real_inner_comm]; exact renPerpendicular_unit_inner_zero u (v i) hu),hu,one_pow,one_mul] at he
  rw [renGram_cons_span_normal u v] at he
  unfold renWedgeMagnitude
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_comm]

end
end Falconer
