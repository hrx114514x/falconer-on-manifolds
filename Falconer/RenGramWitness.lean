import Mathlib

/-! Quantitative Gram volume of a finite tuple, expressed using the exact
Gram-Schmidt residuals. This works also for rank-deficient tuples and
does not assume the ambient dimension equals the tuple length. -/
open Set Submodule Matrix
open scoped BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def renGram (v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ⟪v i,v j⟫_ℝ

def renGramTri (v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else if i < j then
    ⟪gramSchmidt ℝ v i,v j⟫_ℝ / ‖gramSchmidt ℝ v i‖^2 else 0

theorem renGramTri_expansion (v : Fin n → E) (j : Fin n) :
    v j = ∑ i, renGramTri v i j • gramSchmidt ℝ v i := by
  classical
  have he (i : Fin n) : renGramTri v i j • gramSchmidt ℝ v i =
      (if j = i then gramSchmidt ℝ v j else 0) +
      (if i < j then (⟪gramSchmidt ℝ v i,v j⟫_ℝ / ‖gramSchmidt ℝ v i‖^2) • gramSchmidt ℝ v i else 0) := by
    by_cases hij : i = j
    · subst i
      simp [renGramTri]
    · simp [renGramTri,hij,Ne.symm hij]
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _),← Finset.sum_filter]
  have hff : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by ext i; simp
  rw [hff]
  simpa using gramSchmidt_def'' ℝ v j

theorem renGram_linear_combo (v : Fin n → E) (C : Matrix (Fin n) (Fin n) ℝ) :
    renGram (fun j => ∑ i, C i j • v i) = C.transpose * renGram v * C := by
  ext i j
  simp only [renGram,Matrix.mul_apply,Matrix.transpose_apply,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem renGramTri_det (v : Fin n → E) : (renGramTri v).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [renGramTri]
  · intro i j hij
    simp only [id_eq] at hij
    simp [renGramTri,hij.ne',not_lt.mpr hij.le]

theorem renGram_orthogonal_diag {v : Fin n → E}
    (h : Pairwise fun i j => ⟪v i,v j⟫_ℝ = 0) :
    renGram v = Matrix.diagonal (fun i => ‖v i‖^2) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [renGram,real_inner_self_eq_norm_sq]
  · simp [renGram,Matrix.diagonal_apply_ne _ hij,h hij]

theorem renGram_det_residuals (v : Fin n → E) :
    (renGram v).det = ∏ i, ‖gramSchmidt ℝ v i‖^2 := by
  have he : v = fun j => ∑ i, renGramTri v i j • gramSchmidt ℝ v i :=
    funext (renGramTri_expansion v)
  rw [show renGram v = renGram (fun j => ∑ i, renGramTri v i j • gramSchmidt ℝ v i) by rw [← he],
      renGram_linear_combo,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,renGramTri_det,
      renGram_orthogonal_diag (gramSchmidt_pairwise_orthogonal ℝ v),Matrix.det_diagonal,one_mul,mul_one]

theorem renGram_residual_lower (v : Fin n → E) (r : ℝ)
    (h : ∀ i, ∀ u ∈ Submodule.span ℝ (v '' Set.Iio i), r ≤ ‖v i-u‖) (i : Fin n) :
    r ≤ ‖gramSchmidt ℝ v i‖ := by
  rw [gramSchmidt_def]
  apply h
  rw [← span_gramSchmidt_Iio ℝ v i]
  apply Submodule.sum_mem
  intro j hj
  rw [Submodule.orthogonalProjection_singleton]
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hj))

theorem renGram_det_lower (v : Fin n → E) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, ∀ u ∈ Submodule.span ℝ (v '' Set.Iio i), r ≤ ‖v i-u‖) :
    r^(2*n) ≤ (renGram v).det := by
  rw [renGram_det_residuals,pow_mul]
  have H := Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin n => r^2)
    (g:=fun i : Fin n => ‖gramSchmidt ℝ v i‖^2)
    (fun _ _ => sq_nonneg _) (fun i _ => pow_le_pow_left₀ hr (renGram_residual_lower v r h i) 2)
  simpa [pow_mul, mul_comm] using H


def renUnit (v : E) : E := ‖v‖⁻¹ • v

theorem renUnit_norm {v : E} (hv : v ≠ 0) : ‖renUnit v‖ = 1 := by
  rw [renUnit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem renUnit_span (v : Fin n → E) (S : Set (Fin n)) (hv : ∀ i, v i ≠ 0) :
    Submodule.span ℝ ((renUnit ∘ v) '' S) = Submodule.span ℝ (v '' S) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply Submodule.smul_mem
    exact subset_span (mem_image_of_mem _ hi)
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hnorm : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr (hv i)
    have he : v i = ‖v i‖ • renUnit (v i) := by
      rw [renUnit,smul_smul,mul_inv_cancel₀ hnorm,one_smul]
    rw [he]
    apply Submodule.smul_mem
    exact subset_span (mem_image_of_mem _ hi)

theorem renGram_unit_lower (v : Fin n → E) (r B : ℝ) (hr : 0 < r) (hB : 0 < B)
    (hsize : ∀ i, ‖v i‖ ≤ B)
    (h : ∀ i, ∀ u ∈ Submodule.span ℝ (v '' Set.Iio i), r ≤ ‖v i-u‖) :
    (r/B)^(2*n) ≤ (renGram (renUnit ∘ v)).det := by
  have hv (i : Fin n) : v i ≠ 0 := by
    have H := h i 0 (Submodule.zero_mem _)
    simp only [sub_zero] at H
    exact norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le H))
  apply renGram_det_lower _ _ (div_nonneg hr.le hB.le)
  intro i u hu
  rw [renUnit_span v _ hv] at hu
  have hH := h i (‖v i‖ • u) (Submodule.smul_mem _ _ hu)
  have hnorm : 0 < ‖v i‖ := norm_pos_iff.mpr (hv i)
  have he : ‖v i‖ • ((renUnit ∘ v) i-u) = v i-‖v i‖ • u := by
    rw [smul_sub, Function.comp_apply,renUnit,smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hnorm] at hH
  apply (div_le_iff₀ hB).mpr
  exact hH.trans (by
    calc
      _ ≤ B * ‖(renUnit ∘ v) i-u‖ := mul_le_mul_of_nonneg_right (hsize i) (norm_nonneg _)
      _ = _ := mul_comm _ _)

/-- Reversing any of the oriented axes leaves the squared wedge volume
unchanged. The formula works even when a vector is zero. -/
theorem renGram_det_signed (v : Fin n → E) (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (renGram (fun i => s i • v i)).det = (renGram v).det := by
  have he (j : Fin n) : (∑ i, (Matrix.diagonal s) i j • v i) = s j • v j := by
    simp [Matrix.diagonal_apply,ite_smul,Finset.sum_ite_eq']
  rw [show (fun i => s i • v i) = (fun j => ∑ i, (Matrix.diagonal s) i j • v i) from
    funext fun j => (he j).symm,renGram_linear_combo, Matrix.det_mul,Matrix.det_mul, Matrix.det_transpose,Matrix.det_diagonal]
  have hsq : (∏ i, s i)*(∏ i, s i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rcases hs i with h | h <;> rw [h] <;> norm_num
  calc
    _ = (∏ i,s i)*(∏ i,s i)*(renGram v).det := by ring
    _ = _ := by rw [hsq,one_mul]



/-- Telescoping a real product whose factors have absolute value at most
one charges the perturbation once for every factor. -/
theorem renGram_prod_difference {I : Type*} (S : Finset I) (a b : I → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ i ∈ S, |a i| ≤ 1) (hb : ∀ i ∈ S, |b i| ≤ 1)
    (h : ∀ i ∈ S, |a i-b i| ≤ ε) :
    |(∏ i ∈ S,a i)-(∏ i ∈ S,b i)| ≤ (S.card:ℝ)*ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_not_mem hi, Nat.cast_add,Nat.cast_one]
    have hpa : |∏ j ∈ S,a j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hS := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj)) (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have he : a i*(∏ j ∈ S,a j)-b i*(∏ j ∈ S,b j) =
        (a i-b i)*(∏ j ∈ S,a j)+b i*((∏ j ∈ S,a j)-(∏ j ∈ S,b j)) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    calc
      _ ≤ ε * 1 + 1*((S.card:ℝ)*ε) := by
        gcongr
        · exact h i (Finset.mem_insert_self _ _)
        · exact hb i (Finset.mem_insert_self _ _)
      _ = _ := by ring

/-- Explicit determinant stability for bounded matrix entries.
The constant is factorial in the fixed tuple length only, with no
dependence on scale, ambient volume or degree. -/
theorem renGram_det_matrix_difference (A B : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (ha : ∀ i j, |A i j| ≤ 1)
    (hb : ∀ i j, |B i j| ≤ 1) (h : ∀ i j, |A i j-B i j| ≤ ε) :
    |A.det-B.det| ≤ (n.factorial:ℝ)*(n:ℝ)*ε := by
  rw [Matrix.det_apply',Matrix.det_apply',← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), (n:ℝ)*ε := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← mul_sub,abs_mul]
      have hs : |((Equiv.Perm.sign σ : ℤˣ):ℤ).cast| = (1:ℝ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> rw [he] <;> norm_num
      rw [hs,one_mul]
      have ht := renGram_prod_difference Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
        ε hε (fun i _ => ha _ _) (fun i _ => hb _ _) (fun i _ => h _ _)
      simpa using ht
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul,mul_assoc]

/-- The difference of two unit-vector Gram entries is at most twice
the maximum vector error. This also permits vectors of norm ≤1. -/
theorem renGram_entry_difference (v w : Fin n → E) (η : ℝ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (herr : ∀ i, ‖v i-w i‖ ≤ η) (i j : Fin n) :
    |renGram v i j-renGram w i j| ≤ 2*η := by
  unfold renGram
  have he : ⟪v i,v j⟫_ℝ - ⟪w i,w j⟫_ℝ =
      ⟪v i-w i,v j⟫_ℝ+⟪w i,v j-w j⟫_ℝ := by
    simp only [inner_sub_left,inner_sub_right]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  calc
    _ ≤ ‖v i-w i‖*‖v j‖+‖w i‖*‖v j-w j‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ η*1+1*η := add_le_add
      (mul_le_mul (herr i) (hv j) (norm_nonneg _) ((norm_nonneg _).trans (herr i)))
      (mul_le_mul (hw i) (herr j) (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem renGram_det_unit_difference (v w : Fin n → E) (η : ℝ) (hη : 0 ≤ η)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (herr : ∀ i, ‖v i-w i‖ ≤ η) :
    |(renGram v).det-(renGram w).det| ≤ (n.factorial:ℝ)*(n:ℝ)*(2*η) := by
  apply renGram_det_matrix_difference _ _ _ (by positivity) _ _ (renGram_entry_difference _ _ _ hv hw herr)
  · intro i j
    apply (abs_real_inner_le_norm (v i) (v j)).trans
    exact (mul_le_mul (hv i) (hv j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro i j
    apply (abs_real_inner_le_norm (w i) (w j)).trans
    exact (mul_le_mul (hw i) (hw j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- True normalized Gram determinant remains quantitatively positive
under a small perturbation. A squared-volume bound costs a stronger
but fixed power of the scale than the unsquared wedge Lipschitz bound. -/
theorem renGram_unit_stable_lower (v w : Fin n → E) (r B η : ℝ)
    (hr : 0 < r) (hB : 0 < B) (hη : 0 ≤ η)
    (hsize : ∀ i, ‖v i‖ ≤ B)
    (hav : ∀ i, ∀ u ∈ Submodule.span ℝ (v '' Set.Iio i), r ≤ ‖v i-u‖)
    (hw : ∀ i, ‖w i‖ ≤ 1) (herr : ∀ i, ‖renUnit (v i)-w i‖ ≤ η)
    (hsmall : (n.factorial:ℝ)*(n:ℝ)*(2*η) ≤ (r/B)^(2*n)/2) :
    (r/B)^(2*n)/2 ≤ (renGram w).det := by
  have hv (i : Fin n) : v i ≠ 0 := by
    have H := hav i 0 (Submodule.zero_mem _)
    simp only [sub_zero] at H
    exact norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le H))
  have hl := renGram_unit_lower v r B hr hB hsize hav
  have he := renGram_det_unit_difference (renUnit ∘ v) w η hη
    (fun i => by rw [Function.comp_apply,renUnit_norm (hv i)]) hw herr
  have he' := (le_abs_self _).trans (he.trans hsmall)
  linarith



section Greedy
variable [FiniteDimensional ℝ E]

theorem renSpan_range_finrank_le {m : ℕ} (v : Fin m → E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ m := by
  classical
  letI : Fintype (Set.range v) := Fintype.ofFinite _
  have h := finrank_span_le_card (R:=ℝ) (Set.range v)
  rw [Set.toFinset_card] at h
  have hs : Function.Surjective (fun i : Fin m => ⟨v i, Set.mem_range_self i⟩ : Fin m → Set.range v) := by
    rintro ⟨x,i,rfl⟩
    exact ⟨i,rfl⟩
  exact h.trans (by simpa using Fintype.card_le_of_surjective _ hs)

/-- Greedy witness extraction from one finite bush. The finite avoidance
premise concerns affine neighborhoods of the original base point p₀
translated by every submodule of rank < n. At each step the chosen
point is outside the actual span of the earlier differences. -/
theorem renGreedy_bush (S : Finset E) (p₀ : E) (r : ℝ) (n : ℕ)
    (h : ∀ V : Submodule ℝ E, Module.finrank ℝ V < n →
      letI := Classical.propDecidable
      (S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r)).card < S.card) :
    ∃ p : Fin n → E, (∀ i, p i ∈ S) ∧
      ∀ i, ∀ u ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio i),
        r ≤ ‖p i-p₀-u‖ := by
  classical
  have hmain : ∀ m ≤ n, ∃ p : Fin m → E, (∀ i, p i ∈ S) ∧
      ∀ i, ∀ u ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio i), r ≤ ‖p i-p₀-u‖ := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨p,hp,hspan⟩ := ih (Nat.le_of_succ_le hm)
      let V := Submodule.span ℝ (Set.range (fun j => p j-p₀))
      have hV : Module.finrank ℝ V < n :=
        (renSpan_range_finrank_le (fun j => p j-p₀)).trans_lt (by omega)
      have hbad := h V hV
      let Bad := S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r)
      change Bad.card < S.card at hbad
      have hproper : Bad ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _,fun he => by rw [he] at hbad; exact (lt_irrefl _) hbad⟩
      obtain ⟨x,hx,hxBad⟩ := Finset.exists_of_ssubset hproper
      have havoid : ∀ u ∈ V, r ≤ ‖x-p₀-u‖ := by
        intro u hu
        apply le_of_not_gt
        intro hf
        apply hxBad
        exact Finset.mem_filter.mpr ⟨hx,u,hu,hf⟩
      let P : Fin (m+1) → E := Fin.snoc p x
      refine ⟨P,?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [P] using hx
        · simpa [P] using hp j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro u hu
          rw [show P (Fin.last m) = x by simp [P]]
          apply havoid u
          apply (span_mono ?_) hu
          rintro _ ⟨j,hj,rfl⟩
          refine Fin.lastCases ?_ (fun l => ?_) j hj
          · intro hh
            exact (lt_irrefl _ (show Fin.last m < Fin.last m from hh)).elim
          · intro hh
            exact ⟨l,by simp [P]⟩
        · intro u hu
          rw [show P j.castSucc = p j by simp [P]]
          apply hspan j u
          apply (span_mono ?_) hu
          rintro _ ⟨l,hl,rfl⟩
          refine Fin.lastCases ?_ (fun z => ?_) l hl
          · intro hh
            exact (not_lt_of_ge (Fin.le_last j.castSucc) (show Fin.last m < j.castSucc from hh)).elim
          · intro hh
            exact ⟨z,Fin.castSucc_lt_castSucc_iff.mp hh,by simp [P]⟩
  exact hmain n le_rfl

/-- The selected points are genuinely distinct from each other and
from the base point when the avoided neighborhood has positive width. -/
theorem renGreedy_distinct (p₀ : E) (p : Fin n → E) (r : ℝ) (hr : 0 < r)
    (h : ∀ i, ∀ u ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio i), r ≤ ‖p i-p₀-u‖) :
    (∀ i, p i ≠ p₀) ∧ Function.Injective p := by
  refine ⟨?_,?_⟩
  · intro i hi
    have H := h i 0 (Submodule.zero_mem _)
    simp [hi] at H
    linarith
  · intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · have hu : p i-p₀ ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio j) :=
        subset_span (mem_image_of_mem _ hij)
      have H := h j _ hu
      rw [he,sub_self,norm_zero] at H
      linarith
    · exact hij
    · have hu : p j-p₀ ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio i) :=
        subset_span (mem_image_of_mem _ hij)
      have H := h i _ hu
      rw [he,sub_self,norm_zero] at H
      linarith


/-- Any lower-rank span extends to an exact-rank subspace of the
ambient Hilbert space. Thus a counting premise for exact affine
(k+1)-planes controls every earlier span in the greedy choice. -/
theorem renSpan_extend_rank (V : Submodule ℝ E) (m : ℕ)
    (hV : Module.finrank ℝ V ≤ m) (hm : m ≤ Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, V ≤ W ∧ Module.finrank ℝ W = m := by
  have hmain : ∀ t, Module.finrank ℝ V + t ≤ Module.finrank ℝ E →
      ∃ W : Submodule ℝ E, V ≤ W ∧ Module.finrank ℝ W = Module.finrank ℝ V+t := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact ⟨V,le_rfl,by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨W,hVW,hW⟩ := ih (by omega)
      have htop : W ≠ ⊤ := by
        intro he
        rw [he,finrank_top] at hW
        omega
      obtain ⟨x,hx⟩ : ∃ x : E, x ∉ W := by
        by_contra! hn
        apply htop
        apply top_unique
        intro x hx
        exact hn x
      have hx0 : x ≠ 0 := by
        intro hzero
        exact hx (hzero.symm ▸ Submodule.zero_mem W)
      have hd := Submodule.disjoint_span_singleton_of_not_mem hx
      have hrank := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ x)
      rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx0,hW] at hrank
      exact ⟨W ⊔ ℝ ∙ x,hVW.trans le_sup_left,by omega⟩
  obtain ⟨W,hVW,hW⟩ := hmain (m-Module.finrank ℝ V) (by omega)
  exact ⟨W,hVW,by omega⟩

/-- Greedy extraction with a uniform bound only for exact rank-(n-1)
affine planes through p₀. No stronger lower-rank premise is needed. -/
theorem renGreedy_exact_planes (S : Finset E) (p₀ : E) (r : ℝ) (n : ℕ)
    (hn : 0 < n) (hd : n-1 ≤ Module.finrank ℝ E)
    (h : ∀ V : Submodule ℝ E, Module.finrank ℝ V = n-1 →
      letI := Classical.propDecidable
      (S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r)).card < S.card) :
    ∃ p : Fin n → E, (∀ i, p i ∈ S) ∧
      ∀ i, ∀ u ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio i),
        r ≤ ‖p i-p₀-u‖ := by
  classical
  apply renGreedy_bush S p₀ r n
  intro V hV
  obtain ⟨W,hVW,hW⟩ := renSpan_extend_rank V (n-1) (by omega) hd
  exact (Finset.card_le_card (show
    S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r) ⊆ S.filter (fun p => ∃ u ∈ W, ‖p-p₀-u‖ < r) from by
      intro p hp
      obtain ⟨hp,u,hu,hnear⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp,u,hVW hu,hnear⟩)).trans_lt (h W hW)

/-- Finite bushes supplying plate nonconcentration and a bounded region
therefore yield actual quantitatively nondegenerate unit direction
tuples. All chosen points are from the same bush S. -/
theorem renGreedy_unit_witness (S : Finset E) (p₀ : E) (r B : ℝ) (n : ℕ)
    (hn : 0 < n) (hd : n-1 ≤ Module.finrank ℝ E) (hr : 0 < r) (hB : 0 < B)
    (hsize : ∀ p ∈ S, ‖p-p₀‖ ≤ B)
    (h : ∀ V : Submodule ℝ E, Module.finrank ℝ V = n-1 →
      letI := Classical.propDecidable
      (S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r)).card < S.card) :
    ∃ p : Fin n → E, (∀ i, p i ∈ S) ∧ (∀ i, p i ≠ p₀) ∧ Function.Injective p ∧
      (r/B)^(2*n) ≤ (renGram (fun i => renUnit (p i-p₀))).det ∧
      ∀ (w : Fin n → E) (η : ℝ), 0 ≤ η → (∀ i, ‖w i‖ ≤ 1) →
        (∀ i, ‖renUnit (p i-p₀)-w i‖ ≤ η) →
        (n.factorial:ℝ)*(n:ℝ)*(2*η) ≤ (r/B)^(2*n)/2 →
        (r/B)^(2*n)/2 ≤ (renGram w).det := by
  obtain ⟨p,hp,hav⟩ := renGreedy_exact_planes S p₀ r n hn hd h
  obtain ⟨hne,hinj⟩ := renGreedy_distinct p₀ p r hr hav
  refine ⟨p,hp,hne,hinj,renGram_unit_lower (fun i => p i-p₀) r B hr hB (fun i => hsize _ (hp i)) hav,?_⟩
  intro w η hη hw herr hsmall
  exact renGram_unit_stable_lower (fun i => p i-p₀) w r B η hr hB hη
    (fun i => hsize _ (hp i)) hav hw herr hsmall


end Greedy

end
end Falconer
