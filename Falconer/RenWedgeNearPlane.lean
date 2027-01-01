import Falconer.RenWedgeProjectionFactor

namespace Falconer
noncomputable section
open Classical Set Metric Matrix
open scoped InnerProductSpace
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem renGram_det_zero_of_rank
    (v : Fin n→E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W<n)
    (hv : ∀ i,v i∈W) : (renGram v).det=0 := by
  have hdep : ¬LinearIndependent ℝ v := by
    intro h
    have he := finrank_span_eq_card h
    have hs : Submodule.span ℝ (Set.range v)≤W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hv i)
    have hf := Submodule.finrank_mono hs
    rw [he,Fintype.card_fin] at hf
    omega
  rw [linearIndependent_iff'] at hdep
  push_neg at hdep
  obtain ⟨s,c,hc,i,hi,hci⟩ := hdep
  let a := fun j => if j∈s then c j else 0
  have ha : a≠0 := by
    intro he
    have hh := congrFun he i
    apply hci
    simpa [a,hi] using hh
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨a,ha,?_⟩
  funext j
  have he : ∑ l,a l • v l=0 := by
    simp only [a,ite_smul,zero_smul,←Finset.sum_filter]
    have hs : (Finset.univ.filter (fun l : Fin n=>l∈s))=s := by ext l; simp
    rw [hs]
    exact hc
  calc
    ((renGram v)*ᵥa) j=⟪v j,∑ l,a l • v l⟫_ℝ := by
      simp only [Matrix.mulVec,renGram,dotProduct,inner_sum,real_inner_smul_right]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [he,inner_zero_right]
    _ = (0 : Fin n→ℝ) j := rfl

theorem renGram_uniform_smul (v : Fin n→E) (a : ℝ) :
    (renGram (fun i=>a • v i)).det=(a^2)^n*(renGram v).det := by
  have he : renGram (fun i=>a • v i)=(a^2) • renGram v := by
    ext i j
    simp only [renGram,real_inner_smul_left,real_inner_smul_right,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he,Matrix.det_smul,Fintype.card_fin]

/-- For a bounded actual tuple close to a rank-deficient plane,
the true wedge magnitude is at most a fixed constant times sqrt r.
This weaker square-root power suffices for the positive plate
exponent in the finite projected energy argument. -/
theorem ren_wedge_near_rank_plane
    (v : Fin n→E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W<n)
    (R r : ℝ) (hR : 1≤R) (hr : 0≤r)
    (hv : ∀ i,‖v i‖≤R)
    (hnear : ∀ i,‖Wᗮ.orthogonalProjection (v i)‖≤r) :
    renWedgeMagnitude v≤Real.sqrt ((R^2)^n*((n.factorial:ℝ)*n*(2*r/R))) := by
  let v' := fun i=>R⁻¹ • v i
  let w' := fun i=>R⁻¹ • (W.orthogonalProjection (v i):E)
  have hR0 : 0<R := by linarith
  have hv' (i : Fin n) : ‖v' i‖≤1 := by
    dsimp [v']
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR0,←div_eq_inv_mul]
    exact (div_le_one hR0).mpr (hv i)
  have hw' (i : Fin n) : ‖w' i‖≤1 := by
    have hh := (W.orthogonalProjection.le_opNorm (v i)).trans
      (by simpa using mul_le_mul_of_nonneg_right W.orthogonalProjection_norm_le (norm_nonneg (v i)))
    dsimp [w']
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR0,←div_eq_inv_mul]
    exact (div_le_one hR0).mpr (hh.trans (hv i))
  have he (i : Fin n) : ‖v' i-w' i‖≤r/R := by
    dsimp [v',w']
    rw [←smul_sub,←W.orthogonalProjection_orthogonal_val,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR0,←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hnear i) hR0.le
  have hz := renGram_det_zero_of_rank w' W hW (fun i=>W.smul_mem _ (W.orthogonalProjection (v i)).property)
  have hb := renGram_det_unit_difference v' w' (r/R) (by positivity) hv' hw' he
  rw [hz,sub_zero] at hb
  have hbound := (le_abs_self _).trans hb
  have hscale : v=fun i=>R • v' i := by funext i; dsimp [v']; rw [smul_smul,mul_inv_cancel₀ hR0.ne',one_smul]
  have hdet : (renGram v).det≤(R^2)^n*((n.factorial:ℝ)*n*(2*r/R)) := by
    rw [hscale,renGram_uniform_smul]
    exact mul_le_mul_of_nonneg_left (hbound.trans_eq (by ring)) (by positivity)
  exact Real.sqrt_le_sqrt hdet

end
end Falconer
