import Falconer.RenContractionPlaneBand

namespace Falconer
noncomputable section
open Classical Set Metric Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- An affine rank-(k+1) band intersected by a fixed level of a
contractive linear functional lies in an affine rank-k band as
soon as its direction subspace has one uniformly transverse
vector. This is the actual plate slicing geometry in Ren §3.6. -/
theorem ren_transverse_plane_slice
    (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    (W : Submodule ℝ E) (k : ℕ) (hW : Module.finrank ℝ W=k+1)
    (hk : k ≤ Module.finrank ℝ E)
    (w : E) (hw : w∈W) (hw1 : ‖w‖ ≤ 1) (a : ℝ) (ha : 0<a) (haw : a ≤ |l w|)
    (c : E) (y : ℝ) :
    ∃ V : Submodule ℝ E,∃ c' : E, Module.finrank ℝ V=k ∧ l c'=y ∧
      ∀ x : E,∀ ρ ≥ 0,l x=y  →  ‖Wᗮ.orthogonalProjection (x-c)‖ ≤ ρ  →
        ‖Vᗮ.orthogonalProjection (x-c')‖ ≤ (1+1/a)*ρ := by
  let V₀ := W ⊓ LinearMap.ker l.toLinearMap
  have hwl : l w≠0 := by intro he; rw [he,abs_zero] at haw; linarith
  have hlt : V₀<W := lt_of_le_of_ne inf_le_left (by
    intro he
    have hh : w∈V₀ := he.symm ▸ hw
    change w∈W ⊓ LinearMap.ker l.toLinearMap at hh
    exact hwl (LinearMap.mem_ker.mp hh.2))
  have hrank : Module.finrank ℝ V₀ ≤ k := by
    have hh := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  obtain ⟨V,hV₀,hV⟩ := renSpan_extend_rank V₀ k hrank hk
  let c' := c+((y-l c)/(l w)) • w
  have hc' : l c'=y := by dsimp [c']; rw [map_add,map_smul,smul_eq_mul]; field_simp [hwl] <;> ring
  refine ⟨V,c',hV,hc',?_⟩
  intro x ρ hρ hx hxρ
  let p : E := W.orthogonalProjection (x-c)
  let e := x-c-p
  let z := p-(l p/l w) • w
  have hp : p∈W := (W.orthogonalProjection (x-c)).property
  have hz : z∈V := hV₀ ⟨W.sub_mem hp (W.smul_mem _ hw),by
    change l z=0
    dsimp [z]
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hwl,sub_self]⟩
  have he : ‖e‖ ≤ ρ := by
    dsimp [e,p]
    rw [←W.orthogonalProjection_orthogonal_val,Submodule.norm_coe]
    exact hxρ
  have hel : |l e| ≤ ρ := by
    have h := (l.le_opNorm e).trans (by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg e))
    exact (by simpa [Real.norm_eq_abs] using h : |l e| ≤ ‖e‖).trans he
  have hscalar : |l e/l w| ≤ ρ/a := by
    rw [abs_div]
    exact (div_le_div_of_nonneg_right hel (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hρ ha haw)
  have hlin : l e=y-l c-l p := by dsimp only [e]; rw [map_sub,map_sub,hx]
  have hre : x-c'-z=e-(l e/l w) • w := by
    rw [hlin]
    dsimp [c',z,e]
    rw [show (y-l c-l p)/l w=(y-l c)/l w-l p/l w by ring,sub_smul]
    abel
  have hnorm : ‖x-c'-z‖ ≤ (1+1/a)*ρ := by
    rw [hre]
    have hh := norm_sub_le e ((l e/l w) • w)
    rw [norm_smul,Real.norm_eq_abs] at hh
    apply hh.trans
    have hprod := mul_le_mul hscalar hw1 (norm_nonneg w) (by positivity : 0 ≤ ρ/a)
    rw [mul_one] at hprod
    rw [show (1+1/a)*ρ=ρ+ρ/a by ring]
    exact add_le_add he hprod
  have hzero : Vᗮ.orthogonalProjection z=0 :=
    Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero (V.le_orthogonal_orthogonal hz)
  have hh : Vᗮ.orthogonalProjection (x-c'-z)=Vᗮ.orthogonalProjection (x-c') := by rw [map_sub,hzero,sub_zero]
  rw [←hh]
  exact ((Vᗮ.orthogonalProjection.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_right Vᗮ.orthogonalProjection_norm_le (norm_nonneg (x-c'-z)))).trans hnorm

end
end Falconer
