import Falconer.RenSliceRatios
import Falconer.RenSliceTransfer

namespace Falconer
noncomputable section
open Classical Finset Set Metric
open scoped Pointwise
variable {d : ℕ}

/-- Canonical physical lower corners of actual occupied endpoint
cells, embedded in the Euclidean coordinate model of the slicing
arithmetic. -/
def renEndpointCorners (δ : ℝ) (A : Finset (Fin d→ℤ)) : Set (RenScalarSpace d) :=
  (fun z : Fin d→ℤ=>renBSGToEuc (fun i=>δ*(z i:ℝ))) '' (A:Set (Fin d→ℤ))

theorem renEndpointCorner_addr (δ : ℝ) (hδ : 0<δ) (z : Fin d→ℤ) :
    renBSGAddr δ (fun i=> (renBSGToEuc (fun i=>δ*(z i:ℝ))) i)=z := by
  funext i
  change ⌊δ*(z i:ℝ)/δ⌋=z i
  rw [show δ*(z i:ℝ)/δ=(z i:ℝ) by field_simp,Int.floor_intCast]

theorem renEndpointCorners_address (δ : ℝ) (hδ : 0<δ) (A : Finset (Fin d→ℤ)) :
    ∀ a,a∈A ↔ ∃ x∈renEndpointCorners δ A,renBSGAddr δ (fun i=>x i)=a := by
  intro a
  constructor
  · intro ha
    exact ⟨renBSGToEuc (fun i=>δ*(a i:ℝ)),⟨a,ha,rfl⟩,renEndpointCorner_addr δ hδ a⟩
  · rintro ⟨x,⟨z,hz,rfl⟩,he⟩
    rw [renEndpointCorner_addr δ hδ] at he
    exact he ▸ hz

theorem renEndpointCorners_bounded (δ : ℝ) (A : Finset (Fin d→ℤ)) :
    renSliceBounded (renEndpointCorners δ A) := by
  refine ⟨∑ z∈A,∑ i:Fin d,|δ*(z i:ℝ)|,?_⟩
  rintro x ⟨z,hz,rfl⟩ i
  change |δ*(z i:ℝ)|≤_
  exact (Finset.single_le_sum (f:=fun i=>|δ*(z i:ℝ)|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f:=fun z=>∑ i:Fin d,|δ*(z i:ℝ)|) (fun z _=>Finset.sum_nonneg fun j _=>abs_nonneg _) hz)

theorem renEndpointCorners_compare (δ : ℝ) (hδ : 0<δ) (A : Finset (Fin d→ℤ)) :
    renBSGBallNum δ (renEndpointCorners δ A)≤A.card*(d+1)^d ∧
    A.card≤renBSGBallNum δ (renEndpointCorners δ A)*3^d :=
  renBSG_euc_ball_num_compare hδ _ A (renEndpointCorners_address δ hδ A)

theorem renEndpointCorners_subset (δ : ℝ) {A B : Finset (Fin d→ℤ)} (h : A⊆B) :
    renEndpointCorners δ A⊆renEndpointCorners δ B := by
  rintro x ⟨z,hz,rfl⟩
  exact ⟨z,h hz,rfl⟩

theorem renEndpointCorners_near_zero (δ : ℝ) {A B : Finset (Fin d→ℤ)} (h : B⊆A) :
    renSliceNear δ 0 (renEndpointCorners δ A) (renEndpointCorners δ B) := by
  intro z hz
  exact ⟨z,renEndpointCorners_subset δ h hz,fun i=>by simp⟩

/-- Exact conversion from actual finite scaled endpoint address sums
to Euclidean closed-ball covering numbers (with no fictitious
representative set). -/
theorem renEndpointCorners_scaled_sum_compare (δ l m : ℝ) (hδ : 0<δ)
    (A B : Finset (Fin d→ℤ)) :
    let S := (A.product B).image fun p=>renBSGAddr δ (fun i=>l*(δ*(p.1 i:ℝ))+m*(δ*(p.2 i:ℝ)))
    renBSGBallNum δ (l • renEndpointCorners δ A + m • renEndpointCorners δ B)≤S.card*(d+1)^d := by
  dsimp only
  let S := (A.product B).image fun p=>renBSGAddr δ (fun i=>l*(δ*(p.1 i:ℝ))+m*(δ*(p.2 i:ℝ)))
  have hS : ∀ a,a∈S ↔ ∃ x∈l • renEndpointCorners δ A + m • renEndpointCorners δ B,
      renBSGAddr δ (fun i=>x i)=a := by
    intro a
    constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hpA,hpB⟩ := Finset.mem_product.mp hp
      let x := renBSGToEuc (fun i=>δ*(p.1 i:ℝ))
      let y := renBSGToEuc (fun i=>δ*(p.2 i:ℝ))
      exact ⟨l • x+m • y,Set.add_mem_add (Set.smul_mem_smul_set ⟨_,hpA,rfl⟩) (Set.smul_mem_smul_set ⟨_,hpB,rfl⟩),rfl⟩
    · rintro ⟨_,⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,_,⟨_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩
  exact (renBSG_euc_ball_num_compare hδ _ S hS).1

theorem renEndpointCorners_ratio_sum_upper (δ l : ℝ) (hδ : 0<δ) (hl : l≠0) (H : ℕ)
    (hH : |l⁻¹|≤H) (A B : Finset (Fin d→ℤ)) :
    let S := (A.product B).image fun p=>renBSGAddr δ (fun i=>l*(δ*(p.1 i:ℝ))+(1-l)*(δ*(p.2 i:ℝ)))
    (renBSGBallNum δ (renEndpointCorners δ A + ((1-l)/l) • renEndpointCorners δ B):ℝ)≤
      renSliceDilationCost d H*S.card*((d:ℝ)+1)^d := by
  dsimp only
  let X := renEndpointCorners δ A
  let Y := renEndpointCorners δ B
  let S := (A.product B).image fun p=>renBSGAddr δ (fun i=>l*(δ*(p.1 i:ℝ))+(1-l)*(δ*(p.2 i:ℝ)))
  have he : X+((1-l)/l) • Y=l⁻¹ • (l • X+(1-l) • Y) := by
    rw [renSlice_smul_sum,renSlice_smul_smul,renSlice_smul_smul,inv_mul_cancel₀ hl,one_smul]
    rw [div_eq_mul_inv,mul_comm (1-l)]
  rw [he]
  have hB : renSliceBounded (l • X+(1-l) • Y) :=
    renSliceBounded_add (renSliceBounded_smul (renEndpointCorners_bounded δ A) l)
      (renSliceBounded_smul (renEndpointCorners_bounded δ B) (1-l))
  have h := renSlice_ball_dilation hδ _ hB l⁻¹ H hH
  have hS : (renBSGBallNum δ (l • X+(1-l) • Y):ℝ)≤(S.card:ℝ)*((d:ℝ)+1)^d := by
    exact_mod_cast renEndpointCorners_scaled_sum_compare δ l (1-l) hδ A B
  exact h.trans ((mul_le_mul_of_nonneg_left hS (renSliceDilationCost_nonneg _ _)).trans_eq (by ring))

/-- A nonzero actual scalar dilation cannot erase the lower cardinal
of an occupied endpoint set, except through the fixed reciprocal
dilation cost established by the verified cover theorem. -/
theorem renEndpointCorners_scaled_lower (δ l : ℝ) (hδ : 0<δ) (hl : l≠0) (H : ℕ)
    (hH : |l⁻¹|≤H) (A : Finset (Fin d→ℤ)) :
    (A.card:ℝ)≤(3:ℝ)^d*renSliceDilationCost d H*renBSGBallNum δ (l • renEndpointCorners δ A) := by
  let X := renEndpointCorners δ A
  have h := renSlice_ball_dilation hδ (l • X) (renSliceBounded_smul (renEndpointCorners_bounded δ A) l) l⁻¹ H hH
  rw [renSlice_smul_inverse hl] at h
  have hc : (A.card:ℝ)≤(renBSGBallNum δ X:ℝ)*(3:ℝ)^d := by exact_mod_cast (renEndpointCorners_compare δ hδ A).2
  exact hc.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))

end
end Falconer
