import Falconer.RenBranchCubeFibre

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}

/-- The actual original local descendant fibers agree at every
intermediate branching depth. This works for all groups, not just a
representative parent. -/
theorem renBranchDescendants_fibre {d : ℕ} (G : Finset (Fin d→ℤ)) (T a c b : ℕ)
    (hac : a≤c) (hcb : c≤b) (q z : Fin d→ℤ)
    (hz : z∈(renBranchDescendants G T a b q).image (renBranchAddr T (c-a))) :
    (renBranchDescendants G T a b q).filter (fun p=>renBranchAddr T (c-a) p=z)
      =renBranchDescendants G T a c z := by
  obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  have hpa := (Finset.mem_filter.mp hp).2
  have hc : renBranchAddr T c p=z := by
    rw [renBranchAddr_add,Nat.add_sub_of_le hac] at hxz
    exact hxz
  have hzb : renBranchAddr T (b-c) z=q := by
    rw [←hc,renBranchAddr_add,Nat.add_sub_of_le hcb]
    exact hpa
  ext y
  constructor
  · intro hy
    obtain ⟨hy,hz⟩ := Finset.mem_filter.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,by
      rw [renBranchAddr_add,Nat.add_sub_of_le hac] at hz
      exact hz⟩,rfl⟩
  · intro hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have hwc := (Finset.mem_filter.mp hw).2
    have hwb : renBranchAddr T b w=q := by
      rw [←Nat.add_sub_of_le hcb,←renBranchAddr_add,hwc]
      exact hzb
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hwb⟩,rfl⟩,by
      rw [renBranchAddr_add,Nat.add_sub_of_le hac]
      exact hwc⟩

/-- An occupied local ancestor image is exactly the corresponding set
of true original coarser descendants. -/
theorem renBranchDescendants_image {d : ℕ} (G : Finset (Fin d→ℤ)) (T a c b : ℕ)
    (hac : a≤c) (hcb : c≤b) (q : Fin d→ℤ) :
    (renBranchDescendants G T a b q).image (renBranchAddr T (c-a))=
      renBranchDescendants G T c b q := by
  unfold renBranchDescendants
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x hx
  rw [Function.comp_apply,renBranchAddr_add,Nat.add_sub_of_le hac]

/-- Exact branch product split over one original intermediate depth. -/
theorem renBranch_sum_split (br : ℕ→ℕ) (a c b : ℕ) (hac : a≤c) (hcb : c≤b) :
    (∑ j∈Finset.range (c-a),br (a+j))+(∑ j∈Finset.range (b-c),br (c+j))=
      ∑ j∈Finset.range (b-a),br (a+j) := by
  have he : b-a=(c-a)+(b-c) := by omega
  conv_rhs => rw [he,Finset.sum_range_add]
  rw [show (fun j=>br (a+((c-a)+j)))=(fun j=>br (c+j)) by funext j; congr 1; omega]

/-- For every real cube radius in the local range, a true branch scale
dominates it and is at most one fixed block width larger. -/
theorem renBranch_radius_round (T a b : ℕ) (hab : a≤b) (r : ℝ)
    (hr : renDepthRadius (T*(b-a))≤r) (hr1 : r≤1) :
    ∃ c, a≤c ∧ c≤b ∧ r≤renDepthRadius (T*(b-c)) ∧
      renDepthRadius (T*(b-c))≤(2:ℝ)^T*r := by
  let I := (Finset.Icc a b).filter (fun c=>r≤renDepthRadius (T*(b-c)))
  have hI : I.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,by simpa [renDepthRadius] using hr1⟩⟩
  let c := I.min' hI
  obtain ⟨hc,hRc⟩ := Finset.mem_filter.mp (Finset.min'_mem I hI)
  obtain ⟨hac,hcb⟩ := Finset.mem_Icc.mp hc
  refine ⟨c,hac,hcb,hRc,?_⟩
  by_cases he : c=a
  · rw [he]
    have hh : 1≤(2:ℝ)^T := one_le_pow₀ (by norm_num)
    have hr0 : 0≤r := (renDepthRadius_pos _).le.trans hr
    exact hr.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hr0)
  · have hprev : c-1∉I := by
      intro H
      have hh := Finset.min'_le I _ H
      omega
    have hprevR : renDepthRadius (T*(b-(c-1)))<r := by
      by_contra! H
      exact hprev (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,H⟩)
    have hdepth : T*(b-(c-1))=T*(b-c)+T := by
      rw [show b-(c-1)=(b-c)+1 by omega,Nat.mul_add,Nat.mul_one]
    rw [hdepth] at hprevR
    have hsplit : renDepthRadius (T*(b-c)+T)=renDepthRadius (T*(b-c))*renDepthRadius T := by
      unfold renDepthRadius
      rw [pow_add]
    rw [hsplit] at hprevR
    have hp : 0<renDepthRadius T := renDepthRadius_pos T
    apply (le_of_mul_le_mul_right _ hp)
    calc
      _ ≤ r := hprevR.le
      _ = _ := by unfold renDepthRadius; rw [inv_pow]; field_simp

theorem renBranch_depth_rpow (n : ℕ) (s : ℝ) :
    renDepthRadius n^s=(2:ℝ)^(-(n:ℝ)*s) := by
  unfold renDepthRadius
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤((2:ℝ)⁻¹)),
    Real.inv_rpow (by norm_num : 0≤(2:ℝ))]
  rw [show -(n:ℝ)*s= -((n:ℝ)*s) by ring,Real.rpow_neg (by norm_num : 0≤(2:ℝ))]

end
end Falconer
