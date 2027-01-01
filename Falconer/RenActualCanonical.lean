import Falconer.RenActualCounts

/-! Canonical tube parameters and actual separated finite nets. Projecting
anchors along an axis preserves the entire tube, and the sign of a unit
axis is immaterial. Thus distinct retained parameters need not count
a geometric line twice merely because its original anchor was translated
along it or its direction sign was reversed. -/
namespace Falconer
noncomputable section
open Classical Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem renPerpendicular_neg_axis (v z : E) :
    renPerpendicular (-v) z = renPerpendicular v z := by
  unfold renPerpendicular
  rw [inner_neg_right,neg_smul,smul_neg,neg_neg]

theorem renPerpendicular_inner_zero (v z : E) (hv : ‖v‖ = 1) :
    ⟪renPerpendicular v z,v⟫ = 0 := by
  unfold renPerpendicular
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
  ring

theorem renPerpendicular_on_axis (v : E) (c : ℝ) (hv : ‖v‖ = 1) :
    renPerpendicular v (c • v) = 0 := by
  unfold renPerpendicular
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
  norm_num

/-- Canonical perpendicular anchor gives the same residual at every
point. This is exact rather than an approximation by a displaced tube. -/
theorem renPerpendicular_canonical_anchor (v a x : E) (hv : ‖v‖ = 1) :
    renPerpendicular v (x-renPerpendicular v a) = renPerpendicular v (x-a) := by
  have hh : (x-renPerpendicular v a) - (x-a) = ⟪a,v⟫ • v := by
    unfold renPerpendicular
    abel
  have he := renPerpendicular_sub v (x-renPerpendicular v a) (x-a)
  rw [hh,renPerpendicular_on_axis _ _ hv] at he
  exact sub_eq_zero.mp he

theorem renAnchorTube_canonical_anchor (v a : E) (r : ℝ) (hv : ‖v‖ = 1) :
    renAnchorTube v (renPerpendicular v a) r = renAnchorTube v a r := by
  ext x
  change ‖renPerpendicular v (x-renPerpendicular v a)‖ ≤ r ↔
    ‖renPerpendicular v (x-a)‖ ≤ r
  rw [renPerpendicular_canonical_anchor _ _ _ hv]

theorem renAnchorTube_neg_axis (v a : E) (r : ℝ) :
    renAnchorTube (-v) a r = renAnchorTube v a r := by
  ext x
  change ‖renPerpendicular (-v) (x-a)‖ ≤ r ↔ ‖renPerpendicular v (x-a)‖ ≤ r
  rw [renPerpendicular_neg_axis]

/-- Genuine unoriented axis net of a finite set. Distinct chosen axes
are separated even after sign reversal. Every original label lies near
one of the two signs of a chosen axis. -/
theorem ren_actual_unoriented_net (A : Finset E) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ S ⊆ A,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < dist x y ∧ δ < dist x (-y)) ∧
      (∀ x ∈ A, ∃ y ∈ S, dist x y ≤ δ ∨ dist x (-y) ≤ δ) := by
  classical
  let sep (S : Finset E) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < dist x y ∧ δ < dist x (-y)
  let F := A.powerset.filter sep
  have hF : F.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),by simp [sep]⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hsep : sep S := (Finset.mem_filter.mp hS).2
  refine ⟨S,hSA,hsep,?_⟩
  intro x hx
  by_contra hbad
  have hnot : x ∉ S := fun hi => hbad ⟨x,hi,Or.inl (by simpa)⟩
  have hfar (y : E) (hy : y ∈ S) : δ < dist x y ∧ δ < dist x (-y) := by
    refine ⟨lt_of_not_ge (fun hh => hbad ⟨y,hy,Or.inl hh⟩),
      lt_of_not_ge (fun hh => hbad ⟨y,hy,Or.inr hh⟩)⟩
  have hsym (x y : E) : dist x (-y) = dist y (-x) := by
    rw [dist_eq_norm,dist_eq_norm,sub_neg_eq_add,sub_neg_eq_add,add_comm]
  have hsep' : sep (insert x S) := by
    intro y hy z hz hne
    rcases Finset.mem_insert.mp hy with rfl|hyS
    · exact hfar z (Finset.mem_of_mem_insert_of_ne hz hne.symm)
    · rcases Finset.mem_insert.mp hz with rfl|hzS
      · rw [dist_comm y z,hsym y z]; exact hfar y hyS
      · exact hsep y hyS z hzS hne
  have hm : insert x S ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx,hSA⟩),hsep'⟩
  have hh := hmax _ hm
  rw [Finset.card_insert_of_not_mem hnot] at hh
  omega

/-- An exact finite set of perpendicular anchors for each chosen axis
can be further δ-separated without increasing tube count. The outputs
are literal points of the projected input grid. -/
theorem ren_actual_perp_anchor_net (G : Finset E) (v : E) {δ : ℝ}
    (hδ : 0 ≤ δ) (hv : ‖v‖ = 1) :
    ∃ A : Finset E,
      (∀ a ∈ A, ⟪a,v⟫ = 0 ∧ ∃ z ∈ G, a = renPerpendicular v z) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ < dist a b) ∧
      (∀ z ∈ G, ∃ a ∈ A, ‖renPerpendicular v z-a‖ ≤ δ) := by
  classical
  let e := (Fintype.equivFin ↥G).symm
  let x : Fin (Fintype.card ↥G) → E := fun i => renPerpendicular v (e i).1
  obtain ⟨A,hA,hsep,hcov⟩ := ren_actual_separated_sample x hδ
  refine ⟨A,?_,hsep,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := hA a ha
    exact ⟨hi ▸ renPerpendicular_inner_zero v (e i).1 hv,(e i).1,(e i).2,hi.symm⟩
  · intro z hz
    let i := e.symm ⟨z,hz⟩
    obtain ⟨a,ha,hh⟩ := hcov i
    refine ⟨a,ha,?_⟩
    simpa [dist_eq_norm,x,i] using hh

end
end Falconer
