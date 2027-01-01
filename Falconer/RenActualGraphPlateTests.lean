import Falconer.RenActualGraphCounts
import Falconer.RenAffinePlateSum

/-! A geometrically contained bounded physical graph tube has its
unit axis in the corresponding direction-plane band. Rank-one plates
reduce to two caps of a spanning unit vector. The exact sampled local
tube bounds therefore also control the original geometric plate tests. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators

variable {d : ℕ}
local notation "H" => RenGraphSampleSpace d

theorem renGraph_plane_residual_eq (W : Submodule ℝ H) (x : H) :
    ‖Wᗮ.orthogonalProjection x‖ = ‖x-renProjection W x‖ := by
  have h : (Wᗮ.orthogonalProjection x : H) = x-renProjection W x := by
    exact W.orthogonalProjection_orthogonal_val x
  rw [← h]
  rfl

/-- The two endpoints of a bounded physical axis segment are inside the
tube, so genuine affine-plate containment bounds the normal axis length. -/
theorem renGraph_plate_axis
    (b : OrthonormalBasis (Fin d) ℝ H) (δ e r : ℝ) (he : 0 ≤ e)
    (t : RenGraphNetTube d) (p : H) (W : Submodule ℝ H)
    (hInside : renPlateTubeInside (t.physicalPerpAnchor b δ) (t.physicalAxis b δ)
      e Wᗮ.orthogonalProjection p r) :
    ‖t.physicalAxis b δ-renProjection W (t.physicalAxis b δ)‖ ≤ r := by
  let a := t.physicalPerpAnchor b δ
  let v := t.physicalAxis b δ
  let L : H →L[ℝ] Wᗮ := Wᗮ.orthogonalProjection
  change renPlateTubeInside a v e L p r at hInside
  have hplus : ‖L (a+v-p)‖ ≤ r := by
    apply hInside (a+v)
    refine ⟨1,by norm_num,?_⟩
    rw [one_smul,sub_self,norm_zero]
    exact he
  have hminus : ‖L (a-v-p)‖ ≤ r := by
    apply hInside (a-v)
    refine ⟨-1,by norm_num,?_⟩
    rw [neg_one_smul,← sub_eq_add_neg,sub_self,norm_zero]
    exact he
  have hdiff := norm_sub_le (L (a+v-p)) (L (a-v-p))
  rw [← map_sub,show a+v-p-(a-v-p) = (2:ℝ) • v by rw [two_smul]; abel,
    map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hdiff
  have hh : ‖L v‖ ≤ r := by linarith
  change ‖Wᗮ.orthogonalProjection v‖ ≤ r at hh
  rw [renGraph_plane_residual_eq] at hh
  exact hh

/-- One-dimensional direction planes have an actual spanning unit
vector, so their residual condition is contained in two caps. -/
theorem renGraph_line_plane_unit (W : Submodule ℝ H)
    (hW : Module.finrank ℝ W = 1) :
    ∃ v : H, ‖v‖ = 1 ∧ W = (ℝ ∙ v) := by
  obtain ⟨u,hu,_⟩ := (finrank_eq_one_iff' (K:=ℝ) (V:=W)).mp hW
  have hu' : (u:H) ≠ 0 := by
    intro he
    apply hu
    exact Subtype.ext he
  let v := renUnit (u:H)
  have hv : ‖v‖ = 1 := renUnit_norm hu'
  have hvW : v ∈ W := W.smul_mem _ u.property
  have hv' : v ≠ 0 := by intro he; rw [he,norm_zero] at hv; norm_num at hv
  have hle : (ℝ ∙ v) ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr hvW
  exact ⟨v,hv,(Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_singleton hv').trans hW.symm)).symm⟩

theorem renGraph_line_plane_caps (W : Submodule ℝ H)
    (hW : Module.finrank ℝ W = 1) :
    ∃ v ∈ sphere (0:H) 1, ∀ w : H, ‖w‖ = 1 → ∀ r ≥ 0,
      ‖w-renProjection W w‖ ≤ r →
      dist w v ≤ 2*r ∨ dist w (-v) ≤ 2*r := by
  obtain ⟨v,hv,hWV⟩ := renGraph_line_plane_unit W hW
  refine ⟨v,by rw [mem_sphere_zero_iff_norm]; exact hv,?_⟩
  intro w hw r hr h
  have he : renProjection W w = ⟪v,w⟫_ℝ • v := by
    unfold renProjection
    rw [ContinuousLinearMap.comp_apply]
    change (W.orthogonalProjection w : H) = _
    rw [hWV,Submodule.orthogonalProjection_singleton,hv]
    simp
  rw [he] at h
  obtain ⟨s,hs,hh⟩ := renUnit_axis_error w v ⟪v,w⟫_ℝ r 1 hv (by norm_num) (by rw [hw]) hr h
  have he' : renUnit w = w := by simp [renUnit,hw]
  rw [he',div_one] at hh
  rcases hs with hs|hs
  · exact Or.inl (by simpa [dist_eq_norm,hs] using hh)
  · exact Or.inr (by simpa [dist_eq_norm,hs] using hh)

/-- Actual tube-plate count with arbitrary affine center: the tested
axis-plane bound applies to every contained mesh graph tag. -/
theorem renGraph_plate_count_from_plane
    (b : OrthonormalBasis (Fin d) ℝ H) (δ e r : ℝ) (he : 0 ≤ e)
    (F : Finset (RenGraphNetTube d)) (p : H) (W : Submodule ℝ H)
    (K : ℝ)
    (hcount : (((F.filter (fun t => ‖t.physicalAxis b δ-renProjection W (t.physicalAxis b δ)‖ ≤ r)).card:ℝ))
      ≤ K) :
    ((renPlateTubeBand F (fun t => t.physicalPerpAnchor b δ)
      (fun t => t.physicalAxis b δ) e Wᗮ.orthogonalProjection p r).card:ℝ) ≤ K := by
  have hs : renPlateTubeBand F (fun t => t.physicalPerpAnchor b δ)
      (fun t => t.physicalAxis b δ) e Wᗮ.orthogonalProjection p r ⊆
      F.filter (fun t => ‖t.physicalAxis b δ-renProjection W (t.physicalAxis b δ)‖ ≤ r) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
      renGraph_plate_axis b δ e r he t p W (Finset.mem_filter.mp ht).2⟩
  exact (by exact_mod_cast Finset.card_le_card hs : (_:ℝ) ≤ _).trans hcount

/-- Geometric rank-one plate count from the actual signed cap bound. -/
theorem renGraph_plate_count_from_caps
    (b : OrthonormalBasis (Fin d) ℝ H) {δ e r q K : ℝ}
    (he : 0 ≤ e) (hδ : 0 < δ) (hr : δ ≤ r) (hq : 0 ≤ q)
    (F : Finset (RenGraphNetTube d)) (p : H) (W : Submodule ℝ H)
    (hW : Module.finrank ℝ W = 1)
    (hcap : ∀ v ∈ sphere (0:H) 1, ∀ s ≥ δ,
      (((F.filter (fun t => dist (t.physicalAxis b δ) v ≤ s)).card:ℝ)) ≤ K*s^q) :
    ((renPlateTubeBand F (fun t => t.physicalPerpAnchor b δ)
      (fun t => t.physicalAxis b δ) e Wᗮ.orthogonalProjection p r).card:ℝ) ≤
      (2*2^q)*K*r^q := by
  obtain ⟨v,hv,Hv⟩ := renGraph_line_plane_caps W hW
  let A := F.filter (fun t => dist (t.physicalAxis b δ) v ≤ 2*r)
  let B := F.filter (fun t => dist (t.physicalAxis b δ) (-v) ≤ 2*r)
  have hsub : renPlateTubeBand F (fun t => t.physicalPerpAnchor b δ)
      (fun t => t.physicalAxis b δ) e Wᗮ.orthogonalProjection p r ⊆ A∪B := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have h := renGraph_plate_axis b δ e r he t p W ht'.2
    rcases Hv _ (RenGraphNetTube.physicalAxis_unit b δ t) r (hδ.le.trans hr) h with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht'.1,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht'.1,h⟩)
  have hA : (A.card:ℝ) ≤ K*(2*r)^q := hcap v hv _ (by linarith)
  have hB : (B.card:ℝ) ≤ K*(2*r)^q := hcap (-v) (ren_neg_sphere _ hv) _ (by linarith)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  calc
    _ ≤ (A.card:ℝ)+B.card := by exact_mod_cast hcard
    _ ≤ K*(2*r)^q+K*(2*r)^q := add_le_add hA hB
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (hδ.le.trans hr)]; ring

end
end Falconer
