import Falconer.RenBadDirections
import Falconer.RenKakeyaCube

/-! The genuine bad directions and the original point law transport
exactly through an orthonormal coordinate equivalence, preserving
every anchor and its finite cardinality. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem renPerpendicular_isometry (e : E ≃ₗᵢ[ℝ] F) (w z : E) :
    e (renPerpendicular w z) = renPerpendicular (e w) (e z) := by
  simp [renPerpendicular,e.inner_map_map]

theorem renAnchorTube_isometry (e : E ≃ₗᵢ[ℝ] F) (w a x : E) (r : ℝ) :
    e x ∈ renAnchorTube (e w) (e a) r ↔ x ∈ renAnchorTube w a r := by
  change ‖renPerpendicular (e w) (e x-e a)‖≤r ↔ ‖renPerpendicular w (x-a)‖≤r
  rw [← e.map_sub,← renPerpendicular_isometry,e.norm_map]

theorem renAnchorList_isometry (e : E ≃ₗᵢ[ℝ] F) (w : E) (A : Finset E) (r : ℝ) :
    letI := Classical.decEq F
    e ⁻¹' renAnchorList (e w) (A.image e) r = renAnchorList w A r := by
  classical
  ext x
  simp only [mem_preimage,renAnchorList,mem_iUnion,Finset.mem_image,exists_prop]
  constructor
  · rintro ⟨b,⟨a,ha,rfl⟩,hb⟩
    exact ⟨a,ha,(renAnchorTube_isometry e w a x r).mp hb⟩
  · rintro ⟨a,ha,hx⟩
    exact ⟨e a,⟨a,ha,rfl⟩,(renAnchorTube_isometry e w a x r).mpr hx⟩

theorem renAnchorList_map_measure (e : E ≃ₗᵢ[ℝ] F) (α : Measure E)
    (w : E) (A : Finset E) (r : ℝ) :
    letI := Classical.decEq F
    (α.map e) (renAnchorList (e w) (A.image e) r) = α (renAnchorList w A r) := by
  classical
  have hm : MeasurableSet (renAnchorList (e w) (A.image e) r) :=
    Finset.measurableSet_biUnion _ fun a _ => renAnchorTube_measurable _ a _
  rw [Measure.map_apply e.continuous.measurable hm, renAnchorList_isometry]

theorem renBadDirections_isometry_forward (e : E ≃ₗᵢ[ℝ] F) (α : Measure E)
    (w : E) (G : Finset E) (m : ℕ) (r : ℝ) (c : ℝ≥0∞) :
    letI := Classical.decEq F
    w ∈ renBadDirections α G m r c →
      e w ∈ renBadDirections (α.map e) (G.image e) m r c := by
  classical
  simp only [renBadDirections,mem_iUnion,Finset.mem_filter,Finset.mem_powerset,mem_setOf_eq]
  rintro ⟨A,⟨hAG,hAc⟩,hw⟩
  exact ⟨A.image e,⟨Finset.image_subset_image hAG,Finset.card_image_le.trans hAc⟩,
    by rw [renAnchorList_map_measure]; exact hw⟩

theorem renBadDirections_isometry_preimage (e : E ≃ₗᵢ[ℝ] F) (α : Measure E)
    (G : Finset E) (m : ℕ) (r : ℝ) (c : ℝ≥0∞) :
    letI := Classical.decEq F
    e ⁻¹' renBadDirections (α.map e) (G.image e) m r c = renBadDirections α G m r c := by
  classical
  ext w
  constructor
  · intro hw
    have hh := renBadDirections_isometry_forward e.symm (α.map e) (e w) (G.image e) m r c hw
    have hm : (α.map e).map e.symm = α := by
      rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
      rw [show (⇑e.symm ∘ ⇑e) = id by funext x; simp,Measure.map_id]
    rw [hm,Finset.image_image] at hh
    simpa using hh
  · exact renBadDirections_isometry_forward e α w G m r c

theorem renIsometry_ball_preimage (e : E ≃ₗᵢ[ℝ] F) (v : F) (r : ℝ) :
    e ⁻¹' closedBall v r = closedBall (e.symm v) r := by
  ext x
  change dist (e x) v≤r ↔ dist x (e.symm v)≤r
  nth_rw 1 [← e.apply_symm_apply v]
  rw [e.dist_map]

theorem renIsometry_sphere_preimage (e : E ≃ₗᵢ[ℝ] F) :
    e ⁻¹' sphere (0:F) 1 = sphere (0:E) 1 := by
  ext x
  change dist (e x) 0=1 ↔ dist x 0=1
  simp [dist_zero_right,e.norm_map]

theorem renIsometry_map_orthogonal (e : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) :
    Wᗮ.map e.toLinearEquiv.toLinearMap = (W.map e.toLinearEquiv.toLinearMap)ᗮ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨z,hz,rfl⟩
    simpa [e.inner_map_map] using (Submodule.mem_orthogonal W x).mp hx z hz
  · intro hy
    refine ⟨e.symm y,?_,by simp⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    have hh := (Submodule.mem_orthogonal _ y).mp hy (e z) ⟨z,hz,rfl⟩
    rw [← e.apply_symm_apply y,e.inner_map_map] at hh
    exact hh

theorem renIsometry_plane_preimage (e : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ F) (r : ℝ) :
    e ⁻¹' {v | ‖Wᗮ.orthogonalProjection v‖≤r} =
      {v | ‖(W.map e.symm.toLinearEquiv.toLinearMap)ᗮ.orthogonalProjection v‖≤r} := by
  let V := W.map e.symm.toLinearEquiv.toLinearMap
  have he : V.map e.toLinearEquiv.toLinearMap=W := by
    ext w
    constructor
    · rintro ⟨v,⟨x,hx,rfl⟩,rfl⟩
      simpa using hx
    · intro hw
      exact ⟨e.symm w,⟨w,hw,rfl⟩,by simp⟩
  have ho : Vᗮ.map e.toLinearEquiv.toLinearMap=Wᗮ := by
    rw [renIsometry_map_orthogonal,he]
  ext v
  change ‖Wᗮ.orthogonalProjection (e v)‖≤r ↔ ‖Vᗮ.orthogonalProjection v‖≤r
  have hh : e (Vᗮ.orthogonalProjection v : E) = (Wᗮ.orthogonalProjection (e v):F) := by
    symm
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    · rw [← ho]
      exact ⟨_,(Vᗮ.orthogonalProjection v).property,rfl⟩
    · intro y hy
      rw [← ho] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      rw [← e.map_sub]
      change ⟪e (v - (Vᗮ.orthogonalProjection v:E)),e x⟫ = 0
      rw [e.inner_map_map]
      exact Submodule.orthogonalProjection_inner_eq_zero v x hx
  change ‖(Wᗮ.orthogonalProjection (e v):F)‖≤r ↔ ‖(Vᗮ.orthogonalProjection v:E)‖≤r
  rw [← hh,e.norm_map]

end
end Falconer
