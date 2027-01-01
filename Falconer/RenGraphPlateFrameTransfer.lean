import Falconer.RenBadIsometry
import Falconer.RenActualBushPlateBridge

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact orthonormal coordinate change from the standard graph frame
to the supplied physical frame. No tube labels are changed. -/
def renGraphFrameIso (b : OrthonormalBasis (Fin d) ℝ E) : E ≃ₗᵢ[ℝ] E :=
  (renBushStdFrame d).repr.trans b.repr.symm

theorem renGraphFrameIso_lift (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d→ℝ) :
    renGraphFrameIso b (renGraphLift (renBushStdFrame d) x)=renGraphLift b x := by
  apply b.repr.injective
  ext i
  simp [renGraphFrameIso,renGraphLift_coord]

theorem renGraphFrameIso_axis (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ)
    (t : RenGraphNetTube d) :
    renGraphFrameIso b (t.physicalAxis (renBushStdFrame d) δ)=t.physicalAxis b δ := by
  unfold RenGraphNetTube.physicalAxis renUnit
  rw [map_smul,renGraphFrameIso_lift,← (renGraphFrameIso b).norm_map (renGraphLift (renBushStdFrame d) (t.sl δ)),
    renGraphFrameIso_lift]

theorem renGraphFrameIso_anchor (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ)
    (t : RenGraphNetTube d) :
    renGraphFrameIso b (t.physicalPerpAnchor (renBushStdFrame d) δ)=t.physicalPerpAnchor b δ := by
  unfold RenGraphNetTube.physicalPerpAnchor RenGraphNetTube.physicalAnchor
  rw [renPerpendicular_isometry,renGraphFrameIso_axis,renGraphFrameIso_lift]

/-- Affine physical tube containment in a plate is preserved by the
exact Hilbert isometry, including the bounded longitudinal segment
and transverse tube thickness. -/
theorem renPlateTubeInside_isometry_forward
    (e : E ≃ₗᵢ[ℝ] E) (a v c : E) (W : Submodule ℝ E) (h r : ℝ)
    (hIn : renPlateTubeInside a v h Wᗮ.orthogonalProjection c r) :
    renPlateTubeInside (e a) (e v) h (W.map e.toLinearEquiv.toLinearMap)ᗮ.orthogonalProjection (e c) r := by
  intro y hy
  obtain ⟨s,hs,hnear⟩ := hy
  let x := e.symm y
  have he : e x=y := e.apply_symm_apply y
  have hnear' : ‖x-(a+s • v)‖≤h := by
    rw [←e.norm_map (x-(a+s • v)),map_sub,map_add,map_smul,he]
    exact hnear
  have hband := hIn x ⟨s,hs,hnear'⟩
  have hp := Iff.of_eq (congrArg (fun S : Set E=>y-e c∈S) (renIsometry_plane_preimage e.symm W r))
  change ‖Wᗮ.orthogonalProjection (e.symm (y-e c))‖≤r ↔
    ‖(W.map (e.symm.symm).toLinearEquiv.toLinearMap)ᗮ.orthogonalProjection (y-e c)‖≤r at hp
  apply hp.mp
  simpa [map_sub,x] using hband

/-- Exact actual original plate profile inherited in the standard
frame, so the verified primal graph theorem applies without any
unproved choice of geometric coordinates. -/
theorem renGraph_plate_profile_standard_frame
    (b : OrthonormalBasis (Fin d) ℝ E) (δ e κ K : ℝ)
    (S : Finset (RenGraphNetTube d)) (k : ℕ)
    (hP : ∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k → ∀ r≥δ,
      ((renPlateTubeBand S (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection c r).card:ℝ)≤K*S.card*r^κ)
    (c : E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k) (r : ℝ) (hr : δ≤r) :
    ((renPlateTubeBand S (fun t=>t.physicalPerpAnchor (renBushStdFrame d) δ)
      (fun t=>t.physicalAxis (renBushStdFrame d) δ) e Wᗮ.orthogonalProjection c r).card:ℝ)≤K*S.card*r^κ := by
  let f := renGraphFrameIso b
  let V := W.map f.toLinearEquiv.toLinearMap
  let A := renPlateTubeBand S (fun t=>t.physicalPerpAnchor (renBushStdFrame d) δ)
      (fun t=>t.physicalAxis (renBushStdFrame d) δ) e Wᗮ.orthogonalProjection c r
  let B := renPlateTubeBand S (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
      e Vᗮ.orthogonalProjection (f c) r
  have hV : Module.finrank ℝ V=k := (LinearEquiv.finrank_map_eq f.toLinearEquiv W).trans hW
  have hsub : A⊆B := by
    intro t ht
    obtain ⟨htS,htP⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htS,?_⟩
    have h := renPlateTubeInside_isometry_forward f (t.physicalPerpAnchor (renBushStdFrame d) δ)
      (t.physicalAxis (renBushStdFrame d) δ) c W e r htP
    simpa only [f,renGraphFrameIso_anchor,renGraphFrameIso_axis,V] using h
  exact (by exact_mod_cast Finset.card_le_card hsub : (A.card:ℝ)≤B.card).trans (hP (f c) V hV r hr)

end
end Falconer
