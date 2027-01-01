import Falconer.RenGraphNiceTransfers
import Falconer.RenGraphDualHighDimension

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- All original fine edges at one point whose actual coarse tag is
the selected parent lie in its own-axis coarse plate. Pulling this
test to the original fine family gives the exact degree upper bound
used in (4.14), without discarding any original edge. -/
theorem renGraph_original_parent_degree_upper
    (b : OrthonormalBasis (Fin d) ℝ E) {δ Δ B C : ℝ}
    (hδ : 0<δ) (hδΔ : δ≤Δ) (hΔ1 : Δ≤1) (hB : 0≤B) (hC : 0≤C)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b δ B C o P T F D)
    (q K : ℝ) (hq : 0≤q) (hK : 1≤K)
    (hprof : renGraphPlateProfile b δ C P F D 1 K q)
    (p : Fin d→ℤ) (hp : p∈P) (U : RenGraphNetTube d) :
    let A := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
    let H := max 1 (2*(d:ℝ)*(C+B+6))
    (((F p).filter fun u=>u.coarseTag δ Δ=U).card:ℝ)≤K*A^q*H^q*D*Δ^q := by
  dsimp only
  let A := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let H := max 1 (2*(d:ℝ)*(C+B+6))
  let v := U.physicalAxis b Δ
  let c := U.physicalPerpAnchor b Δ
  let W := ℝ ∙ v
  have hΔ := hδ.trans_le hδΔ
  have hH : 1≤H := le_max_left _ _
  have hH0 : 0<H := by linarith
  have hv : ‖v‖=1 := U.physicalAxis_unit b Δ
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hW : Module.finrank ℝ W=1 := finrank_span_singleton hv0
  let r := H*Δ
  have hr : Δ≤r := by simpa [r] using mul_le_mul_of_nonneg_right hH hΔ.le
  obtain ⟨hpull,hct⟩ := renGraph_coarse_plate_profile_pull b hδ hδΔ hΔ1 hB hC o P T F D hgeom
    1 q K hq hK hprof c W hW r hr
  let V := fun u : RenGraphNetTube d=>renPlateTubeInside (u.physicalPerpAnchor b δ)
    (u.physicalAxis b δ) (2*(d:ℝ)*(C+1)*δ) Wᗮ.orthogonalProjection c (A*r)
  have hsub : (F p).filter (fun u=>u.coarseTag δ Δ=U)⊆(F p).filter V := by
    intro u hu
    obtain ⟨huF,huU⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨huF,hpull p hp u huF ?_⟩
    rw [huU]
    exact renGraph_own_axis_plate b Δ (2*(d:ℝ)*(C+B+6)*Δ) r U
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ.le)
  have hh : (((F p).filter fun u=>u.coarseTag δ Δ=U).card:ℝ)≤((F p).filter V).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact hh.trans ((hct p hp).trans_eq (by dsimp only [r]; rw [Real.mul_rpow hH0.le hΔ.le]; ring))

end
end Falconer
