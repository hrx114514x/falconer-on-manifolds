import Falconer.RenBadDirections
import Falconer.SmoothPatchEuclidCoords
import Falconer.RegularActualCells

/-! Physical Ren cubes have actual Euclidean Lebesgue volume.
Enlarging incident tubes covers the entire disjoint half-open cubes. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators

variable {d j : ℕ}

abbrev RenKakeyaSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

namespace FrostmanCube

def renKakeyaCube (C : FrostmanCube d) (a : GridLeaf d j) : Set (RenKakeyaSpace d) :=
  patchEuclidCoords d ⁻¹' (C.descend a.val).carrier

theorem renKakeyaCube_measurable (C : FrostmanCube d) (a : GridLeaf d j) :
    MeasurableSet (C.renKakeyaCube a) :=
  (patchEuclidCoords d).continuous.measurable (C.descend a.val).carrier_measurable

theorem renKakeyaCube_volume (C : FrostmanCube d) (a : GridLeaf d j) :
    volume (C.renKakeyaCube a) = ENNReal.ofReal (C.side/2^j)^d := by
  unfold renKakeyaCube
  rw [← Measure.map_apply (patchEuclidCoords d).continuous.measurable
    (C.descend a.val).carrier_measurable,
    (patchEuclidCoords_measurePreserving d).map_eq]
  have he : (C.descend a.val).carrier = pi univ (fun i : Fin d =>
      Ico ((C.descend a.val).origin i) ((C.descend a.val).origin i + (C.descend a.val).side)) := by
    ext x; simp [carrier]
  rw [he,Real.volume_pi_Ico]
  simp [descend_side,a.property]

theorem renKakeyaCube_pairwise (C : FrostmanCube d) (P : Finset (GridLeaf d j)) :
    (↑P : Set (GridLeaf d j)).PairwiseDisjoint (C.renKakeyaCube) := by
  intro a ha b hb hab
  change Disjoint (C.renKakeyaCube a) (C.renKakeyaCube b)
  rw [Set.disjoint_left]
  intro x hxa hxb
  apply hab
  apply Subtype.ext
  exact C.descend_eq_of_mem _ _ (a.property.trans b.property.symm) hxa hxb

theorem renKakeyaCube_union_volume (C : FrostmanCube d) (P : Finset (GridLeaf d j)) :
    volume (⋃ a ∈ P, C.renKakeyaCube a) =
      (P.card:ℝ≥0∞)*ENNReal.ofReal (C.side/2^j)^d := by
  rw [measure_biUnion_finset (C.renKakeyaCube_pairwise P)
    (fun a _ => C.renKakeyaCube_measurable a)]
  simp [renKakeyaCube_volume]

theorem renKakeyaCube_dist (C : FrostmanCube d) (a : GridLeaf d j)
    (x y : RenKakeyaSpace d) (hx : x ∈ C.renKakeyaCube a)
    (hy : y ∈ C.renKakeyaCube a) :
    dist x y ≤ Real.sqrt d * (C.side/2^j) := by
  have hd := (C.descend a.val).dist_le_side hx hy
  rw [descend_side,a.property] at hd
  rw [dist_eq_norm] at hd ⊢
  exact (patchEuclidCoords_norm_ge (x-y)).trans
    (mul_le_mul_of_nonneg_left (by simpa using hd) (Real.sqrt_nonneg _))

end FrostmanCube

section Tube
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Exact Euclidean norm contraction of the actual perpendicular
residual for a unit axis. -/
theorem renPerpendicular_unit_contraction (w z : E) (hw : ‖w‖ = 1) :
    ‖renPerpendicular w z‖ ≤ ‖z‖ := by
  have hp : ⟪renPerpendicular w z,w⟫ = 0 := by
    rw [renPerpendicular,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw]
    ring
  have he : z = renPerpendicular w z + ⟪z,w⟫ • w := by
    rw [renPerpendicular,sub_add_cancel]
  have hsq := norm_add_sq_real (renPerpendicular w z) (⟪z,w⟫ • w)
  rw [real_inner_smul_right,hp,mul_zero,mul_zero,← he] at hsq
  nlinarith [norm_nonneg (renPerpendicular w z),norm_nonneg z,
    sq_nonneg ‖⟪z,w⟫ • w‖]

theorem renAnchorTube_iff_physical (w a x : E) (r : ℝ) (hw : ‖w‖ = 1) :
    x ∈ renAnchorTube w a r ↔ ∃ t : ℝ, ‖x-(a+t•w)‖ ≤ r := by
  constructor
  · intro hx
    refine ⟨⟪x-a,w⟫,?_⟩
    change ‖renPerpendicular w (x-a)‖ ≤ r at hx
    simpa only [renPerpendicular,sub_sub] using hx
  · rintro ⟨t,ht⟩
    have hz : renPerpendicular w (t•w) = 0 := by
      rw [renPerpendicular,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one,sub_self]
    have he : renPerpendicular w (x-(a+t•w)) = renPerpendicular w (x-a) := by
      rw [← sub_sub,← renPerpendicular_sub,hz,sub_zero]
    change ‖renPerpendicular w (x-a)‖ ≤ r
    rw [← he]
    exact (renPerpendicular_unit_contraction _ _ hw).trans ht

theorem renAnchorTube_measurable (w a : E) (r : ℝ) :
    MeasurableSet (renAnchorTube w a r) := by
  have hc : Continuous (fun x : E => ‖renPerpendicular w (x-a)‖) := by
    unfold renPerpendicular
    fun_prop
  exact measurableSet_le hc.measurable measurable_const

theorem renAnchorTube_point_widen {w a x y : E} {r δ : ℝ}
    (hw : ‖w‖ = 1) (hy : y ∈ renAnchorTube w a r)
    (hxy : dist x y ≤ δ) : x ∈ renAnchorTube w a (r+δ) := by
  obtain ⟨t,ht⟩ := (renAnchorTube_iff_physical w a y r hw).mp hy
  apply (renAnchorTube_iff_physical w a x (r+δ) hw).mpr
  refine ⟨t,?_⟩
  rw [← dist_eq_norm] at ht ⊢
  exact (dist_triangle x y (a+t•w)).trans ((add_le_add hxy ht).trans_eq (add_comm _ _))

end Tube

namespace FrostmanCube

theorem renKakeyaCube_tube_widen (C : FrostmanCube d) (p : GridLeaf d j)
    (w a : RenKakeyaSpace d) (r : ℝ) (hw : ‖w‖ = 1)
    (hhit : (C.renKakeyaCube p ∩ renAnchorTube w a r).Nonempty) :
    C.renKakeyaCube p ⊆ renAnchorTube w a (r+Real.sqrt d*(C.side/2^j)) := by
  obtain ⟨y,hy,hya⟩ := hhit
  intro x hx
  exact renAnchorTube_point_widen hw hya (C.renKakeyaCube_dist p x y hx hy)

end FrostmanCube
end
end Falconer
