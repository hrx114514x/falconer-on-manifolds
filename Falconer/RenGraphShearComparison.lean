import Falconer.RenGraphAnisotropicZoom
import Falconer.RenProjectionSineFactor
import Falconer.RenGramWitness
import Falconer.RenPlaneNets
import Falconer.RenKakeyaCube

namespace Falconer
noncomputable section
open Classical Set Metric Submodule
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def renGraphShear (b : OrthonormalBasis (Fin d) ℝ E) (Δ : ℝ) (U : RenGraphNetTube d) (x : E) : E :=
  x-(b.repr x U.chart) • renGraphLift b (U.sl Δ)

theorem renGraphShear_sub (b : OrthonormalBasis (Fin d) ℝ E) (Δ : ℝ) (U : RenGraphNetTube d) (x y : E) :
    renGraphShear b Δ U (x-y)=renGraphShear b Δ U x-renGraphShear b Δ U y := by
  unfold renGraphShear
  rw [map_sub]
  change x-y-(b.repr x U.chart-b.repr y U.chart) • _=_
  rw [sub_smul]
  abel

/-- The actual shear preserves the orthogonal projection to the
normal space of the original coarse physical axis, exactly. -/
theorem renGraphShear_perp (b : OrthonormalBasis (Fin d) ℝ E) (Δ : ℝ) (U : RenGraphNetTube d) (x : E) :
    renPerpendicular (U.physicalAxis b Δ) (renGraphShear b Δ U x)=renPerpendicular (U.physicalAxis b Δ) x := by
  unfold renGraphShear
  rw [←renPerpendicular_sub,U.physicalRawAxis_eq b Δ,smul_smul,
    renPerpendicular_on_axis _ _ (U.physicalAxis_unit b Δ),sub_zero]

/-- The physical shear normal coordinates differ from the actual
axis-orthogonal projection only by an injective fixed-dimension
linear change of coordinates. The inverse is orthogonal projection. -/
theorem renGraphShear_norm_bounds (b : OrthonormalBasis (Fin d) ℝ E) (Δ : ℝ)
    (U : RenGraphNetTube d) (hs : ∀ i,|U.sl Δ i|≤2) (x : E) :
    ‖renPerpendicular (U.physicalAxis b Δ) x‖≤‖renGraphShear b Δ U x‖ ∧
      ‖renGraphShear b Δ U x‖≤(1+2*(d:ℝ))*‖renPerpendicular (U.physicalAxis b Δ) x‖ := by
  let v := U.physicalAxis b Δ
  let s := renGraphLift b (U.sl Δ)
  let z := renPerpendicular v x
  have hv : ‖v‖=1 := U.physicalAxis_unit b Δ
  have hs' : ‖s‖≤2*(d:ℝ) := (renGraphLift_coord_bound b _ (by norm_num) hs).trans_eq (by ring)
  have hraw : s=‖s‖ • v := U.physicalRawAxis_eq b Δ
  have hs0 : ‖s‖≠0 := norm_ne_zero_iff.mpr (U.physicalRawAxis_ne_zero b Δ)
  have hscoord : b.repr s U.chart=1 := by dsimp [s]; rw [renGraphLift_coord]; simp [RenGraphNetTube.sl]
  have hvs : ‖s‖*(b.repr v U.chart)=1 := by
    have hh := congrArg (fun y:E=>b.repr y U.chart) hraw
    change b.repr s U.chart=b.repr (‖s‖ • v) U.chart at hh
    rw [hscoord,map_smul] at hh
    exact hh.symm
  have hscale : (b.repr v U.chart) • s=v := by
    calc
      _ = (b.repr v U.chart) • (‖s‖ • v) := congrArg (fun y:E=>(b.repr v U.chart) • y) hraw
      _ = _ := by rw [smul_smul,mul_comm,hvs,one_smul]
  have hshear : renGraphShear b Δ U x=renGraphShear b Δ U z := by
    have he : x-z=⟪x,v⟫_ℝ • v := by unfold z renPerpendicular; abel
    have hh : renGraphShear b Δ U (x-z)=0 := by
      rw [he]
      unfold renGraphShear
      rw [map_smul]
      change ⟪x,v⟫_ℝ • v-(⟪x,v⟫_ℝ * b.repr v U.chart) • s=0
      rw [←smul_smul,hscale,sub_self]
    rw [renGraphShear_sub] at hh
    exact sub_eq_zero.mp hh
  constructor
  · rw [←renGraphShear_perp b Δ U x]
    exact renPerpendicular_unit_contraction v _ hv
  · rw [hshear]
    unfold renGraphShear
    have hcoord : |b.repr z U.chart|≤‖z‖ :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr z) U.chart :
        |b.repr z U.chart|≤‖b.repr z‖).trans_eq (b.repr.norm_map z)
    calc
      _ ≤ ‖z‖+‖(b.repr z U.chart) • s‖ := norm_sub_le _ _
      _ = ‖z‖+|b.repr z U.chart| * ‖s‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ ‖z‖+‖z‖*(2*(d:ℝ)) :=
        add_le_add_left (mul_le_mul hcoord hs' (norm_nonneg s) (norm_nonneg z)) _
      _ = _ := by dsimp only [z,v]; ring

end
end Falconer
