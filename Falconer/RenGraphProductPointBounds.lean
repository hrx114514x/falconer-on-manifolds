import Falconer.RenGraphProductHit
import Falconer.RenGraphEuclideanBallProfile

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact orthogonal-coordinate decomposition of a normalized original
product point. The longitudinal and transverse physical bounds add. -/
theorem renGraph_productPoint_corner
    (b : OrthonormalBasis (Fin d) ℝ E) (U : RenGraphNetTube d)
    (o : Fin d→ℝ) (δ : ℝ) (y : ℤ) (z : Fin d→ℤ) (hz : z U.chart=0) :
    renSampleCellCorner b (U.productOrigin o) δ (U.productPoint y z)=
      renSampleCellCorner b 0 δ z+(o U.chart+δ*(y:ℝ)) • b U.chart := by
  apply b.repr.injective
  ext i
  unfold renSampleCellCorner
  rw [map_add,map_smul]
  change b.repr (renGraphLift b (RenGraphNetTube.gridPoint (U.productOrigin o) δ (U.productPoint y z))) i=
    b.repr (renGraphLift b (RenGraphNetTube.gridPoint 0 δ z)) i+(o U.chart+δ*(y:ℝ))*b.repr (b U.chart) i
  rw [renGraphLift_coord,renGraphLift_coord,b.repr_self]
  by_cases hi : i=U.chart
  · subst i
    simp [RenGraphNetTube.productPoint,RenGraphNetTube.productOrigin,RenGraphNetTube.gridPoint,hz]
  · simp [RenGraphNetTube.productPoint,RenGraphNetTube.productOrigin,RenGraphNetTube.gridPoint,hi]

theorem renGraph_productPoint_norm
    (b : OrthonormalBasis (Fin d) ℝ E) (U : RenGraphNetTube d)
    (o : Fin d→ℝ) (δ : ℝ) (y : ℤ) (z : Fin d→ℤ) (hz : z U.chart=0)
    (By Bx : ℝ) (hy : |o U.chart+δ*(y:ℝ)|≤By)
    (hx : ‖renSampleCellCorner b 0 δ z‖≤Bx) :
    ‖renSampleCellCorner b (U.productOrigin o) δ (U.productPoint y z)‖≤By+Bx := by
  rw [renGraph_productPoint_corner b U o δ y z hz]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one]
  linarith

/-- Every actual active tube has bounded physical intercept from its
original point hit and bounded slope, not from an artificial parameter
box condition on unrelated tubes. -/
theorem renGraph_hit_intercept_bound
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d→ℝ) (δ C B : ℝ)
    (p : Fin d→ℤ) (t : RenGraphNetTube d)
    (hB : ‖renSampleCellCorner b o δ p‖≤B)
    (hs : ∀ i,|t.sl δ i|≤1)
    (hhit : t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) :
    ∀ i,|t.it δ i|≤2*B+C*δ := by
  let x := RenGraphNetTube.gridPoint o δ p
  have hx (i : Fin d) : |x i|≤B := by
    rw [←renGraphLift_coord b x i]
    exact ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr (renGraphLift b x)) i :
      |b.repr (renGraphLift b x) i|≤‖b.repr (renGraphLift b x)‖).trans_eq
       (b.repr.norm_map (renGraphLift b x))).trans hB
  intro i
  have hh := hhit i
  change |x i-(t.sl δ i*x t.chart+t.it δ i)|≤C*δ at hh
  have hprod : |t.sl δ i*x t.chart|≤B := by
    rw [abs_mul]
    simpa using mul_le_mul (hs i) (hx t.chart) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h1 := abs_sub (x i) (t.sl δ i*x t.chart)
  have h2 := abs_sub (x i-t.sl δ i*x t.chart) (x i-(t.sl δ i*x t.chart+t.it δ i))
  rw [show x i-t.sl δ i*x t.chart-(x i-(t.sl δ i*x t.chart+t.it δ i))=t.it δ i by ring] at h2
  linarith [hx i]

end
end Falconer
