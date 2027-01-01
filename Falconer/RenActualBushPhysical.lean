import Falconer.RenActualBushBridge
import Falconer.RenGramWitness
import Falconer.RenActualCanonical

/-! A rounded graph-form tube has a genuine Euclidean/Hilbert line
with a canonical unit direction. Every original representative, and
indeed every point of an incident occupied half-open cell, lies in a
fixed-dimensional enlarged physical tube around that line. -/
namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace BigOperators

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Real Hilbert lift of the max-norm coordinate vector. -/
def renGraphLift (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d → ℝ) : E :=
  ∑ i, x i • b i

theorem renGraphLift_coord (b : OrthonormalBasis (Fin d) ℝ E)
    (x : Fin d → ℝ) (j : Fin d) : b.repr (renGraphLift b x) j = x j := by
  rw [b.repr_apply_apply]
  simp [renGraphLift,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]

theorem renGraphLift_repr (b : OrthonormalBasis (Fin d) ℝ E) (x : E) :
    renGraphLift b (fun j => b.repr x j) = x := b.sum_repr x

theorem renGraphLift_add (b : OrthonormalBasis (Fin d) ℝ E) (x y : Fin d → ℝ) :
    renGraphLift b (x+y) = renGraphLift b x+renGraphLift b y := by
  simp [renGraphLift,add_smul,Finset.sum_add_distrib]

theorem renGraphLift_sub (b : OrthonormalBasis (Fin d) ℝ E) (x y : Fin d → ℝ) :
    renGraphLift b (x-y) = renGraphLift b x-renGraphLift b y := by
  simp [renGraphLift,sub_smul,Finset.sum_sub_distrib]

theorem renGraphLift_smul (b : OrthonormalBasis (Fin d) ℝ E) (t : ℝ) (x : Fin d → ℝ) :
    renGraphLift b (t • x) = t • renGraphLift b x := by
  simp [renGraphLift,mul_smul,Finset.smul_sum]

theorem renGraphLift_zero (b : OrthonormalBasis (Fin d) ℝ E) :
    renGraphLift b 0 = 0 := by simp [renGraphLift]

/-- The conversion from coordinate error to physical Hilbert error
has only a fixed dimension cost. -/
theorem renGraphLift_coord_bound (b : OrthonormalBasis (Fin d) ℝ E)
    (x : Fin d → ℝ) {e : ℝ} (he : 0 ≤ e) (h : ∀ i, |x i| ≤ e) :
    ‖renGraphLift b x‖ ≤ (d:ℝ)*e := by
  unfold renGraphLift
  calc
    _ ≤ ∑ i : Fin d, ‖x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, e := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one]
      exact h i
    _ = _ := by simp

theorem renGraphLift_norm_bound (b : OrthonormalBasis (Fin d) ℝ E) (x : Fin d → ℝ) :
    ‖renGraphLift b x‖ ≤ (d:ℝ)*‖x‖ := by
  apply renGraphLift_coord_bound b x (norm_nonneg _)
  intro i
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

namespace RenGraphNetTube

/-- True unit direction of the graph-rounded line. -/
def physicalAxis (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (T : RenGraphNetTube d) : E :=
  renUnit (renGraphLift b (T.sl δ))

def physicalAnchor (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (T : RenGraphNetTube d) : E :=
  renGraphLift b (T.it δ)

theorem physicalRawAxis_ne_zero (b : OrthonormalBasis (Fin d) ℝ E)
    (δ : ℝ) (T : RenGraphNetTube d) : renGraphLift b (T.sl δ) ≠ 0 := by
  intro h
  have h' := renGraphLift_coord b (T.sl δ) T.chart
  rw [h,map_zero] at h'
  simp [sl] at h'

theorem physicalAxis_unit (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ)
    (T : RenGraphNetTube d) : ‖T.physicalAxis b δ‖ = 1 :=
  renUnit_norm (physicalRawAxis_ne_zero b δ T)

theorem physicalRawAxis_eq (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ)
    (T : RenGraphNetTube d) :
    renGraphLift b (T.sl δ) = ‖renGraphLift b (T.sl δ)‖ • T.physicalAxis b δ := by
  unfold physicalAxis renUnit
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (physicalRawAxis_ne_zero b δ T)),one_smul]

/-- A lifted true graph-strip point belongs to the actual unit-axis
tube about its lifted intercept. The width loss is (2d), uniform
in the mesh and chart, with no normalized slope denominator loss. -/
theorem physical_hit (b : OrthonormalBasis (Fin d) ℝ E) (δ e : ℝ)
    (he : 0 ≤ e) (T : RenGraphNetTube d) (x : Fin d → ℝ)
    (hx : T.hit δ e x) :
    renGraphLift b x ∈ renAnchorTube (T.physicalAxis b δ) (T.physicalAnchor b δ) (2*(d:ℝ)*e) := by
  let s := T.sl δ
  let c := T.it δ
  let v := renGraphLift b s
  let a := renGraphLift b c
  let w := T.physicalAxis b δ
  have hw : ‖w‖ = 1 := physicalAxis_unit b δ T
  let z := x - (x T.chart • s + c)
  have hz : ‖renGraphLift b z‖ ≤ (d:ℝ)*e := by
    apply renGraphLift_coord_bound b z he
    intro j
    change |x j-(x T.chart*T.sl δ j+T.it δ j)| ≤ e
    rw [mul_comm]
    exact hx j
  have hLift : renGraphLift b z = renGraphLift b x-a-(x T.chart) • v := by
    simp only [z,renGraphLift_sub,renGraphLift_add,renGraphLift_smul,v,a]
    abel
  have haxis : v = ‖v‖ • w := physicalRawAxis_eq b δ T
  have hzero : renPerpendicular w ((x T.chart) • v) = 0 := by
    rw [haxis,smul_smul,renPerpendicular_on_axis _ _ hw]
  have hEq : renPerpendicular w (renGraphLift b x-a) = renPerpendicular w (renGraphLift b z) := by
    rw [hLift,← renPerpendicular_sub w (renGraphLift b x-a) ((x T.chart) • v),hzero,sub_zero]
  change ‖renPerpendicular w (renGraphLift b x-a)‖ ≤ _
  rw [hEq]
  exact (renPerpendicular_norm w (renGraphLift b z) hw.le).trans (by linarith)

/-- Any true point in an incident coordinate cell belongs to the actual
Hilbert unit-axis tube, enlarging only by the coordinate mesh width. -/
theorem physical_cell_hit (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (T : RenGraphNetTube d) (z : Fin d → ℤ) (x : E)
    (hAddr : renBushAddress o δ (fun j => b.repr x j) = z)
    (hHit : T.hit δ (C*δ) (gridPoint o δ z)) :
    x ∈ renAnchorTube (T.physicalAxis b δ) (T.physicalAnchor b δ)
      (2*(d:ℝ)*(C+1)*δ) := by
  let y := renGraphLift b (gridPoint o δ z)
  let w := T.physicalAxis b δ
  let a := T.physicalAnchor b δ
  have hw : ‖w‖ = 1 := physicalAxis_unit b δ T
  have hy : y ∈ renAnchorTube w a (2*(d:ℝ)*(C*δ)) :=
    physical_hit b δ (C*δ) (by positivity) T _ hHit
  have hdist : ‖x-y‖ ≤ (d:ℝ)*δ := by
    have hh := renBushAddress_near hδ o (fun j => b.repr x j)
    rw [hAddr] at hh
    have H := renGraphLift_norm_bound b (gridPoint o δ z-(fun j => b.repr x j))
    rw [renGraphLift_sub,renGraphLift_repr,norm_sub_rev] at H
    exact H.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  change ‖renPerpendicular w (x-a)‖ ≤ _
  have hd := renPerpendicular_sub w (x-a) (y-a)
  rw [show x-a-(y-a)=x-y by abel] at hd
  have hh := norm_add_le (renPerpendicular w (x-a)-renPerpendicular w (y-a))
    (renPerpendicular w (y-a))
  rw [sub_add_cancel,hd] at hh
  have hr := renPerpendicular_norm w (x-y) hw.le
  change ‖renPerpendicular w (y-a)‖ ≤ _ at hy
  linarith

/-- A single fixed graph tag gives one physical tube covering every
incident actual half-open cell. This is the set inclusion needed when
integrating the multilinear expression over disjoint occupied cells. -/
theorem physical_cell_subset (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (T : RenGraphNetTube d) (z : Fin d → ℤ)
    (hHit : T.hit δ (C*δ) (gridPoint o δ z)) :
    {x : E | renBushAddress o δ (fun j => b.repr x j) = z} ⊆
      renAnchorTube (T.physicalAxis b δ) (T.physicalAnchor b δ)
        (2*(d:ℝ)*(C+1)*δ) :=
  fun _ hx => physical_cell_hit b o hδ hC T z _ hx hHit

end RenGraphNetTube
end
end Falconer
