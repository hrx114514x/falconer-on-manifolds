import Falconer.RadialCollarCoordinateLipschitz
import Falconer.RadialMiddleParentBox
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Original ambient Frostman ball growth transfers quantitatively
to the exact coordinate pushforward used by the radial mesh. -/
theorem radial_coordinate_frostman
    (coord : E≃L[ℝ] (Fin d→ℝ)) (μ : Measure E)
    {s K : ℝ} (hK : 0≤K)
    (hF : ∀ y r, 0<r → μ (closedBall y r)≤ENNReal.ofReal (K*r^s)) :
    ∀ y r, 0<r → (μ.map coord) (closedBall y r)≤
      ENNReal.ofReal ((K*(max 1 ‖coord.symm.toContinuousLinearMap‖)^s)*r^s) := by
  let L := max 1 ‖coord.symm.toContinuousLinearMap‖
  have hL : 0<L := zero_lt_one.trans_le (le_max_left _ _)
  intro y r hr
  rw [Measure.map_apply coord.continuous.measurable isClosed_closedBall.measurableSet]
  have hsub : coord ⁻¹' closedBall y r ⊆ closedBall (coord.symm y) (L*r) := by
    intro x hx
    rw [mem_closedBall]
    change dist (coord x) y≤r at hx
    calc
      _ = dist (coord.symm (coord x)) (coord.symm y) := by rw [coord.symm_apply_apply]
      _ ≤ ‖coord.symm.toContinuousLinearMap‖*dist (coord x) y := by
        rw [dist_eq_norm,dist_eq_norm,←map_sub]
        exact ContinuousLinearMap.le_opNorm coord.symm.toContinuousLinearMap _
      _ ≤ L*r := mul_le_mul (le_max_right _ _) hx dist_nonneg hL.le
  refine (measure_mono hsub).trans ((hF _ _ (mul_pos hL hr)).trans_eq ?_)
  rw [Real.mul_rpow hL.le hr.le,mul_assoc]

/-- A genuine half-open coordinate cube lying in a physical small ball
has controlled side length relative to that chart's operator norm.
The estimate uses two literal interior grid points, not a hypothetical
cube diameter upper bound run backwards. -/
theorem radial_coordinate_cube_side_from_ball
    (C : FrostmanCube d) (coord : E≃L[ℝ] (Fin d→ℝ)) (hd : 0<d)
    (x₀ : E) (δ : ℝ) (hδ : 0≤δ)
    (hC : ∀ x∈C.carrier,coord.symm x∈closedBall x₀ δ) :
    C.side≤4*‖coord.toContinuousLinearMap‖*δ := by
  let j : Fin d := ⟨0,hd⟩
  let x := C.origin
  let y : Fin d→ℝ := fun i=>C.origin i+C.side/2
  have hx : x∈C.carrier := C.origin_mem
  have hy : y∈C.carrier := by
    intro i
    dsimp [y]
    have h := C.pos
    constructor <;> linarith
  have hdist : dist (coord.symm x) (coord.symm y)≤2*δ := by
    have ha := mem_closedBall.mp (hC x hx)
    have hb := mem_closedBall.mp (hC y hy)
    have ht := dist_triangle (coord.symm x) x₀ (coord.symm y)
    rw [dist_comm x₀ (coord.symm y)] at ht
    linarith
  have hupper : ‖x-y‖≤‖coord.toContinuousLinearMap‖*(2*δ) := by
    have hnorm : ‖x-y‖≤‖coord.toContinuousLinearMap‖*‖coord.symm x-coord.symm y‖ := by
      have hh := ContinuousLinearMap.le_opNorm coord.toContinuousLinearMap (coord.symm x-coord.symm y)
      simpa using hh
    rw [dist_eq_norm] at hdist
    exact hnorm.trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hlower : C.side/2≤‖x-y‖ := by
    have H := norm_le_pi_norm (x-y) j
    change ‖x j-y j‖≤_ at H
    rw [Real.norm_eq_abs] at H
    have he : x j-y j= -(C.side/2) := by dsimp [x,y]; ring
    rw [he,abs_neg,abs_of_nonneg (div_nonneg C.pos.le (by norm_num))] at H
    exact H
  linarith
/-- Choose one physical radius a priori for the fixed coordinate
equivalence so every original grid root in that radius satisfies the
strict scaled-support hypothesis used by the actual Ren middle step. -/
theorem radial_coordinate_small_root
    (coord : E≃L[ℝ] (Fin d→ℝ)) (hd : 0<d) (x₀ : E) :
    ∃ δ>0,∀ C : FrostmanCube d,
      (∀ x∈C.carrier,coord.symm x∈closedBall x₀ δ) →
      ‖coord.symm.toContinuousLinearMap‖*C.side<1 := by
  let A := max 1 ‖coord.toContinuousLinearMap‖
  let B := max 1 ‖coord.symm.toContinuousLinearMap‖
  have hA : 0<A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  let δ := 1/(8*A*B)
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro C hC
  have hs := radial_coordinate_cube_side_from_ball C coord hd x₀ δ hδ.le hC
  calc
    _ ≤ ‖coord.symm.toContinuousLinearMap‖*(4*‖coord.toContinuousLinearMap‖*δ) :=
      mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ ≤ B*(4*A*δ) := by
      apply mul_le_mul (le_max_right _ _) _ (by positivity) hB.le
      gcongr
      exact le_max_right _ _
    _ = 1/2 := by dsimp [δ]; field_simp [hA.ne',hB.ne']; ring
    _ < 1 := by norm_num
end
end FrostmanCube
end Falconer
