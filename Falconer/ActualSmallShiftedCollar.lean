import Falconer.ShiftedIntrinsicCollars
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace Topology
namespace Falconer
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
variable {Q : M→E→ℝ}

theorem exists_small_shiftedIntrinsicMetricCollar_of_positive_pullback {z : M}
    {U : Set E} {ε : ℝ} (hε : 0<ε)
    (hU : IsOpen U) (h0 : chartAt E z z ∈ U)
    (hchart : U ⊆ (chartAt E z).target)
    (G : E → E →L[ℝ] E) (hG : ContinuousOn G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ C : ShiftedIntrinsicMetricCollar Q, C.z = z ∧ C.center = chartAt E z z ∧ C.scale = 1 ∧ C.G = G ∧ C.r ≤ ε ∧ z ∈ C.carrier := by
  obtain ⟨a,ha,hab⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let R := min (a/2) ε
  let r := R/4
  have hR : 0 < R := lt_min (half_pos ha) hε
  have hr : 0 < r := by dsimp [r]; positivity
  have hRU : closedBall (chartAt E z z) R ⊆ U := fun x hx =>
    hab (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self ha))))
  obtain ⟨m,hm,B,hB,hb⟩ := coordinateMetricSpeed_bounds_of_compact_positive
    (isCompact_closedBall (chartAt E z z) R) (hG.mono hRU) (fun x hx => hp x (hRU hx))
  let C : ShiftedIntrinsicMetricCollar Q :=
    { z := z, center := chartAt E z z, R := R, r := r, m := m, B := B, scale := 1,
      hr := hr, hsmall := by dsimp [r]; linarith,
      hm := hm, hB := hB, hs := zero_lt_one, hR := hRU.trans hchart,
      G := G, hG := hG.mono hRU, hb := hb,
      hpull := fun u hu v => by simpa using hpull u (hRU hu) v }
  refine ⟨C,rfl,rfl,rfl,rfl,?_,?_⟩
  · change r≤ε
    exact (div_le_self hR.le (by norm_num)).trans (min_le_right _ _)
  · change z ∈ (chartAt E z).symm '' ball (chartAt E z z) r
    refine ⟨chartAt E z z,mem_ball_self hr,?_⟩
    exact (chartAt E z).left_inv (mem_chart_source E z)

end Falconer
