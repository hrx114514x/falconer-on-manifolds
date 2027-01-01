import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! Starting cap estimate of a radial fibre from a short uniformly
Lipschitz curve tube. The geometric tube inclusion is an explicit
input, but the finite cover and its s-1 scaling are proved. -/
open Set Metric MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace Falconer
noncomputable section
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Mesh sample along a unit-time curve. Neither a path parametrization
choice nor a witness selection must be measurable. -/
theorem radialCurve_mesh_cover (γ : ℝ → X) (L : ℝ≥0)
    (hγ : LipschitzOnWith L γ (Icc (0:ℝ) 1)) {n : ℕ} (hn : 0 < n) :
    ∀ t ∈ Icc (0:ℝ) 1, ∃ j ∈ Finset.range (n+1),
      dist (γ t) (γ ((j:ℝ)/n)) ≤ (L:ℝ)/n := by
  intro t ht
  let j := ⌊(n:ℝ)*t⌋₊
  have hx : 0 ≤ (n:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht.1
  have hjlo : (j:ℝ) ≤ (n:ℝ)*t := Nat.floor_le hx
  have hjhi : (n:ℝ)*t < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj : j ≤ n := by
    have h : (j:ℝ) ≤ (n:ℝ) := by
      calc
        (j:ℝ) ≤ (n:ℝ)*t := hjlo
        _ ≤ n := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr ht.2)]
    exact_mod_cast h
  refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩
  have htlo : (j:ℝ)/n ≤ t := (div_le_iff₀ hn').mpr (by simpa [mul_comm] using hjlo)
  have hthi : t-(j:ℝ)/n ≤ 1/n := by
    have h := (lt_div_iff₀ hn').mpr (show t*(n:ℝ)<(j:ℝ)+1 by simpa [mul_comm] using hjhi)
    rw [add_div] at h
    linarith
  have hjmem : (j:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hj)⟩
  calc
    _ ≤ (L:ℝ)*dist t ((j:ℝ)/n) := hγ.dist_le_mul t ht ((j:ℝ)/n) hjmem
    _ ≤ _ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htlo),div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hthi) (NNReal.coe_nonneg L)

/-- An r-tube around the curve is covered by at most ceil(1/r)+1
balls of radius (C+L)r, using complete rather than partial balls. -/
theorem radialCurve_tube_cover (γ : ℝ → X) (L : ℝ≥0)
    (hγ : LipschitzOnWith L γ (Icc (0:ℝ) 1)) {r C : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (n+1:ℝ) ≤ 3/r ∧
      {x : X | ∃ t ∈ Icc (0:ℝ) 1, dist x (γ t) ≤ C*r} ⊆
      ⋃ j ∈ Finset.range (n+1), closedBall (γ ((j:ℝ)/n)) ((C+(L:ℝ))*r) := by
  let n := ⌈r⁻¹⌉₊
  have hnr : r⁻¹ ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 0 < n := by
    have h : 0 < (n:ℝ) := (inv_pos.mpr hr).trans_le hnr
    exact_mod_cast h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hinv : (n:ℝ)⁻¹ ≤ r := (inv_le_iff_one_le_mul₀ hn').mpr (by
    have h := (mul_le_mul_of_nonneg_right hnr hr.le)
    rw [inv_mul_cancel₀ hr.ne'] at h
    simpa [mul_comm] using h)
  have hsize : (n:ℝ)+1 ≤ 3/r := by
    have hceil : (n:ℝ) < r⁻¹+1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hr.le)
    have hrinv : 1 ≤ r⁻¹ := one_le_inv_iff₀.mpr ⟨hr,hr₁⟩
    rw [div_eq_mul_inv]
    linarith
  refine ⟨n,hn,hsize,?_⟩
  rintro x ⟨t,ht,hxt⟩
  obtain ⟨j,hj,hjt⟩ := radialCurve_mesh_cover γ L hγ hn t ht
  apply mem_iUnion.mpr
  refine ⟨j,mem_iUnion.mpr ⟨hj,mem_closedBall.mpr ?_⟩⟩
  calc
    _ ≤ dist x (γ t) + dist (γ t) (γ ((j:ℝ)/n)) := dist_triangle _ _ _
    _ ≤ C*r + (L:ℝ)/(n:ℝ) := add_le_add hxt hjt
    _ ≤ _ := by
      rw [div_eq_mul_inv,add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hinv (NNReal.coe_nonneg L)) _

/-- Frostman control of an actual tube with starting exponent s-1.
The global ball bound is invoked only at the enlarged mesh radius. -/
theorem radialCurve_starting_cap (μ : Measure X) (γ : ℝ → X) (L : ℝ≥0)
    (hγ : LipschitzOnWith L γ (Icc (0:ℝ) 1)) {r C K s : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hCL : 0 < C+(L:ℝ))
    (hF : ∀ x : X, μ (closedBall x ((C+(L:ℝ))*r)) ≤
        ENNReal.ofReal (K*(((C+(L:ℝ))*r)^s)))
    (U : Set X)
    (hU : U ⊆ {x : X | ∃ t ∈ Icc (0:ℝ) 1, dist x (γ t) ≤ C*r}) :
    μ U ≤ ENNReal.ofReal (3*K*(C+(L:ℝ))^s*r^(s-1)) := by
  obtain ⟨n,hn,hnr,hcover⟩ := radialCurve_tube_cover γ L hγ hr hr₁ (C:=C)
  classical
  calc
    _ ≤ μ (⋃ j ∈ Finset.range (n+1), closedBall (γ ((j:ℝ)/n)) ((C+(L:ℝ))*r)) :=
      measure_mono (hU.trans hcover)
    _ ≤ ∑ j ∈ Finset.range (n+1), μ (closedBall (γ ((j:ℝ)/n)) ((C+(L:ℝ))*r)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range (n+1), ENNReal.ofReal (K*(((C+(L:ℝ))*r)^s)) :=
      Finset.sum_le_sum fun j _ => hF _
    _ = ((n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (K*(((C+(L:ℝ))*r)^s)) := by simp [nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (3/r)*ENNReal.ofReal (K*(((C+(L:ℝ))*r)^s)) := by
      apply mul_le_mul_right'
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by simpa using hnr)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hCL.le hr.le, show s-1 = s+(-1) by ring, Real.rpow_add hr,
        Real.rpow_neg hr.le, Real.rpow_one]
      ring


/-- The actual angular fibre is the pushforward of the restriction of
the original opposite measure. The tube covering bound pays no divide
by the mass of a fibre or by a class. -/
theorem radialStartingCap_pushforward
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (G : Set X) (v : X → Y) (hv : Measurable v)
    (center : Y) (γ : ℝ → X) (L : ℝ≥0)
    (hγ : LipschitzOnWith L γ (Icc (0:ℝ) 1))
    {r C K s : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hCL : 0 < C+(L:ℝ))
    (hF : ∀ x : X, μ (closedBall x ((C+(L:ℝ))*r)) ≤
        ENNReal.ofReal (K*(((C+(L:ℝ))*r)^s)))
    (htube : G ∩ v ⁻¹' closedBall center r ⊆
      {x : X | ∃ t ∈ Icc (0:ℝ) 1, dist x (γ t) ≤ C*r}) :
    (Measure.map v (μ.restrict G)) (closedBall center r) ≤
      ENNReal.ofReal (3*K*(C+(L:ℝ))^s*r^(s-1)) := by
  rw [Measure.map_apply hv isClosed_closedBall.measurableSet,
    Measure.restrict_apply (hv isClosed_closedBall.measurableSet),inter_comm]
  exact radialCurve_starting_cap μ γ L hγ hr hr₁ hK hC hCL hF _ htube

/-- The radius enlarged by a fixed geometric constant can exceed one;
the original subprobability bound handles exactly this case. -/
theorem radialStartingCap_large_radius
    (μ : Measure X) (hμ : μ univ ≤ 1)
    {rmin s K ρ : ℝ} (hρ : 0 < ρ) (hρmin : rmin ≤ ρ)
    (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hF : ∀ x : X, ∀ r, rmin ≤ r → r ≤ 1 →
      μ (closedBall x r) ≤ ENNReal.ofReal (K*r^s)) (x : X) :
    μ (closedBall x ρ) ≤ ENNReal.ofReal (K*ρ^s) := by
  by_cases h : ρ ≤ 1
  · exact hF x ρ hρmin h
  · have hp : 1 ≤ ρ^s := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hs
    exact (measure_mono (subset_univ _)).trans (hμ.trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hK hp)))


end
end Falconer
