import Falconer.SmoothPatchRetained

/-! Removing the gaps between tested dyadic scales: arbitrary cap
centers and radii down to the requested mesh are controlled by the
same retained original sections. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem smoothPatch_retained_all_radius
    (μ : Measure X) [IsProbabilityMeasure μ] (π : Y × X → H)
    (A : Set X) (B : Set Y) (R S σ : ℝ) (N : ℕ)
    (hR : 1 ≤ R) (hS : 0 ≤ S) (hσ : 0 ≤ σ)
    (y : Y) (v : H) (q : ℝ) (hq : 0 < q)
    (hmesh : (2:ℝ)^(-(N:ℝ)) ≤ q) :
    μ {x | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧ dist (π (y,x)) v ≤ q} ≤
      ENNReal.ofReal ((4:ℝ)^S*R^(σ/2)*q^S) := by
  by_cases hlarge : (1:ℝ)/2 < q
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [measure_univ,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : 1 ≤ R^(σ/2) := Real.one_le_rpow hR (by positivity)
    have h₂ : 1 ≤ (4*q)^S := Real.one_le_rpow (by linarith) hS
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hq.le] at h₂
    calc
      1 = 1*1 := by ring
      _ ≤ (4^S*q^S)*R^(σ/2) := mul_le_mul h₂ h₁ (by norm_num) (by positivity)
      _ = _ := by ring
  · have hq₂ : 0 < 2*q := by positivity
    have hbase : 1 ≤ (2*q)⁻¹ := (one_le_inv₀ hq₂).mpr (by linarith)
    obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near hbase (by norm_num : (1:ℝ) < 2)
    have hnn : n < N := by
      by_contra! h
      have hp : (2:ℝ)^N ≤ 2^n := pow_le_pow_right₀ (by norm_num) h
      have hmesh' : ((2:ℝ)^N)⁻¹ ≤ q := by
        rw [←Real.rpow_natCast,←Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
        exact hmesh
      have hh := mul_le_mul_of_nonneg_right (hp.trans hlo) hq₂.le
      rw [inv_mul_cancel₀ hq₂.ne'] at hh
      have hqN : 1 ≤ (2:ℝ)^N*q := by
        have := mul_le_mul_of_nonneg_left hmesh' (by positivity : 0 ≤ (2:ℝ)^N)
        simpa [mul_inv_cancel₀ (by positivity : (2:ℝ)^N ≠ 0)] using this
      nlinarith
    have hn := Finset.mem_range.mpr hnn
    let r := (2:ℝ)^(-(n:ℝ))
    have hr : r = ((2:ℝ)^n)⁻¹ := by dsimp [r]; rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
    have hqr : q ≤ r/2 := by
      rw [hr]
      have hh := (le_inv_comm₀ (by positivity : 0 < (2:ℝ)^n) hq₂).mp hlo
      linarith
    have hrq : r ≤ 4*q := by
      rw [hr]
      -- hhi : (2*q)⁻¹ < 2^(n+1); equivalently 1/2^(n+1) < 2*q.
      have h' : ((2:ℝ)^(n+1))⁻¹ < 2*q := by
        exact (inv_lt_comm₀ hq₂ (by positivity : 0 < (2:ℝ)^(n+1))).mp hhi
      rw [pow_succ,mul_inv_rev] at h'
      linarith
    refine (measure_mono (show
      {x | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧ dist (π (y,x)) v ≤ q} ⊆
      {x | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧ dist (π (y,x)) v ≤ r/2}
      from fun x hx => ⟨hx.1,hx.2.trans hqr⟩)).trans ?_
    refine (smoothPatch_retained_cap μ π A B R S σ N n hn y v).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change R^(σ/2)*r^S ≤ _
    calc
      _ ≤ R^(σ/2)*(4*q)^S := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hrq hS) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hq.le]; ring
end Falconer
