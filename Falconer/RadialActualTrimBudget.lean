import Falconer.RadialActualContactBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! All original light-child and thin-class witness deletions on the
fixed mesh have a common power-small loss. The fixed label count
removes any need for subexponential mesh cardinality arguments. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
variable {d : ℕ}

def radialFixedMeshBad (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (lam : ℝ) (N K : ℕ) : Set (Fin d → ℝ) :=
  C.radialAncestorBad μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N ∪
    C.radialFixedLabelDensityBad μ lam N K

theorem radialFixedMeshBad_measurable (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) (lam : ℝ) (N K : ℕ) :
    MeasurableSet (C.radialFixedMeshBad μ lam N K) := by
  apply (C.radialAncestorBad_measurable _ _ _).union
  unfold radialFixedLabelDensityBad
  exact C.radialClassDensityBad_measurable _ _ _ (fun l => C.radialOriginalClass_measurable _ _ _ _ _ l) _ _

theorem radialFixedMeshBad_mass (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0 < lam) (N K B : ℕ) (hN : 0 < N) (hK : 0 < K)
    (hB : (d:ℝ)+lam ≤ (B:ℝ)*lam) :
    μ (C.radialFixedMeshBad μ lam N K) ≤
      ENNReal.ofReal ((((N:ℝ)+1)^2+((B+1:ℕ)^(K+1):ℝ)*((N:ℝ)+1))*
        ((2:ℝ)^N)^(-lam)) := by
  let R := (2:ℝ)^N
  let ε := ENNReal.ofReal (R^(-lam))
  have h1 := C.radialAncestorBad_mass μ ε N
  rw [hroot,mul_one] at h1
  have h2 := C.radialOriginalClassDensityBad_bound μ hroot lam N hN lam hlam
    (radialFixedDepthMesh N K) (radialFixedDepthMesh_le N K hK) B hB
  have h2' : μ (C.radialFixedLabelDensityBad μ lam N K) ≤
      (↑((B+1)^(K+1)):ℝ≥0∞) * ((N+1:ℕ):ℝ≥0∞) * ε := by
    simpa [radialFixedLabelDensityBad,radialFixedDepthMesh_length,ε,R] using h2
  calc
    _ ≤ μ (C.radialAncestorBad μ ε N) + μ (C.radialFixedLabelDensityBad μ lam N K) :=
      measure_union_le _ _
    _ ≤ ((N+1:ℕ):ℝ≥0∞)^2*ε +
        (↑((B+1)^(K+1)):ℝ≥0∞)*((N+1:ℕ):ℝ≥0∞)*ε := add_le_add h1 h2'
    _ = _ := by
      rw [← add_mul]
      simp only [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      dsimp [ε,R]
      rw [← ENNReal.ofReal_mul (by positivity)]
      norm_cast

/-- The finite polynomial factor in the original witness cost is
eventually absorbed by half the reserved power, uniformly in N. -/
theorem radialFixedMesh_polynomial_absorb {lam : ℝ} (hlam : 0 < lam)
    (L : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((N:ℝ)+1)^2+(L:ℝ)*((N:ℝ)+1))*((2:ℝ)^N)^(-lam) ≤
        ((2:ℝ)^N)^(-lam/2) := by
  let a := (2:ℝ)^(lam/2)
  let A := 4+2*(L:ℝ)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have hAp : 0 < A := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 ha
  have hsmall := ht.eventually (gt_mem_nhds (show (0:ℝ)<1/A by positivity))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hsmall
  refine ⟨max N₀ 1,fun N hN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (le_max_right N₀ 1).trans hN
  have hN0 := (le_max_left N₀ 1).trans hN
  have hh := hN₀ N hN0
  have haN : 0 < a^N := pow_pos (zero_lt_one.trans ha) _
  have hsmall' : A*(N:ℝ)^2 ≤ a^N := by
    have hh' := (div_lt_iff₀ haN).mp hh
    have hmul := mul_le_mul_of_nonneg_left hh'.le hAp.le
    calc
      _ ≤ A*(1/A*a^N) := hmul
      _ = _ := by field_simp
  have hp : ((N:ℝ)+1)^2+(L:ℝ)*((N:ℝ)+1) ≤ A*(N:ℝ)^2 := by
    dsimp [A]
    nlinarith [mul_nonneg (sub_nonneg.mpr hN1) (show 0 ≤ (N:ℝ)+1 by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (show 0 ≤ (N:ℝ)^2-(N:ℝ) by nlinarith)]
  have he : a^N * ((2:ℝ)^N)^(-lam) = ((2:ℝ)^N)^(-lam/2) := by
    rw [show a = (2:ℝ)^(lam/2) from rfl,← Real.rpow_natCast ((2:ℝ)^(lam/2)) N,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) N,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ)<2),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  calc
    _ ≤ a^N*((2:ℝ)^N)^(-lam) := mul_le_mul_of_nonneg_right (hp.trans hsmall') (by positivity)
    _ = _ := he

theorem radialFixedMeshBad_eventual (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0 < lam) (K B : ℕ) (hK : 0 < K)
    (hB : (d:ℝ)+lam ≤ (B:ℝ)*lam) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      μ (C.radialFixedMeshBad μ lam N K) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-lam/2)) := by
  obtain ⟨N₀,hN₀⟩ := radialFixedMesh_polynomial_absorb hlam ((B+1)^(K+1))
  refine ⟨max 1 N₀,fun N hN => ?_⟩
  exact (C.radialFixedMeshBad_mass μ hroot hlam N K B
    (zero_lt_one.trans_le ((le_max_left _ _).trans hN)) hK hB).trans
    (ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hN₀ N ((le_max_right _ _).trans hN)))

end
end FrostmanCube
end Falconer
