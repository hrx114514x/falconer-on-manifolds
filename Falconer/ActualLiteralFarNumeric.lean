import Falconer.ActualDirectionBuffer
import Falconer.ActualNamedDescentFrames
import Falconer.ActualBModelScalePacket

open Set
namespace Falconer
noncomputable section

/-- The actual near/far split retains the manuscript's negative
50σ widening in the mask scale. With current jets (not inherited
normalization), the entire comparable far band has an independent
exponential contraction and large physical distance frequency. -/
theorem actualFar_numeric_uniform_contraction
    (N s l b v : ℕ) (hN : 0<N) (hs : 1≤s)
    (hsep : b+2*max l (10*s)≤v)
    (S c D : ℝ) (hS : 0≤S)
    (hscale : S≤(2:ℝ)^s*directionTestScale ((2:ℝ)^N) ((s:ℝ)/N) l)
    (hc : (2:ℝ)^(-(s:ℝ))≤c) (hD : c/(2:ℝ)^b≤D) :
    (2:ℝ)^(19*s)≤(2:ℝ)^v*D ∧
      4*S^2/((2:ℝ)^v*D)≤(2:ℝ)^(-(s:ℝ)) := by
  let L := max l (10*s)
  have hL₁ : l≤L := le_max_left _ _
  have hL₂ : 10*s≤L := le_max_right _ _
  have hsep' : (b:ℝ)+2*(L:ℝ)≤v := by exact_mod_cast hsep
  have hL₁' : (l:ℝ)≤L := by exact_mod_cast hL₁
  have hL₂' : 10*(s:ℝ)≤L := by exact_mod_cast hL₂
  have hs' : (1:ℝ)≤s := by exact_mod_cast hs
  have he : ((2:ℝ)^N)^(-50*((s:ℝ)/N))=(2:ℝ)^(-50*(s:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
    <;> ring
  have hscale' : S≤(2:ℝ)^((L:ℝ)-9*s) := by
    refine hscale.trans ?_
    unfold directionTestScale
    rw [he,←Real.rpow_add (by norm_num : (0:ℝ)<2),mul_max_of_nonneg _ _ (by positivity)]
    rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply max_le
    · rw [mul_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hfreq : (2:ℝ)^(2*(L:ℝ)-s)≤(2:ℝ)^v*D := by
    calc
      _ ≤ (2:ℝ)^((v:ℝ)-b-s) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2:ℝ)^v*((2:ℝ)^(-(s:ℝ))/(2:ℝ)^b) := by
        rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub (by norm_num : (0:ℝ)<2),
          ←Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hc (by positivity)).trans hD) (by positivity)
  have hp : 0<(2:ℝ)^v*D := (by positivity : 0<(2:ℝ)^(2*(L:ℝ)-s)).trans_le hfreq
  constructor
  · rw [←Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)).trans hfreq
  · apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ 4*((2:ℝ)^((L:ℝ)-9*s))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS hscale' 2) (by norm_num)
      _ = (2:ℝ)^(2+2*((L:ℝ)-9*s)) := by
        rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),
          ←Real.rpow_add (by norm_num : (0:ℝ)<2)]
        push_cast; ring_nf
      _ ≤ (2:ℝ)^(-(s:ℝ))*(2:ℝ)^(2*(L:ℝ)-s) := by
        rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hfreq (by positivity)

end
end Falconer
