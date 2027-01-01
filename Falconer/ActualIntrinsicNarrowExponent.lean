import Falconer.ActualIntrinsicCompactCoordinatePair
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal
namespace Falconer
theorem exists_narrow_nnreal_strict_dimension (d : ℕ) (hd : 2≤d) {D : ℝ≥0∞} (hdim : (d:ℝ≥0∞)/2<D) : ∃ s:ℝ≥0,0<s ∧ (d:ℝ)/2<(s:ℝ) ∧ (s:ℝ)<(d:ℝ)/2+1/2 ∧ (s:ℝ≥0∞)<D := by
  obtain ⟨s₁,hs₁,hs₁dim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hs₁' : (d:ℝ)/2<(s₁:ℝ) := by
    have H' : (((d:ℝ≥0)/2:ℝ≥0):ℝ≥0∞)<(s₁:ℝ≥0∞) := by
      simpa only [ENNReal.coe_div (by norm_num : (2:ℝ≥0)≠0),ENNReal.coe_natCast,ENNReal.coe_ofNat] using hs₁
    have J : (d:ℝ≥0)/2<s₁ := ENNReal.coe_lt_coe.mp H'
    have J' : (((d:ℝ≥0)/2:ℝ≥0):ℝ)<(s₁:ℝ) := NNReal.coe_lt_coe.mpr J
    simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat] using J'
  let s : ℝ≥0 := min ((s₁+(d:ℝ≥0)/2)/2) ((d:ℝ≥0)/2+1/4)
  have hsdef : (s:ℝ)=min (((s₁:ℝ)+(d:ℝ)/2)/2) ((d:ℝ)/2+1/4) := by
    simp [s, NNReal.coe_div]
  have hs : (d:ℝ)/2<(s:ℝ) := by rw [hsdef]; exact lt_min (by linarith) (by linarith)
  have hsUpper : (s:ℝ)<(d:ℝ)/2+1/2 := by
    rw [hsdef]; exact (min_le_right _ _).trans_lt (by linarith)
  have hspos : 0<s := by
    have hd' : (2:ℝ)≤d := by exact_mod_cast hd
    exact_mod_cast (show 0<(s:ℝ) by linarith)
  have hsle : (s:ℝ)≤(s₁:ℝ) := by
    rw [hsdef]; exact (min_le_left _ _).trans (by linarith)
  have hsdim : (s:ℝ≥0∞)<D :=
    (ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hsle)).trans_lt hs₁dim
  exact ⟨s,hspos,hs,hsUpper,hsdim⟩
end Falconer
