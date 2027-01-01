import Falconer.RenHeRatioGap

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators Pointwise
open Classical

/-- If the ratio set never encounters a gap of size η when advanced by a
fixed generated increment h, its elements actually cover a bounded
interval at scale h+η. This is a finite-step arithmetic alternative, not a
sum-product conclusion by itself. -/
theorem renHe_ratio_increment_density (P : Finset ℝ) {h η : ℝ}
    (hη : 0≤η) (hh : η<h)
    (h0 : (0:ℝ)∈renHeRatios P)
    (hadvance : ∀ r∈renHeRatios P, 0≤r → r≤1 →
      ∃ t∈renHeRatios P, |(r+h)-t|≤η) :
    ∀ v∈Icc (0:ℝ) 1, ∃ r∈renHeRatios P, |v-r|≤h+η := by
  intro v hv
  let R := {r∈renHeRatios P | 0≤r ∧ r≤v}
  have hR : R.Nonempty := ⟨0,h0,le_rfl,hv.1⟩
  have hb : BddAbove R := ⟨v,fun r hr=>hr.2.2⟩
  by_contra hfail
  let M := sSup R
  have hM0 : 0≤M := le_csSup hb ⟨h0,le_rfl,hv.1⟩
  have hMv : M≤v := csSup_le hR (fun r hr=>hr.2.2)
  have hmpos : 0<h-η := sub_pos.mpr hh
  obtain ⟨r,hr,hrM⟩ := exists_lt_of_lt_csSup hR
    (show M-(h-η)/2 < M by linarith)
  obtain ⟨hrRat,hr0,hrv⟩ := hr
  have hnot : ¬ |v-r|≤h+η := fun ha=>hfail ⟨r,hrRat,ha⟩
  have hvGap : h+η < v-r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hrv)] at hnot
    exact lt_of_not_ge hnot
  obtain ⟨t,htRat,ht⟩ := hadvance r hrRat hr0 (hrv.trans hv.2)
  have ht0 : 0≤t := by linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have htv : t≤v := by linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have htM : t≤M := le_csSup hb ⟨htRat,ht0,htv⟩
  linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

/-- The exact finite ratio set contains zero once two distinct sample
points are available. -/
theorem renHe_ratios_zero (P : Finset ℝ) {y y' : ℝ}
    (hy:y∈P) (hy':y'∈P) (hne:y≠y') :
    (0:ℝ)∈renHeRatios P := by
  exact ⟨y,hy,y,hy,y,hy,y',hy',hne,by simp⟩

/-- Actual gap-or-density alternative: either ratios are h+η dense on
[0,1] or a specific genuine ratio with denominator from original P
admits a gap at its generated translate. Combined with the preceding
lemma this yields quadratic separated ring-image expansion in the gap
case. -/
theorem renHe_ratio_gap_or_dense (P : Finset ℝ) {h η : ℝ} (hη : 0≤η)
    (hh : η<h) (h0 : (0:ℝ)∈renHeRatios P) :
    (∀ v∈Icc (0:ℝ) 1,∃ r∈renHeRatios P, |v-r|≤h+η) ∨
      ∃ r∈renHeRatios P, 0≤r ∧ r≤1 ∧ ∀ z∈renHeRatios P, η < |(r+h)-z| := by
  by_cases hadv : ∀ r∈renHeRatios P, 0≤r → r≤1 →
      ∃ t∈renHeRatios P, |(r+h)-t|≤η
  · exact Or.inl (renHe_ratio_increment_density P hη hh h0 hadv)
  · push_neg at hadv
    exact Or.inr hadv

end
end Falconer
