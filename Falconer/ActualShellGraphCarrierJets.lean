import Falconer.ActualShellAtoGraph
import Falconer.ActualShellSphereLiftJets

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- The physical separation carrier has exactly unit angular
derivative operator norm, even after conjugating to B's sign. -/
theorem shellGraphCarrier_angular_jet_le (ex : E→H) (ξ : H) (b : E×E→ℂ)
    (x : E) (hb : ContDiff ℝ ∞ (fun q => b (x,q))) (n : ℕ) (w : E) :
    ‖iteratedFDeriv ℝ n (fun q => shellGraphCarrier ex ξ b (x,q)) w‖≤
      ‖iteratedFDeriv ℝ n (fun q => b (x,q)) w‖ := by
  let c := endpointChar ξ (ex x)
  let f := fun q => b (x,q)
  have hcf : ContDiff ℝ ∞ (fun q => c • f q) := hb.const_smul c
  calc
    _ = ‖iteratedFDeriv ℝ n (fun q => c • f q) w‖ :=
      Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left hcf.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _ ≤ _ := by
      rw [iteratedFDeriv_const_smul_apply' (hb.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      exact (norm_smul_le c (iteratedFDeriv ℝ n f w)).trans_eq (by rw [norm_endpointChar,one_mul])

theorem shellGraphCarrier_angular_smooth (ex : E→H) (ξ : H) (b : E×E→ℂ)
    (x : E) (hb : ContDiff ℝ ∞ (fun q => b (x,q))) :
    ContDiff ℝ ∞ (fun q => shellGraphCarrier ex ξ b (x,q)) := by
  change ContDiff ℝ ∞ (fun q => star (endpointChar ξ (ex x)*b (x,q)))
  exact (Complex.conjCLE : ℂ→L[ℝ] ℂ).contDiff.comp
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : E => endpointChar ξ (ex x))).mul hb)

/-- Amplitude normalization for B preserves the original angular
derivative scale: the fixed cost is paid by dividing the symbol,
not by changing the cutoff/tube width. -/
theorem shellGraphCarrier_normalized_jet (ex : E→H) (ξ : H) (b : E×E→ℂ)
    (x : E) (hb : ContDiff ℝ ∞ (fun q => b (x,q))) {C W : ℝ}
    (hC : 0<C) (Wn : ℕ) (w : E)
    (hJ : ‖iteratedFDeriv ℝ Wn (fun q => b (x,q)) w‖≤C*W^Wn) :
    ‖iteratedFDeriv ℝ Wn (fun q => C⁻¹ • shellGraphCarrier ex ξ b (x,q)) w‖≤W^Wn := by
  have h := shellGraphCarrier_angular_smooth ex ξ b x hb
  rw [iteratedFDeriv_const_smul_apply' (h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine (norm_smul_le (C⁻¹:ℝ) (iteratedFDeriv ℝ Wn (fun q => shellGraphCarrier ex ξ b (x,q)) w)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hC)]
  refine (mul_le_mul_of_nonneg_left ((shellGraphCarrier_angular_jet_le ex ξ b x hb Wn w).trans hJ)
    (inv_nonneg.mpr hC.le)).trans_eq ?_
  rw [←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]

end
end Falconer
