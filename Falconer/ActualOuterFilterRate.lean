import Falconer.ActualChargedClassRemoval
import Falconer.ActualFiniteScaleExtension
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section

/-- The positive plate-limit and cap-deletion exponent is independent
of the analytic smoothing slack. The original class discards and the
two finite families of bad tests cost only a smaller positive power.
This is precisely the rate in the original quantitative transfer. -/
theorem actual_outer_filter_rate {R c σ : ℝ} (hR : 1≤R) (hc : 0<c) (hσ : 0<σ)
    (K : ℝ≥0∞) (hK : K<⊤)
    (geom di dj η η' : ℝ≥0∞) (I J Ndesc : ℕ)
    (hgeom : geom≤K*ENNReal.ofReal (R^(-c)))
    (hdi : di≤ENNReal.ofReal (R^(-σ/2))) (hdj : dj≤ENNReal.ofReal (R^(-σ/2)))
    (hη : η≤ENNReal.ofReal (R^(-σ))) (hη' : η'≤ENNReal.ofReal (R^(-σ)))
    (hI : (I:ℝ)≤R^(σ/4)) (hJ : (J:ℝ)≤R^(σ/4)) (hD : (Ndesc:ℝ)≤R^(σ/4)) :
    geom+di+dj+(J:ℝ≥0∞)*Ndesc*η+(I:ℝ≥0∞)*Ndesc*η'≤
      ENNReal.ofReal ((K.toReal+5)*R^(-min c (σ/2))) := by
  let e := min c (σ/2)
  have he₁ : e≤c := min_le_left _ _
  have he₂ : e≤σ/2 := min_le_right _ _
  have hgeom' := hgeom.trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith : -c≤ -e))) K)
  have hclass := charged_class_test_power_loss hR hσ.le I J Ndesc Ndesc hI hJ hD hD
    di dj 0 η η' hdi hdj (zero_le _) hη hη'
  simp only [zero_add] at hclass
  have hclass' := hclass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith : -σ/2≤ -e)) (by norm_num : 0≤(5:ℝ))))
  calc
    _ = geom+(di+dj+(J:ℝ≥0∞)*Ndesc*η+(I:ℝ≥0∞)*Ndesc*η') := by ac_rfl
    _ ≤ K*ENNReal.ofReal (R^(-e))+ENNReal.ofReal (5*R^(-e)) := add_le_add hgeom' hclass'
    _ = _ := by
      rw [←ENNReal.ofReal_toReal hK.ne,←ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      dsimp [e]
      ring

end
end Falconer
