import Falconer.RadialMiddleNumeric
import Falconer.RadialContactMinima

/-! One common collection of contact and loss exponents is chosen
before all scales and both orientations. Preliminary trim loss is
smaller than the middle cap gain by design. -/
namespace Falconer
noncomputable section

theorem radialActual_common_loss_parameters {s t q d c η : ℝ}
    (hq : 0≤q) (hqt : q<t) (hts : t<s) (hsd : s≤d)
    (hc : 0<c) (hη : 0<η) (hηc : η≤c/1000) :
    ∃ h lam ε β err : ℝ, 0<h ∧ h<radialContactH s t q d ∧
      0<radialContactA s t d ∧ 0<lam ∧ 0<ε ∧ 0<β ∧ 0<err ∧
      β≤lam/2 ∧ 11*lam≤η*h/4 ∧ ε+β≤η*h/4 ∧ β≤η*h/4 ∧
      lam≤(c*h/20)/400 ∧ ε≤(c*h/20)/16 ∧
      err≤(c*h/20)/32 ∧ err≤(s-t)/4 := by
  have hd : 0<d := by linarith
  have hspos : 0<s-t := sub_pos.mpr hts
  have htpos : 0<t-q := sub_pos.mpr hqt
  have hA : 0<radialContactA s t d := by unfold radialContactA; positivity
  have hH : 0<radialContactH s t q d := by unfold radialContactH; positivity
  let h := radialContactH s t q d/2
  let lam := η*h/44
  let ε := η*h/8
  let β := lam/2
  let err := min ((c*h/20)/64) ((s-t)/8)
  have hh : 0<h := by dsimp [h]; positivity
  have hηhc := mul_le_mul_of_nonneg_right hηc hh.le
  have hηh : 0≤η*h := by positivity
  refine ⟨h,lam,ε,β,err,hh,by dsimp [h]; linarith,hA,by positivity,by positivity,by positivity,
    lt_min (by positivity) (by positivity),le_rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [lam]; linarith
  · dsimp [ε,β,lam]; linarith
  · dsimp [β,lam]; linarith
  · dsimp [lam]; linarith
  · dsimp [ε]; linarith
  · have he := min_le_left ((c*h/20)/64) ((s-t)/8)
    exact he.trans (by linarith [mul_pos hc hh])
  · exact (min_le_right _ _).trans (by linarith)

end
end Falconer
