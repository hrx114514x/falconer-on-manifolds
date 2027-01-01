import Falconer.RadialMiddleCoordinateAngular
import Falconer.RadialMiddleWideCap

/-! Actual normalized bad angular probability has both the cap and
the plane nonconcentration required by the straight-tube theorem.
All losses are measured on the actual relative-depth delta. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem PlateAmbientFamily.coordinate_bad_angular_inputs
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E → E) (R : Set (E×E)) (m : ℕ) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R m omegaVal b)
    (N j k : ℕ) (hN : 0<N) (hk : k≤N)
    (G : Set ((Fin d → ℝ)×E)) (hGm : MeasurableSet G)
    (hG : ∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ P.ΓN N)
    (O : Set (E×E)) (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O)
    (hn : ∀ p ∈ O, Log p ≠ 0)
    (hGO : ∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ O) (z : Fin d → ℝ)
    (B : Set E) (hB : MeasurableSet B)
    {β ε q η h : ℝ} (hβ : β≤η*h/4) (hh : 0≤h) (hη : 0≤η)
    (hgap : h≤((k-j:ℕ):ℝ)/N)
    (hC : P.cap_const ≤ (radialMiddleR N)^(η*h/4))
    (hcapbudget : (radialMiddleR N)^(ε+β) ≤ (radialMiddleDelta j k)^(-η))
    (hcap : ∀ v r, radialMiddleDelta j k ≤ r → r≤1 →
      (ν.restrict (Prod.mk z ⁻¹' G)) {p | radialLogDirection Log (coord.symm z) p ∈ closedBall v r} ≤
        ENNReal.ofReal ((radialMiddleR N)^ε*r^q))
    (hm : ENNReal.ofReal ((radialMiddleR N)^(-β)) ≤ radialOriginalAngularLaw ν G
      (fun p => radialLogBorel Log O (coord.symm p.1,p.2)) z B) :
    let ang := radialOriginalAngularLaw ν G (fun p => radialLogBorel Log O (coord.symm p.1,p.2)) z
    let σ := radialBadAngularLaw ang B
    IsProbabilityMeasure σ ∧ σ (B∩sphere (0:E) 1)ᶜ=0 ∧
      (∀ v r, radialMiddleDelta j k ≤ r → r≤1 →
        σ (closedBall v r) ≤ ENNReal.ofReal ((radialMiddleDelta j k)^(-η)*r^q)) ∧
      ∀ H : Submodule ℝ E, Module.finrank ℝ H = m →
        ∀ r, radialMiddleDelta j k ≤ r → r≤1 →
          σ {v | ‖Hᗮ.orthogonalProjection v‖ ≤ r} ≤
            ENNReal.ofReal ((radialMiddleDelta j k)^(-η)*r^(omegaVal*b)) := by
  let rev := fun p : (Fin d → ℝ)×E => radialLogBorel Log O (coord.symm p.1,p.2)
  let ang := radialOriginalAngularLaw ν G rev z
  let σ := radialBadAngularLaw ang B
  have hR : 0<radialMiddleR N := by unfold radialMiddleR; positivity
  have hb := radialLogAngularLaw_bad_cap ν G hGm coord.symm coord.symm.continuous.measurable
    Log O hO hLog hn z (fun p hp => hGO z p hp) B hB hR (radialMiddleDelta j k) 1 hcap hm
  refine ⟨hb.1,hb.2.1,?_,?_⟩
  · intro v r hr hr1
    have hr0 : 0≤r := ((radialMiddle_numeric_delta (j:=j) hk).1.trans_le hr).le
    exact (hb.2.2 v r hr hr1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcapbudget (by positivity)))
  · intro H hH r hr hr1
    have hδ := radialMiddle_numeric_delta (j:=j) hk
    have hr0 : 0≤r := (hδ.1.trans_le hr).le
    have hrmin : plateScale N ≤ r := by
      have heq : plateScale N=(radialMiddleR N)⁻¹ := by
        unfold radialMiddleR plateScale
        rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
      rw [heq]
      exact hδ.2.2.trans hr
    have hband := P.coordinate_bad_angular_band C D coord μ ν Log R m omegaVal b N G hGm
      hG O hO hLog hn hGO z B hm H hH r hrmin hr1
    have hpay := radialMiddle_numeric_angular_loss (j:=j) (k:=k) hN hh hη hgap hC
      (show (0:ℝ)+β≤η*h/4 by linarith)
    rw [zero_add] at hpay
    apply hband.trans
    rw [Real.rpow_neg hR.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR β),inv_inv,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc,mul_comm ((radialMiddleR N)^β)]
    exact mul_le_mul_of_nonneg_right hpay (by positivity)

end
end FrostmanCube
end Falconer
