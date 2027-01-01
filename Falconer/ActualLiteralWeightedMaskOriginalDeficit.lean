import Falconer.ActualOuterPhysicalFourier
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- A true compact positive distance on the prepared coarse relation
bounds the weighted mask deficit from below by a fixed original mass
multiple. This is the exact measure used by literal outer filtering. -/
theorem actualLiteral_weighted_mask_original_deficit
    {X:Type*} [MeasurableSpace X]
    (m:Measure X) (D:X→ℝ)
    (Γ:Set X) (Gs:ℕ→Set X) (hG:∀ N,MeasurableSet (Gs N))
    (nθ:ℕ) {a b:ℝ} (ha:0<a) (hab:a≤b)
    (hSupp:∀ᵐ p ∂m.restrict Γ,D p∈Icc a b)
    (K rate:ℝ)
    (hRate:∀ N,((m.restrict Γ).withDensity (fun p=>ENNReal.ofReal ((D p)^(-(nθ:ℝ)/2)))) (Gs N)ᶜ≤
      ENNReal.ofReal (K*((2:ℝ)^N)^(-rate))) :
    ∀ N,m (Γ\Gs N)≤ENNReal.ofReal ((b^(-(nθ:ℝ)/2))⁻¹*K*((2:ℝ)^N)^(-rate)) := by
  let mr:=m.restrict Γ
  let w:=clippedPhysicalDistanceWeight nθ a b
  let wmin:=b^(-(nθ:ℝ)/2)
  have HW:=clippedPhysicalDistanceWeight_properties nθ ha hab
  let mw:=mr.withDensity (fun p=>ENNReal.ofReal (w (D p)))
  have hEq : mw=mr.withDensity (fun p=>ENNReal.ofReal ((D p)^(-(nθ:ℝ)/2))) := by
    apply withDensity_congr_ae
    filter_upwards [hSupp] with p hp
    change ENNReal.ofReal (clippedPhysicalDistanceWeight nθ a b (D p))=_
    rw [HW.2.2.2 (D p) hp]
  have hcmp : ENNReal.ofReal wmin • mr≤ mw := by
    rw [←withDensity_const]
    exact withDensity_mono (Eventually.of_forall (fun p=>ENNReal.ofReal_le_ofReal ((HW.2.2.1 (D p)).1)))
  have hmin : 0<wmin:=HW.2.1
  have hmin' : ENNReal.ofReal wmin≠0 := (ENNReal.ofReal_pos.mpr hmin).ne'
  have hmul : (ENNReal.ofReal wmin)⁻¹*ENNReal.ofReal wmin=1 :=
    ENNReal.inv_mul_cancel hmin' ENNReal.ofReal_ne_top
  have hinv : (ENNReal.ofReal wmin)⁻¹=ENNReal.ofReal wmin⁻¹ :=
    (ENNReal.ofReal_inv_of_pos hmin).symm
  intro N
  have hx : m (Γ\Gs N)=mr (Gs N)ᶜ := by
    rw [Measure.restrict_apply (hG N).compl,inter_comm]
    rfl
  rw [hx]
  calc
    _=(ENNReal.ofReal wmin)⁻¹*(ENNReal.ofReal wmin*mr (Gs N)ᶜ) := by rw [←mul_assoc,hmul,one_mul]
    _≤(ENNReal.ofReal wmin)⁻¹*mw (Gs N)ᶜ := mul_le_mul_left' (hcmp _) _
    _≤_ := by
      rw [hEq]
      refine (mul_le_mul_left' (hRate N) _).trans_eq ?_
      rw [hinv,←ENNReal.ofReal_mul (inv_nonneg.mpr hmin.le)]
      congr 1
      ring
end
end Falconer
