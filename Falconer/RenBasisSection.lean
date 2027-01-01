import Falconer.RenBasisGeom
import Falconer.RenFinnerGlobal

/-! Actual cross-section measure of a nonorthogonal fixed basis tube:
the axial length two cancels before applying Finner. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 2000000

variable {n : ℕ}

def renBasisSection (w : Fin (n+1) → RenKakeyaSpace (n+1))
    (i : Fin (n+1)) (a : RenKakeyaSpace (n+1)) : Set (Fin n → ℝ) :=
  {z | renBasisMap w (i.insertNth 0 z) ∈ renAnchorTube (w i) a 1}

theorem renBasisSection_measurable (w : Fin (n+1) → RenKakeyaSpace (n+1))
    (i : Fin (n+1)) (a : RenKakeyaSpace (n+1)) :
    MeasurableSet (renBasisSection w i a) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have h : Measurable (fun z : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) (0:ℝ) z) :=
    e.symm.measurable.comp (measurable_const.prodMk measurable_id)
  exact (renAnchorTube_measurable _ _ _).preimage ((renBasisMap_measurable w).comp h)

def renBasisSlab (w a : RenKakeyaSpace (n+1)) : Set (RenKakeyaSpace (n+1)) :=
  renAnchorTube w a 1 ∩ {x | |⟪x-a,w⟫| ≤ 1}

theorem renBasisSlab_measurable (w a : RenKakeyaSpace (n+1)) :
    MeasurableSet (renBasisSlab w a) := by
  apply (renAnchorTube_measurable _ _ _).inter
  exact measurableSet_le ((continuous_id.sub continuous_const).inner continuous_const).abs.measurable measurable_const

theorem renBasisSlab_volume (w a : RenKakeyaSpace (n+1)) (hw : ‖w‖=1) :
    volume (renBasisSlab w a) ≤ (2:ℝ≥0∞)*(4:ℝ≥0∞)^(n+1) := by
  have h := renKakeyaPair_box_volume w a hw 4 (by norm_num) (renBasisSlab w a)
    (fun x hx => by norm_num; exact hx.2)
    (fun x hx => hx.1.trans (by norm_num))
  norm_num at h ⊢
  exact h

theorem renBasisSection_volume (w : Fin (n+1) → RenKakeyaSpace (n+1))
    (i : Fin (n+1)) (a : RenKakeyaSpace (n+1)) (hw : ‖w i‖ = 1)
    (hdet : (renBasisMatrix w).det ≠ 0) :
    volume (renBasisSection w i a) ≤ ENNReal.ofReal |(renBasisMatrix w).det⁻¹| * (4:ℝ≥0∞)^(n+1) := by
  let D := ENNReal.ofReal |(renBasisMatrix w).det⁻¹|
  let S := renBasisSection w i a
  let P := renBasisSlab (w i) a
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hP : MeasurableSet P := renBasisSlab_measurable _ _
  have hS : MeasurableSet S := renBasisSection_measurable _ _ _
  let B : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' (renBasisMap w ⁻¹' P)
  have hB : MeasurableSet B := (hP.preimage (renBasisMap_measurable w)).preimage e.symm.measurable
  have hBvol : volume B = D*volume P := by
    rw [show volume B = volume (renBasisMap w ⁻¹' P) from
      (he.symm e).measure_preimage ((hP.preimage (renBasisMap_measurable w)).nullMeasurableSet)]
    rw [← Measure.map_apply (renBasisMap_measurable w) hP,renBasisMap_volume w hdet,Measure.smul_apply,smul_eq_mul]
  have hinner : ⟪w i,w i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hw]; norm_num
  have hfiber (z : Fin n → ℝ) : (fun s : ℝ => (s,z)) ⁻¹' B =
      if z ∈ S then Icc (-1-⟪renBasisMap w (i.insertNth 0 z)-a,w i⟫)
                            (1-⟪renBasisMap w (i.insertNth 0 z)-a,w i⟫) else ∅ := by
    ext s
    change renBasisMap w (i.insertNth s z) ∈ P ↔ _
    have hax : ⟪renBasisMap w (i.insertNth s z)-a,w i⟫ =
      ⟪renBasisMap w (i.insertNth 0 z)-a,w i⟫+s := by
      rw [renBasisMap_insert,show renBasisMap w (i.insertNth 0 z)+s • w i-a =
        (renBasisMap w (i.insertNth 0 z)-a)+s • w i by abel]
      simp only [inner_add_left,real_inner_smul_left,hinner,mul_one]
    change renBasisMap w (i.insertNth s z) ∈ renAnchorTube (w i) a 1 ∧
      |⟪renBasisMap w (i.insertNth s z)-a,w i⟫| ≤ 1 ↔ _
    rw [renBasisTube_insert w i s z a hw,hax]
    change z ∈ S ∧ _ ↔ _
    by_cases hz : z ∈ S
    · rw [if_pos hz]
      simp only [hz,true_and,abs_le,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    · simp [hz]
  have hBvol' : volume B = (2:ℝ≥0∞)*volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hB]
    simp_rw [hfiber]
    have hv (z : Fin n → ℝ) : (volume : Measure ℝ)
      (if z ∈ S then Icc (-1-⟪renBasisMap w (i.insertNth 0 z)-a,w i⟫)
        (1-⟪renBasisMap w (i.insertNth 0 z)-a,w i⟫) else ∅) =
      S.indicator (fun _ => (2:ℝ≥0∞)) z := by
      by_cases hz : z ∈ S
      · rw [if_pos hz,Real.volume_Icc,Set.indicator_of_mem hz]
        convert ENNReal.ofReal_ofNat 2 using 2 <;> ring
      · rw [if_neg hz,measure_empty,Set.indicator_of_not_mem hz]
    simp_rw [hv]
    rw [lintegral_indicator_const hS]
  have h := renBasisSlab_volume (w i) a hw
  have hle : (2:ℝ≥0∞)*volume S ≤ (2:ℝ≥0∞)*(D*(4:ℝ≥0∞)^(n+1)) := by
    rw [← hBvol',hBvol]
    calc
      _ ≤ D*((2:ℝ≥0∞)*(4:ℝ≥0∞)^(n+1)) := mul_le_mul_left' h D
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_left (by norm_num) (by norm_num)).mp hle

end
end Falconer
