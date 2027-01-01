import Falconer.PlateActualTangentFamily
import Falconer.PlateReverseRay
import Falconer.PlateActualGridBand
import Falconer.PlateTransverseRows
import Falconer.PlateActualKernel
import Falconer.PlateActualTransverse
import Falconer.PlateTransverseEvents
import Falconer.PlateReverseCluster

open Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- The actual correction is the inverse of the actual partial Log
derivative at a point of their common smooth inverse collar. -/
theorem plateEvent_actual_inverse
    (Exp Log : E × E → E) (S T : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ 1 Exp S) (hLog : ContDiffOn ℝ 1 Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (p : E × E) (hp : p ∈ T) :
    ∃ D : E ≃L[ℝ] E,
      D.toContinuousLinearMap = plateActualSpatialD Log p ∧
      D.symm.toContinuousLinearMap = plateExpCorrection Exp Log p := by
  let A := plateLogTargetDerivative Log p
  let C := plateExpCorrection Exp Log p
  have hac : A*C=1 := plateLogExp_correction Exp Log S T hS hT hExp hLog hr hl p hp
  have hsurj : Function.Surjective A.toLinearMap := by
    intro v
    refine ⟨C v,?_⟩
    exact congrArg (fun f : E →L[ℝ] E => f v) hac
  let L := (LinearEquiv.ofBijective A.toLinearMap
      ⟨LinearMap.injective_iff_surjective.mpr hsurj,hsurj⟩).toContinuousLinearEquiv
  have heq : L.toContinuousLinearMap = A := by ext; rfl
  refine ⟨L,heq,?_⟩
  ext v
  change L.symm v = C v
  apply L.injective
  rw [L.apply_symm_apply]
  change v = A (C v)
  exact (congrArg (fun f : E →L[ℝ] E => f v) hac).symm

/-- A coordinate grid's actual tangent labels have the specified exact
rank and measurable orthogonal projection. The inverse norm is uniform
over all stage indices and all plane labels. -/
theorem plateActualEventLabels
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Exp Log : E × E → E) (S T K : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ 1 Exp S) (hLog : ContDiffOn ℝ 1 Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (hK : IsCompact K) (hKT : K ⊆ T)
    (hbox : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, (coord.symm x,coord.symm y) ∈ K)
    (k : ℕ) :
    ∃ M > (0:ℝ),
      ∃ V : PlateEventLabel d d {H : Submodule ℝ E // Module.finrank ℝ H = k} →
        (Fin d → ℝ) → {H : Submodule ℝ E // Module.finrank ℝ H = k},
      ∃ label : PlateEventLabel d d {H : Submodule ℝ E // Module.finrank ℝ H = k} →
        (Fin d → ℝ) → E →L[ℝ] E,
        (∀ i, Measurable (label i)) ∧
        (∀ i y, label i y = plateOrthProj (V i y).1) ∧
        (∀ i y, label i y = plateAmbientProj (V i y).1) ∧
        (∀ i y, y ∈ D.carrier →
          ∃ A : E ≃L[ℝ] E,
            A.toContinuousLinearMap = plateActualSpatialD Log
              (coord.symm (C.descend i.1).origin,coord.symm y) ∧
            ‖A.symm.toContinuousLinearMap‖ ≤ M ∧
            label i y = plateOrthProj (plateActualTangent i.2.1.1 A) ∧
            (V i y).1 = plateActualTangent i.2.1.1 A) := by
  classical
  have hCcont := (plateExpCorrection_continuousOn Exp Log S T hS hExp hLog.continuousOn
    (fun p hp => (hr p hp).1)).mono hKT
  obtain ⟨m,hm⟩ := hK.bddAbove_image hCcont.norm
  let M := max 1 m
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hbound : ∀ p ∈ K, ‖plateExpCorrection Exp Log p‖ ≤ M :=
    fun p hp => (hm (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  let pair := fun (i : PlateEventLabel d d {H : Submodule ℝ E // Module.finrank ℝ H = k})
      (y : Fin d → ℝ) => (coord.symm (C.descend i.1).origin,coord.symm y)
  have hpair (i) (y) (hy : y ∈ D.carrier) : pair i y ∈ K :=
    hbox _ (C.descend_subset i.1 (C.descend i.1).origin_mem) _ hy
  let W := fun i y => LinearMap.ker ((1-plateLogPlaneProjection i.2.1.1)*
      plateLogTargetDerivative Log (pair i y)).toLinearMap
  have hrank (i) (y) (hy : y ∈ D.carrier) : Module.finrank ℝ (W i y) = k :=
    (plateActualLogKernel_finrank i.2.1.1 Exp Log S T hS hT hExp hLog hr hl
      (pair i y) (hKT (hpair i y hy))).trans i.2.1.2
  let V : PlateEventLabel d d {H : Submodule ℝ E // Module.finrank ℝ H = k} →
      (Fin d → ℝ) → {H : Submodule ℝ E // Module.finrank ℝ H = k} := fun i y => if hy : y ∈ D.carrier then ⟨W i y,hrank i y hy⟩ else i.2.1
  let label := fun i y => plateOrthProj (V i y).1
  refine ⟨M,hM,V,label,?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · intro i
    obtain ⟨_,_,_,L,hLm,hLeq⟩ := plateActualTangentFamily K hK id continuousOn_id
      (fun _ => plateLogPlaneProjection i.2.1.1) continuousOn_const
      (fun _ _ => plateLogPlaneProjection_idempotent _) Exp Log S T hS hT hExp hLog hr hl hKT
    have hD : MeasurableSet D.carrier := by
      have he : D.carrier = ⋂ j : Fin d, (fun x : Fin d → ℝ => x j) ⁻¹' Ico (D.origin j) (D.origin j + D.side) := by
        ext x; simp [carrier]
      rw [he]
      exact MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Ico
    have hpm : Measurable (pair i) :=
      measurable_const.prodMk coord.symm.continuous.measurable
    have hme : Measurable (D.carrier.piecewise (fun y => L (pair i y)) (fun _ => plateOrthProj i.2.1.1)) :=
      (hLm.comp hpm).piecewise hD measurable_const
    convert hme using 1
    ext y
    by_cases hy : y ∈ D.carrier
    · simp only [label,V,dif_pos hy,Set.piecewise,if_pos hy]
      rw [hLeq _ (hpair i y hy)]
      rfl
    · simp [label,V,hy]
  · intro i y hy
    obtain ⟨A,hA,hAc⟩ := plateEvent_actual_inverse Exp Log S T hS hT hExp hLog hr hl
      (pair i y) (hKT (hpair i y hy))
    have hW : W i y = plateActualTangent i.2.1.1 A := by
      dsimp [W,plateActualSpatialD,plateActualTangent,plateActualNormal,plateLogTargetDerivative] at hA ⊢
      rw [← hA,plateKernelProjection_same_normal]
      rfl
    refine ⟨A,hA,by rw [hAc]; exact hbound _ (hpair i y hy),?_,?_⟩
    · simp only [label,V,dif_pos hy,hW]
    · simp only [V,dif_pos hy,hW]

/-- The ambient movement from a whole-cell point to its actual row
origin is uniformly O(2^-n), even when the grid uses the maximum norm
and the geometry uses the Hilbert norm. -/
theorem plateEvent_row_shift (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (a : PlateAddr d) (x : Fin d → ℝ) (hx : x ∈ (C.descend a).carrier)
    (n : ℕ) (ha : a.length = n) :
    dist (coord.symm x) (coord.symm (C.descend a).origin) ≤
      max 1 (‖coord.symm.toContinuousLinearMap‖ * C.side)/2^n := by
  have h := (C.descend a).dist_le_side hx (C.descend a).origin_mem
  rw [descend_side,ha] at h
  rw [dist_eq_norm,← map_sub]
  calc
    _ ≤ ‖coord.symm.toContinuousLinearMap‖ * ‖x - (C.descend a).origin‖ :=
      coord.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖coord.symm.toContinuousLinearMap‖ * (C.side/2^n) :=
      mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at h) (norm_nonneg _)
    _ = (‖coord.symm.toContinuousLinearMap‖ * C.side)/2^n := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The compact collar's actual reversed-ray estimate applies to
whole-cell events with the true representative kernel label. -/
theorem plateEvent_actual_radial_residual
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) (k n : ℕ) (i : PlateEventLabel d d
      {H : Submodule ℝ E // Module.finrank ℝ H = k}) (ha : i.1.length = n)
    (V : Submodule ℝ E) (x y : Fin d → ℝ)
    (hxy : (y,x) ∈ plateEventRelation C D i)
    (hV : V = LinearMap.ker (i.2.1.1ᗮ.orthogonalProjection.comp
      (fderiv ℝ (fun q => Log (coord.symm (C.descend i.1).origin,q)) (coord.symm y))).toLinearMap)
    {L B : ℝ} (hB : 0 ≤ B) (hb : ‖i.2.1.1ᗮ.orthogonalProjection
      (Log (coord.symm (C.descend i.1).origin,coord.symm y))‖ ≤ B/2^n)
    (hrow : ∀ r : ℝ,
      dist (coord.symm y,coord.symm x) (coord.symm y,coord.symm (C.descend i.1).origin) ≤ r →
      ‖i.2.1.1ᗮ.orthogonalProjection
        (Log (coord.symm (C.descend i.1).origin,coord.symm y))‖ ≤ B*r →
      let v := ‖Log (coord.symm y,coord.symm x)‖⁻¹ • Log (coord.symm y,coord.symm x)
      ‖v - ((LinearMap.ker (i.2.1.1ᗮ.orthogonalProjection.comp
        (fderiv ℝ (fun q => Log (coord.symm (C.descend i.1).origin,q)) (coord.symm y))).toLinearMap).orthogonalProjection v : E)‖ ≤ L*r) :
    let v := plateGridUnitLog (fun p => Log (coord.symm p.1,coord.symm p.2)) y x
    ‖v - plateAmbientProj V v‖ ≤ L*(max 1 (‖coord.symm.toContinuousLinearMap‖ * C.side)/2^n) := by
  have hs := plateEvent_row_shift C coord i.1 x hxy.2 n ha
  have hdist : dist (coord.symm y,coord.symm x) (coord.symm y,coord.symm (C.descend i.1).origin) ≤
      max 1 (‖coord.symm.toContinuousLinearMap‖ * C.side)/2^n := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact hs
  have hband : ‖i.2.1.1ᗮ.orthogonalProjection
      (Log (coord.symm (C.descend i.1).origin,coord.symm y))‖ ≤
      B*(max 1 (‖coord.symm.toContinuousLinearMap‖ * C.side)/2^n) := by
    apply hb.trans
    calc
      _ = B*(1/2^n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) hB
  rw [hV]
  exact hrow _ hdist hband

end
end FrostmanCube
end Falconer
