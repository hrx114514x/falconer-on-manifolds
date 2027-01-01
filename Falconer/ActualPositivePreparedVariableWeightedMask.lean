import Falconer.ActualPositivePreparedShell
import Falconer.ActualOuterPhysicalFourier
open Set MeasureTheory Filter
open scoped ENNReal symmDiff
namespace Falconer
noncomputable section
/-- The tested masked shell follows the actual changing coarse relation,
not the fixed plate limit. The good set is the full-test subset of the
original cap-filtered set; the loss here is weighted in that exact
coarse law. -/
def ActualVariablePreparedMaskShell {X : Type*} [MeasurableSpace X]
    (m : Measure X) (D : X→ℝ) (nθ : ℕ) (ΓN G : ℕ→Set X) : Prop :=
  ∃ K : ℕ→Set X,(∀ N,MeasurableSet (K N) ∧ K N⊆G N) ∧
  ∃ mask : ℕ→X→ℝ≥0∞,(∀ N,Measurable (mask N)) ∧
    (∀ N x,mask N x≤1) ∧ (∀ N x,x∈K N→mask N x=1) ∧
  ∃ C e H γ : ℝ,0≤C ∧ 0<e ∧ 0≤H ∧ 0<γ ∧
    (∀ N,(((m.restrict (ΓN N)).withDensity
      (fun x=>ENNReal.ofReal ((D x)^(-(nθ:ℝ)/2)))) (K N)ᶜ)≤
      ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) ∧
    (∀ n:ℕ,let R := (2:ℝ)^(n+1)
      let τ := (((m.restrict (ΓN (n+1))).withDensity
        (fun x=>ENNReal.ofReal ((D x)^(-(nθ:ℝ)/2)))).withDensity (mask (n+1))).map D
      (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier τ r‖^2))≤
        ENNReal.ofReal (H*R^(-γ)))

/-- The actual changing plate family feeds the common original AC
transfer: clip the true radial weight only off the common compact
distance range, then pay unweighted mass loss with its positive
minimum, together with the genuine plate tail. -/
theorem actual_positive_prepared_of_variable_weighted_mask
    {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (Γ rel : Set X) (hΓ : MeasurableSet Γ) (hpos : 0 < m (Γ ∩ rel))
    (ΓN G : ℕ→Set X) (hΓN : ∀ N,MeasurableSet (ΓN N))
    (hG : ∀ N,G N⊆ΓN N)
    (c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (hTail : ∀ N,m (Γ ∆ ΓN N)≤ENNReal.ofReal (B*((2:ℝ)^N)^(-c)))
    (D : X→ℝ) (hD : Measurable D) (nθ : ℕ)
    {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hSupp : ∀ᵐ x ∂m.restrict Γ,D x∈Icc a b)
    (hSuppN : ∀ N,∀ᵐ x ∂m.restrict (ΓN N),D x∈Icc a b)
    (hMask : ActualVariablePreparedMaskShell m D nθ ΓN G) :
    ActualPositivePreparedShell m D rel := by
  let w := clippedPhysicalDistanceWeight nθ a b
  let wmin := b^(-(nθ:ℝ)/2)
  let wmax := a^(-(nθ:ℝ)/2)
  have HW := clippedPhysicalDistanceWeight_properties nθ ha hab
  let mw (N:ℕ) := (m.restrict (ΓN N)).withDensity (fun p=>ENNReal.ofReal (w (D p)))
  have hwm : Measurable (fun p=>ENNReal.ofReal (w (D p))) := (HW.1.comp hD).ennreal_ofReal
  have hEq (N:ℕ) : mw N=(m.restrict (ΓN N)).withDensity (fun p=>ENNReal.ofReal ((D p)^(-(nθ:ℝ)/2))) := by
    apply withDensity_congr_ae
    filter_upwards [hSuppN N] with p hp
    change ENNReal.ofReal (clippedPhysicalDistanceWeight nθ a b (D p))= _
    rw [HW.2.2.2 (D p) hp]
  obtain ⟨K,hK,mask,hmask,hmask1,hplateau,C,e,H,γ,hC,he,hH,hγ,hRate,hShell⟩ := hMask
  let p := min c e
  have hp : 0<p := lt_min hc he
  refine ⟨Γ,hΓ,hpos,ΓN,K,(fun N=>⟨hΓN N,(hK N).1,(hK N).2.trans (hG N)⟩),w,HW.1,wmin,wmax,
    HW.2.1,(fun y=>(HW.2.2.1 y).1),(fun y=>(HW.2.2.1 y).2),mask,hmask,hmask1,hplateau,
    a,b,B+wmin⁻¹*C,H,p,γ,add_nonneg hB (mul_nonneg (inv_nonneg.mpr HW.2.1.le) hC),hH,hp,hγ,hSupp,?_,?_⟩
  · intro n
    let N := n+1
    have hcmp : ENNReal.ofReal wmin • (m.restrict (ΓN N)) ≤ mw N := by
      rw [←withDensity_const]
      exact withDensity_mono (Eventually.of_forall (fun x=>ENNReal.ofReal_le_ofReal ((HW.2.2.1 (D x)).1)))
    have hmin : 0<wmin := HW.2.1
    have hmin' : ENNReal.ofReal wmin≠0 := (ENNReal.ofReal_pos.mpr hmin).ne'
    have hmul : (ENNReal.ofReal wmin)⁻¹ * ENNReal.ofReal wmin=1 :=
      ENNReal.inv_mul_cancel hmin' ENNReal.ofReal_ne_top
    have hinv : (ENNReal.ofReal wmin)⁻¹=ENNReal.ofReal wmin⁻¹ :=
      ENNReal.ofReal_inv_of_pos hmin |>.symm
    have hbound : m (ΓN N \ K N)≤ENNReal.ofReal ((wmin⁻¹*C)*((2:ℝ)^N)^(-e)) := by
      have hx : m (ΓN N \ K N)=(m.restrict (ΓN N)) (K N)ᶜ := by
        rw [Measure.restrict_apply (hK N).1.compl]
        rw [inter_comm]
        rfl
      rw [hx]
      calc
        _=(ENNReal.ofReal wmin)⁻¹*(ENNReal.ofReal wmin*(m.restrict (ΓN N)) (K N)ᶜ) := by rw [←mul_assoc,hmul,one_mul]
        _≤(ENNReal.ofReal wmin)⁻¹*mw N (K N)ᶜ := mul_le_mul_left' (hcmp _) _
        _≤_ := by
          rw [hEq N]
          refine (mul_le_mul_left' (hRate N) _).trans_eq ?_
          rw [hinv,←ENNReal.ofReal_mul (inv_nonneg.mpr hmin.le)]
          congr 1
          ring
    have hbase : (1:ℝ)≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
    have hpc : ((2:ℝ)^N)^(-c)≤((2:ℝ)^N)^(-p) :=
      Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_left _ _))
    have hpe : ((2:ℝ)^N)^(-e)≤((2:ℝ)^N)^(-p) :=
      Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_right _ _))
    change m (Γ ∆ ΓN N)+m (ΓN N \ K N)≤_
    calc
      _≤ENNReal.ofReal (B*((2:ℝ)^N)^(-c))+ENNReal.ofReal ((wmin⁻¹*C)*((2:ℝ)^N)^(-e)) :=
        add_le_add (hTail N) hbound
      _≤ENNReal.ofReal (B*((2:ℝ)^N)^(-p))+ENNReal.ofReal ((wmin⁻¹*C)*((2:ℝ)^N)^(-p)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpc hB))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpe (mul_nonneg (inv_nonneg.mpr hmin.le) hC)))
      _=_ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  · intro n
    let N := n+1
    have heq : m.withDensity ((ΓN N).indicator (fun x=>ENNReal.ofReal (w (D x))*mask N x))=
        (mw N).withDensity (mask N) := by
      dsimp [mw]
      rw [←withDensity_mul _ hwm (hmask N)]
      rw [withDensity_indicator (hΓN N)]
      rfl
    rw [heq,hEq N]
    exact hShell n
end
end Falconer
