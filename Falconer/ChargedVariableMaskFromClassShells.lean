import Falconer.ActualChargedTransfer
import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.ActualOuterPhysicalFourier
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal symmDiff
namespace Falconer
noncomputable section
/-- The concrete class masks themselves give the actual changing
weighted masked-shell law; no unweighted or differently normalized
law is substituted for the analytic input. -/
theorem charged_variable_mask_from_class_shells
    {X I J : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] (hm : m univ≤1)
    (D : X→ℝ) (hD : Measurable D)
    (classes : ℕ→Finset I) (C : ℕ→I→Set X)
    (hC : ∀ n i, i∈classes n→MeasurableSet (C n i))
    (hCdis : ∀ n i, i∈classes n→∀ j, j∈classes n→i≠j→Disjoint (C n i) (C n j))
    (ν : ℕ→I→Measure X) [∀ n i,IsFiniteMeasure (ν n i)]
    (hν : ∀ n i, i∈classes n→m.restrict (C n i)=ENNReal.ofReal ((m (C n i)).toReal) • ν n i)
    (rect : ℕ→Finset J) (G : ℕ→J→Set X)
    (hG : ∀ n j,j∈rect n→MeasurableSet (G n j))
    (hGdis : ∀ n i,i∈rect n→∀ j,j∈rect n→i≠j→Disjoint (G n i) (G n j))
    (good : ℕ→Set X) (hgood : ∀ n,MeasurableSet (good n))
    (S : ℕ→Set X) (hgoodS : ∀ n,good n⊆S n)
    (mask : ℕ→I→X→ℝ≥0∞) (hmask : ∀ n i,i∈classes n→Measurable (mask n i))
    (hmask1 : ∀ n i,i∈classes n→∀ x,mask n i x≤1)
    (hplateau : ∀ n x,x∈good n→∃ i∈classes n,x∈C n i∧mask n i x=1)
    (nθ : ℕ) {c d : ℝ} (hc : 0<c) (hd : c≤d)
    (hSupport : ∀ᵐ x ∂m,D x∈Icc c d)
    (A B e γ ξ : ℝ) (hA : 0≤A) (hB : 0≤B) (he : 0<e) (hξ : 2*ξ<γ)
    (hRate : ∀ n:ℕ,let ΓN := ⋃ j∈rect (n+1),G (n+1) j
      m (ΓN\good (n+1))≤ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hrect : ∀ n : ℕ, ((rect (n+1)).card:ℝ)≤((2:ℝ)^(n+1))^ξ)
    (hShell : ∀ n : ℕ, ∀ i∈classes (n+1), ∀ j∈rect (n+1),
      let R := (2:ℝ)^(n+1)
      let law := ((ν (n+1) i).withDensity ((G (n+1) j).indicator
        (fun x=>ENNReal.ofReal (clippedPhysicalDistanceWeight nθ c d (D x))*mask (n+1) i x))).map D
      (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
        ENNReal.ofReal (B*R^(-γ))) :
    ActualVariablePreparedMaskShell m D nθ (fun n=>⋃ j∈rect n,G n j) S := by
  classical
  let ΓN := fun n => ⋃ j∈rect n,G n j
  let Θ := fun n => chargedClassMask (classes n) (C n) (mask n)
  have hΓN : ∀ n,MeasurableSet (ΓN n) := fun n => (rect n).measurableSet_biUnion (hG n)
  have hΘ : ∀ n,Measurable (Θ n) := fun n => chargedClassMask_measurable _ _ _ (hC n) (hmask n)
  have hΘ1 : ∀ n x,Θ n x≤1 := fun n x=>chargedClassMask_le_one _ _ _ (hCdis n) (hmask1 n) x
  have hΘG : ∀ n x,x∈good n→Θ n x=1 :=
    fun n x hx => chargedClassMask_plateau _ _ _ (hCdis n) x (hplateau n x hx)
  let w := clippedPhysicalDistanceWeight nθ c d
  have HW := clippedPhysicalDistanceWeight_properties nθ hc hd
  let W := c^(-(nθ:ℝ)/2)
  have hW0 : 0≤W := by positivity
  let w' := fun x:X=>ENNReal.ofReal (w (D x))
  have hw' : Measurable w' := (HW.1.comp hD).ennreal_ofReal
  have hW : ∀ x,w' x≤ENNReal.ofReal W := fun x=>ENNReal.ofReal_le_ofReal ((HW.2.2.1 (D x)).2)
  let mw n := (m.restrict (ΓN n)).withDensity w'
  have hEq (N:ℕ) : mw N=(m.restrict (ΓN N)).withDensity (fun x=>ENNReal.ofReal ((D x)^(-(nθ:ℝ)/2))) := by
    apply withDensity_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hSupport] with p hp
    change ENNReal.ofReal (clippedPhysicalDistanceWeight nθ c d (D p))=_
    rw [HW.2.2.2 (D p) hp]
  have hloss (N : ℕ) : mw N (good N)ᶜ≤ENNReal.ofReal W*m (ΓN N\good N) := by
    have hcmp : mw N ≤ ENNReal.ofReal W • m.restrict (ΓN N) := by
      rw [←withDensity_const]
      exact withDensity_mono (Eventually.of_forall hW)
    refine (hcmp _).trans_eq ?_
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hgood N).compl]
    rw [inter_comm]
    rfl
  let C₀ := max W (W*A)
  have hC₀ : 0≤C₀ := hW0.trans (le_max_left _ _)
  refine ⟨good,fun N=>⟨hgood N,hgoodS N⟩,Θ,hΘ,hΘ1,hΘG,C₀,e,B,γ-2*ξ,hC₀,he,hB,sub_pos.mpr hξ,?_,?_⟩
  · intro N
    rw [←hEq N]
    refine (hloss N).trans ?_
    cases N with
    | zero =>
      have hle : m (ΓN 0\good 0)≤1 := (measure_mono (subset_univ _)).trans hm
      calc
        _≤ENNReal.ofReal W*1 := mul_le_mul_left' hle _
        _≤_ := by
          simp only [mul_one,pow_zero,Real.one_rpow]
          exact ENNReal.ofReal_le_ofReal (show W ≤ max W (W*A) from le_max_left _ _)
    | succ n =>
      refine (mul_le_mul_left' (hRate n) _).trans ?_
      rw [←ENNReal.ofReal_mul hW0]
      exact ENNReal.ofReal_le_ofReal (by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro n
    dsimp only
    let R := (2:ℝ)^(n+1)
    let τ := (m.withDensity ((ΓN (n+1)).indicator (fun x=>w' x*Θ (n+1) x))).map D
    have heq : m.withDensity ((ΓN (n+1)).indicator (fun x=>w' x*Θ (n+1) x))=
      (mw (n+1)).withDensity (Θ (n+1)) := by
      dsimp [mw]
      rw [←withDensity_mul _ hw' (hΘ _),withDensity_indicator (hΓN _)]
      rfl
    rw [←hEq (n+1),←heq]
    let law (i:I) (j:J) := ((ν (n+1) i).withDensity ((G (n+1) j).indicator
      (fun x=>w' x*mask (n+1) i x))).map D
    let weights (i:I) := (m (C (n+1) i)).toReal
    -- Only occupied class/rectangle labels are used; outside labels
    -- may be defined as zero to ensure a uniform finite-measure instance.
    let law' (i:I) (j:J) := if i∈classes (n+1) then law i j else 0
    haveI : ∀ i j,IsFiniteMeasure (law' i j) := by
      classical
      intro i j
      by_cases hi : i∈classes (n+1)
      · dsimp [law',law]
        rw [if_pos hi]
        letI : IsFiniteMeasure ((ν (n+1) i).withDensity ((G (n+1) j).indicator
          (fun x=>w' x*mask (n+1) i x))) :=
          charged_bounded_density_finite _ _ _ ENNReal.ofReal_lt_top (fun x=>
            (indicator_le_self _ _ x).trans ((mul_le_of_le_one_right (zero_le _) (hmask1 _ _ hi x)).trans (hW x)))
        infer_instance
      · dsimp [law']
        rw [if_neg hi]
        infer_instance
    have hτ : τ=∑ i∈classes (n+1),ENNReal.ofReal (weights i) • ∑ j∈rect (n+1),law' i j := by
      have H := charged_class_rectangle_law_eq m D hD (classes (n+1)) (C (n+1)) (hC _)
        (fun i=>ENNReal.ofReal (weights i)) (ν (n+1)) (hν _) w' hw' (mask (n+1)) (hmask _)
        (rect (n+1)) (G (n+1)) (hG _) (hGdis _)
      change τ=∑ i∈classes (n+1),ENNReal.ofReal (weights i) • ∑ j∈rect (n+1),law i j at H
      rw [H]
      apply Finset.sum_congr rfl
      intro i hi
      simp [law',hi]
    have Hmass := charged_original_class_weights m hm (classes (n+1)) (C (n+1)) (hC _) (hCdis _)
    have Hshell := charged_class_rectangle_measure_shell
      (volume.restrict (Icc (R/2) (2*R))) (classes (n+1)) (fun _=>rect (n+1))
      weights (fun _ _=>ENNReal.toReal_nonneg) Hmass law' (rect (n+1)).card
      (ENNReal.ofReal (B*R^(-γ))) (fun _ _=>le_rfl) (fun i hi j hj=>by
        change (∫⁻ r in Icc (R/2) (2*R),‖spatialMeasureFourier (law' i j) r‖ₑ^2)≤_
        simp only [law',if_pos hi,← ofReal_norm_eq_enorm,← ENNReal.ofReal_pow (norm_nonneg _)]
        exact hShell n i hi j hj)
    change (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier τ r‖^2))≤_
    rw [hτ]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
    refine Hshell.trans ?_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (Nat.cast_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hr : 0<R := by dsimp [R]; positivity
    have hk : ((rect (n+1)).card:ℝ)≤R^ξ := hrect n
    calc
      _ ≤ (R^ξ)^2*(B*R^(-γ)) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) (by positivity)
      _ = _ := by
        have hpow : (R^ξ)^2 = R^(2*ξ) := by
          rw [← Real.rpow_mul_natCast hr.le ξ 2]
          norm_num <;> ring
        rw [hpow]
        calc
          R^(2*ξ)*(B*R^(-γ)) = B*(R^(2*ξ)*R^(-γ)) := by ring
          _ = B*R^(-(γ-2*ξ)) := by rw [← Real.rpow_add hr]; congr 2 <;> ring
end
end Falconer
