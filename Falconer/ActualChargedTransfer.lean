import Falconer.ActualChargedClassFourier
import Falconer.ActualChargedOriginalLp

open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal symmDiff
namespace Falconer
noncomputable section

theorem charged_bounded_density_finite {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] (f : X→ℝ≥0∞)
    (W : ℝ≥0∞) (hW : W<⊤) (hf : ∀x,f x≤W) : IsFiniteMeasure (m.withDensity f) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ((lintegral_mono hf).trans_eq (lintegral_const W)).trans_lt
    (ENNReal.mul_lt_top hW (measure_lt_top _ _))

theorem chargedClassMask_plateau {X I : Type*}
    (s : Finset I) (C : I→Set X) (b : I→X→ℝ≥0∞)
    (hdis : ∀ i∈s,∀ j∈s,i≠j→Disjoint (C i) (C j))
    (x : X) (h : ∃ i∈s,x∈C i ∧ b i x=1) :
    chargedClassMask s C b x=1 := by
  classical
  obtain ⟨i,hi,hx,hb⟩ := h
  unfold chargedClassMask
  rw [Finset.sum_eq_single i]
  · rwa [indicator_of_mem hx]
  · intro j hj hji
    exact indicator_of_not_mem (fun hxj=>Set.disjoint_left.mp (hdis j hj i hi hji) hxj hx) _
  · intro hn
    exact (hn hi).elim

/-- The genuine original quantitative transfer endpoint, with the
actual class and disjoint rectangle shell estimates as analytic input.
Original class masses are the weights, the soft mask is the actual
original classwise mask, the retained full-test pairs are its plateau,
and the original pair-filter approximation controls TV. The final
unweighted original geodesic distance law has Lp density for some p>1.
All remaining difficult shell estimates are explicitly required. -/
theorem charged_original_transfer_from_class_shells
    {X I J : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] (hm : m univ≤1)
    (D : X→ℝ) (hD : Measurable D) (Γ : Set X) (hΓ : MeasurableSet Γ)
    (classes : ℕ→Finset I) (C : ℕ→I→Set X)
    (hC : ∀ n i, i∈classes n→MeasurableSet (C n i))
    (hCdis : ∀ n i, i∈classes n→∀ j, j∈classes n→i≠j→Disjoint (C n i) (C n j))
    (ν : ℕ→I→Measure X) [∀ n i,IsFiniteMeasure (ν n i)]
    (hν : ∀ n i, i∈classes n→m.restrict (C n i)=ENNReal.ofReal ((m (C n i)).toReal) • ν n i)
    (rect : ℕ→Finset J) (G : ℕ→J→Set X)
    (hG : ∀ n j,j∈rect n→MeasurableSet (G n j))
    (hGdis : ∀ n i,i∈rect n→∀ j,j∈rect n→i≠j→Disjoint (G n i) (G n j))
    (good : ℕ→Set X) (hgood : ∀ n,MeasurableSet (good n))
    (hsub : ∀ n,good n⊆⋃ j∈rect n,G n j)
    (mask : ℕ→I→X→ℝ≥0∞) (hmask : ∀ n i,i∈classes n→Measurable (mask n i))
    (hmask1 : ∀ n i,i∈classes n→∀ x,mask n i x≤1)
    (hplateau : ∀ n x,x∈good n→∃ i∈classes n,x∈C n i∧mask n i x=1)
    (w : ℝ→ℝ) (hw : Measurable w) (wmin wmax : ℝ)
    (hmin : 0<wmin) (hwmin : ∀ y,wmin≤w y) (hwmax : ∀ y,w y≤wmax)
    (c d A B e γ ξ : ℝ) (hA : 0≤A) (hB : 0≤B) (he : 0<e) (hξ : 2*ξ<γ)
    (hSupport : ∀ᵐ x ∂m.restrict Γ, D x∈Icc c d)
    (hRate : ∀ n : ℕ, let ΓN := ⋃ j∈rect (n+1),G (n+1) j
      m (Γ∆ΓN)+m (ΓN\good (n+1))≤ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hrect : ∀ n : ℕ, ((rect (n+1)).card:ℝ)≤((2:ℝ)^(n+1))^ξ)
    (hShell : ∀ n : ℕ, ∀ i∈classes (n+1), ∀ j∈rect (n+1),
      let R := (2:ℝ)^(n+1)
      let law := ((ν (n+1) i).withDensity ((G (n+1) j).indicator
        (fun x=>ENNReal.ofReal (w (D x))*mask (n+1) i x))).map D
      (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
        ENNReal.ofReal (B*R^(-γ))) :
    ∃ p : ℝ≥0, 1<p ∧ ∃ f : ℝ→ℝ, Measurable f ∧
      (∀ x,0≤f x) ∧ Integrable f ∧ MemLp f (p:ℝ≥0∞) volume ∧
      (m.restrict Γ).map D=volume.withDensity (fun x=>ENNReal.ofReal (f x)) := by
  classical
  let ΓN := fun n => ⋃ j∈rect n,G n j
  let Θ := fun n => chargedClassMask (classes n) (C n) (mask n)
  have hΓN : ∀ n,MeasurableSet (ΓN n) := fun n => (rect n).measurableSet_biUnion (hG n)
  have hΘ : ∀ n,Measurable (Θ n) := fun n => chargedClassMask_measurable _ _ _ (hC n) (hmask n)
  have hΘ1 : ∀ n x,Θ n x≤1 := fun n x=>chargedClassMask_le_one _ _ _ (hCdis n) (hmask1 n) x
  have hΘG : ∀ n x,x∈good n→Θ n x=1 :=
    fun n x hx => chargedClassMask_plateau _ _ _ (hCdis n) x (hplateau n x hx)
  let w' := fun x:X=>ENNReal.ofReal (w (D x))
  have hw' : Measurable w' := (hw.comp hD).ennreal_ofReal
  have hW : ∀ x,w' x≤ENNReal.ofReal wmax := fun x=>ENNReal.ofReal_le_ofReal (hwmax _)
  haveI : IsFiniteMeasure (m.withDensity (Γ.indicator w')) :=
    charged_bounded_density_finite _ _ _ ENNReal.ofReal_lt_top (fun x=>(indicator_le_self _ _ x).trans (hW x))
  haveI : ∀ n,IsFiniteMeasure (m.withDensity ((ΓN n).indicator (fun x=>w' x*Θ n x))) :=
    fun n=>charged_bounded_density_finite _ _ _ ENNReal.ofReal_lt_top (fun x=>
      (indicator_le_self _ _ x).trans ((mul_le_of_le_one_right (zero_le _) (hΘ1 n x)).trans (hW x)))
  apply charged_masked_original_fixed_law_Lp m D hD Γ hΓ ΓN good hΓN hgood hsub
    w hw wmin wmax hmin hwmin hwmax Θ hΘ hΘ1 hΘG c d A B e (γ-2*ξ) hA hB he
    (sub_pos.mpr hξ) hSupport hRate
  intro n
  dsimp only
  let R := (2:ℝ)^(n+1)
  let τ := (m.withDensity ((ΓN (n+1)).indicator (fun x=>w' x*Θ (n+1) x))).map D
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
