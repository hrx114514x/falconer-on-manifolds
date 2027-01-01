import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The probability-product Loomis–Whitney/Finner inequality. This is
an actual finite-coordinate analytic induction using Fubini and
Mathlib's multiple-factor Hölder; there is no Kakeya assumption. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 3000000

variable {X : Type*} [MeasurableSpace X]

abbrev renPiMeasure (μ : Measure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi (fun _ : Fin n => μ)

def renSnocEquiv (n : ℕ) : ((Fin n → X) × X) ≃ᵐ (Fin (n+1) → X) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n)).symm

theorem renSnocEquiv_apply (n : ℕ) (z : (Fin n → X) × X) :
    renSnocEquiv n z = Fin.snoc z.1 z.2 := by
  change @Fin.insertNth n (fun _ => X) (Fin.last n) z.2 z.1 = _
  exact Fin.insertNth_last' _ _

theorem renSnoc_measurePreserving (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (renSnocEquiv n) ((renPiMeasure μ n).prod μ) (renPiMeasure μ (n+1)) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)).symm _).comp
    Measure.measurePreserving_swap

theorem renSnoc_measurable (n : ℕ) :
    Measurable (fun z : (Fin n → X) × X => @Fin.snoc n (fun _ => X) z.1 z.2) := by
  have h := (renSnocEquiv (X:=X) n).measurable
  convert h using 1
  funext z
  exact (renSnocEquiv_apply n z).symm

theorem renPiIntegral_snoc (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (f : (Fin (n+1) → X) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂renPiMeasure μ (n+1)) =
      ∫⁻ z, ∫⁻ t, f (Fin.snoc z t) ∂μ ∂renPiMeasure μ n := by
  rw [MeasurePreserving.lintegral_map_equiv f (renSnocEquiv n) (renSnoc_measurePreserving μ n)]
  simp only [renSnocEquiv_apply]
  exact lintegral_prod _ (hf.comp (renSnoc_measurable n)).aemeasurable

def renMissingCoord {n : ℕ} (f : (Fin n → X) → ℝ≥0∞) (i : Fin n) : Prop :=
  ∀ x y, (∀ k, k ≠ i → x k = y k) → f x = f y

theorem renMissingCoord_snoc_last {n : ℕ} (f : (Fin (n+1) → X) → ℝ≥0∞)
    (hf : renMissingCoord f (Fin.last n)) (z : Fin n → X) (t t' : X) :
    f (Fin.snoc z t) = f (Fin.snoc z t') := by
  apply hf
  intro i hi
  refine Fin.lastCases ?_ (fun j => ?_) i hi
  · intro hh; exact (hh rfl).elim
  · intro _; simp

theorem renMissingCoord_snoc_castSucc {n : ℕ}
    (f : (Fin (n+1) → X) → ℝ≥0∞) (i : Fin n)
    (hf : renMissingCoord f i.castSucc) (x y : Fin n → X)
    (hxy : ∀ k, k ≠ i → x k = y k) (t : X) :
    f (Fin.snoc x t) = f (Fin.snoc y t) := by
  apply hf
  intro k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · intro _; simp
  · intro hl
    simp only [Fin.snoc_castSucc]
    exact hxy l (fun h => hl (congrArg Fin.castSucc h))

/-- Exact Finner bound for functions each ignoring one different
coordinate. The proof is uniform in the finite dimension. -/
theorem renFinner_probability (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X)
    (n : ℕ) (f : Fin (n+2) → (Fin (n+2) → X) → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hi : ∀ i, renMissingCoord (f i) i) :
    (∫⁻ x, ∏ i, f i x ^ (1/((n:ℝ)+1)) ∂renPiMeasure μ (n+2)) ≤
      ∏ i, (∫⁻ x, f i x ∂renPiMeasure μ (n+2)) ^ (1/((n:ℝ)+1)) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_zero,zero_add,div_one,ENNReal.rpow_one,Fin.prod_univ_two]
    have hlast (z : Fin 1 → X) (t : X) :
        f 1 (Fin.snoc z t) = f 1 (Fin.snoc z x₀) :=
      renMissingCoord_snoc_last _ (hi 1) z t x₀
    have hfirst (z : Fin 1 → X) (t : X) :
        f 0 (Fin.snoc z t) = f 0 (Fin.snoc (fun _ => x₀) t) := by
      apply renMissingCoord_snoc_castSucc _ (0:Fin 1) (hi 0) z _ _ t
      intro k hk
      have h : k = 0 := Subsingleton.elim _ _
      exact (hk h).elim
    have hm₀ : Measurable (fun t => f 0 (Fin.snoc (fun _ : Fin 1 => x₀) t)) := by
      have hm := (renSnoc_measurable (X:=X) 1).comp ((measurable_const : Measurable (fun _ : X => (fun _ : Fin 1 => x₀))).prodMk measurable_id)
      exact (hf 0).comp hm
    have hm₁ : Measurable (fun z : Fin 1 → X => f 1 (Fin.snoc z x₀)) :=
      (hf 1).comp ((renSnoc_measurable 1).comp (measurable_id.prodMk measurable_const))
    have hprod (a : Fin (0+2) → ℝ≥0∞) : (∏ i, a i) = a 0*a 1 := Fin.prod_univ_two a
    simp_rw [hprod]
    rw [renPiIntegral_snoc μ 1 _ ((hf 0).mul (hf 1)),renPiIntegral_snoc μ 1 _ (hf 0),
      renPiIntegral_snoc μ 1 _ (hf 1)]
    simp_rw [hfirst,hlast,lintegral_mul_const _ hm₀,lintegral_const,measure_univ,mul_one]
    rw [lintegral_const_mul _ hm₁]
  | succ n ih =>
    let p : ℝ := 1/((n:ℝ)+2)
    let q : ℝ := ((n:ℝ)+1)/((n:ℝ)+2)
    let r : ℝ := 1/((n:ℝ)+1)
    have hp : 0 ≤ p := by positivity
    have hq : 0 ≤ q := by positivity
    have hr : 0 ≤ r := by positivity
    have hpq : p+q = 1 := by dsimp [p,q]; field_simp; ring
    have hrq : r*q = p := by dsimp [p,q,r]; field_simp
    have hqsum : ∑ _i : Fin (n+2), p = 1 := by
      simp [p,nsmul_eq_mul]; field_simp
    let F := fun z : Fin (n+2) → X => f (Fin.last (n+2)) (Fin.snoc z x₀)
    let g := fun (i : Fin (n+2)) (z : Fin (n+2) → X) =>
      ∫⁻ t, f i.castSucc (Fin.snoc z t) ∂μ
    have hFm : Measurable F := (hf _).comp ((renSnoc_measurable _).comp (measurable_id.prodMk measurable_const))
    have hgm (i : Fin (n+2)) : Measurable (g i) :=
      ((hf _).comp (renSnoc_measurable _)).lintegral_prod_right'
    have hgi (i : Fin (n+2)) : renMissingCoord (g i) i := by
      intro x y hxy
      apply lintegral_congr
      exact fun t => renMissingCoord_snoc_castSucc _ i (hi i.castSucc) x y hxy t
    have hFint : ∫⁻ z, F z ∂renPiMeasure μ (n+2) =
        ∫⁻ x, f (Fin.last (n+2)) x ∂renPiMeasure μ (n+3) := by
      rw [renPiIntegral_snoc μ (n+2) _ (hf _)]
      simp_rw [renMissingCoord_snoc_last _ (hi (Fin.last (n+2))) _ _ x₀,
        lintegral_const,measure_univ,mul_one]
      rfl
    have hgint (i : Fin (n+2)) :
        ∫⁻ z, g i z ∂renPiMeasure μ (n+2) =
          ∫⁻ x, f i.castSucc x ∂renPiMeasure μ (n+3) :=
      (renPiIntegral_snoc μ (n+2) _ (hf _)).symm
    have hin (z : Fin (n+2) → X) :
        (∫⁻ t, ∏ i : Fin (n+2), f i.castSucc (Fin.snoc z t)^p ∂μ) ≤
          ∏ i : Fin (n+2), g i z^p := by
      apply ENNReal.lintegral_prod_norm_pow_le Finset.univ _ hqsum (fun _ _ => hp)
      intro i _
      exact ((hf _).comp ((renSnoc_measurable _).comp (measurable_const.prodMk measurable_id))).aemeasurable
    let G := fun z : Fin (n+2) → X => ∏ i : Fin (n+2), g i z^r
    have hGm : Measurable G :=
      Finset.measurable_prod _ fun i _ => (hgm i).pow_const _
    have hpow (z : Fin (n+2) → X) : G z ^ q = ∏ i : Fin (n+2), g i z^p := by
      dsimp [G]
      rw [← ENNReal.prod_rpow_of_nonneg hq]
      simp_rw [← ENNReal.rpow_mul,hrq]
    have hih := ih g hgm hgi
    have he : (1/((↑(n+1):ℝ)+1)) = p := by dsimp [p]; push_cast; ring
    rw [he]
    change (∫⁻ x, ∏ i, f i x^p ∂renPiMeasure μ (n+3)) ≤
      ∏ i, (∫⁻ x, f i x ∂renPiMeasure μ (n+3))^p
    calc
      _ = ∫⁻ z, ∫⁻ t, ∏ i, f i (Fin.snoc z t)^p ∂μ ∂renPiMeasure μ (n+2) :=
        renPiIntegral_snoc μ (n+2) _ (Finset.measurable_prod _ fun i _ => (hf i).pow_const _)
      _ = ∫⁻ z, F z^p * (∫⁻ t, ∏ i : Fin (n+2), f i.castSucc (Fin.snoc z t)^p ∂μ) ∂renPiMeasure μ (n+2) := by
        congr 1
        funext z
        have hprod (t : X) : (∏ i : Fin (n+3), f i (Fin.snoc z t)^p) =
            (∏ i : Fin (n+2), f i.castSucc (Fin.snoc z t)^p)*F z^p := by
          rw [Fin.prod_univ_castSucc,renMissingCoord_snoc_last _ (hi (Fin.last (n+2))) z t x₀]
        simp_rw [hprod]
        rw [lintegral_mul_const _]
        · exact mul_comm _ _
        · apply Finset.measurable_prod
          intro i _
          have hj : Measurable (fun t : X => f i.castSucc (Fin.snoc z t)) :=
            (hf _).comp ((renSnoc_measurable _).comp ((measurable_const : Measurable (fun _ : X => z)).prodMk measurable_id))
          exact hj.pow_const _
      _ ≤ ∫⁻ z, F z^p * (G z)^q ∂renPiMeasure μ (n+2) := by
        apply lintegral_mono
        intro z
        change F z^p * (∫⁻ t, ∏ i : Fin (n+2), f i.castSucc (Fin.snoc z t)^p ∂μ) ≤ F z^p * (G z)^q
        rw [hpow]
        exact mul_le_mul_left' (hin z) _
      _ ≤ (∫⁻ z, F z ∂renPiMeasure μ (n+2))^p *
          (∫⁻ z, G z ∂renPiMeasure μ (n+2))^q :=
        ENNReal.lintegral_mul_norm_pow_le hFm.aemeasurable hGm.aemeasurable hp hq hpq
      _ ≤ (∫⁻ z, F z ∂renPiMeasure μ (n+2))^p *
          (∏ i : Fin (n+2), (∫⁻ z, g i z ∂renPiMeasure μ (n+2))^r)^q := by
        apply mul_le_mul_left'
        exact ENNReal.rpow_le_rpow hih hq
      _ = _ := by
        rw [← ENNReal.prod_rpow_of_nonneg hq]
        simp_rw [← ENNReal.rpow_mul,hrq,hgint,hFint]
        rw [mul_comm]
        exact (Fin.prod_univ_castSucc (fun i : Fin (n+3) => (∫⁻ x, f i x ∂renPiMeasure μ (n+3))^p)).symm

end
end Falconer
