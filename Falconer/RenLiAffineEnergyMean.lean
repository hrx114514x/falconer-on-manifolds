import Falconer.RenLiLocalGrowth
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set Metric Finset MeasureTheory Filter
open scoped Pointwise BigOperators ENNReal
namespace Falconer
noncomputable section
open Classical

/-- Unit Lebesgue parameter window used for the real affine projection
energy, with exact total mass. -/
def renLiCoefficientMeasure : Measure ℝ :=
  volume.restrict (Icc (1/2:ℝ) (3/2))

instance : IsFiniteMeasure renLiCoefficientMeasure := by
  unfold renLiCoefficientMeasure
  infer_instance

theorem renLiCoefficientMeasure_real : renLiCoefficientMeasure.real univ=1 := by
  rw [renLiCoefficientMeasure,measureReal_restrict_apply_univ,Real.volume_real_Icc]
  norm_num

/-- Exact length bound for a scalar affine collision event. Far
differences produce the δ/ρ gain, without a density hypothesis on X. -/
theorem renLi_affine_event_integral {u v δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0<ρ) (hv : ρ ≤ |v|) :
    (∫ a, if |u+a*v| ≤ 2*δ then (1:ℝ) else 0 ∂renLiCoefficientMeasure) ≤ 4*δ/ρ := by
  have hv0 : v≠0 := abs_pos.mp (hρ.trans_le hv)
  let S : Set ℝ := {a | |u+a*v| ≤ 2*δ}
  have hS : MeasurableSet S := (isClosed_le (continuous_abs.comp (continuous_const.add
    (continuous_id.mul continuous_const))) continuous_const).measurableSet
  have hS' : S⊆closedBall (-u/v) (2*δ/|v|) := by
    intro a ha
    rw [mem_closedBall,Real.dist_eq]
    change |u+a*v| ≤ 2*δ at ha
    have h := (div_le_div_of_nonneg_right ha (abs_nonneg v))
    rw [←abs_div] at h
    convert h using 1
    congr 1
    field_simp
    ring
  have hEq : (fun a=>if |u+a*v| ≤ 2*δ then (1:ℝ) else 0) = S.indicator (fun _=>1) := by
    funext a
    by_cases h : a∈S <;> simp [S] at h ⊢ <;> simp [h]
  rw [hEq,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  have hBall : (volume : Measure ℝ).real (closedBall (-u/v) (2*δ/|v|))=4*δ/|v| := by
    rw [Real.closedBall_eq_Icc,Real.volume_real_Icc]
    rw [show (-u/v+2*δ/|v|)-(-u/v-2*δ/|v|)=4*δ/|v| by ring,max_eq_left (by positivity)]
  refine (measureReal_mono hS').trans ?_
  have hle : renLiCoefficientMeasure.real (closedBall (-u/v) (2*δ/|v|)) ≤
      (volume : Measure ℝ).real (closedBall (-u/v) (2*δ/|v|)) := by
    exact ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne (Measure.restrict_le_self _)
  rw [hBall] at hle
  exact hle.trans (div_le_div_of_nonneg_left (by positivity) hρ hv)

def renLiPairEnergy (P : Finset ℝ) (δ a y z : ℝ) : ℝ :=
  ∑ x∈P,∑ x'∈P, if |(x-x')+a*(y-z)| ≤ 2*δ then 1 else 0

def renLiProjectionEnergy (P : Finset ℝ) (δ a : ℝ) : ℝ :=
  ∑ y∈P,∑ z∈P,renLiPairEnergy P δ a y z

theorem renLi_event_integrable (u v δ : ℝ) :
    Integrable (fun a => if |u+a*v| ≤ 2*δ then (1:ℝ) else 0) renLiCoefficientMeasure := by
  have hm : Measurable (fun a:ℝ => if |u+a*v| ≤ 2*δ then (1:ℝ) else 0) :=
    Measurable.ite ((isClosed_le (continuous_abs.comp (continuous_const.add
      (continuous_id.mul continuous_const))) continuous_const).measurableSet) measurable_const measurable_const
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with a
  split <;> norm_num

theorem renLiPairEnergy_integrable (P : Finset ℝ) (δ y z : ℝ) :
    Integrable (fun a=>renLiPairEnergy P δ a y z) renLiCoefficientMeasure :=
  integrable_finset_sum P (fun x _=>integrable_finset_sum P (fun x' _=>renLi_event_integrable (x-x') (y-z) δ))

theorem renLiProjectionEnergy_integrable (P : Finset ℝ) (δ : ℝ) :
    Integrable (fun a=>renLiProjectionEnergy P δ a) renLiCoefficientMeasure :=
  integrable_finset_sum P (fun y _=>integrable_finset_sum P (fun z _=>renLiPairEnergy_integrable P δ y z))

/-- Separation bounds each x-prime fiber by one at the collision
width 2δ. This is Li (2.21), with a 4δ-separated net. -/
theorem renLiPairEnergy_trivial (P : Finset ℝ) {δ a y z : ℝ}
    (hsep : ∀ x∈P,∀ x'∈P,x≠x'→4*δ < |x-x'|) :
    renLiPairEnergy P δ a y z ≤ P.card := by
  unfold renLiPairEnergy
  calc
    _ ≤ ∑ _x∈P,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      let H := P.filter (fun x'=>|(x-x')+a*(y-z)| ≤ 2*δ)
      have hcard : H.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro u hu v hv
        by_contra hne
        have hu' := (mem_filter.mp hu).2
        have hv' := (mem_filter.mp hv).2
        have h := abs_sub_le ((x-v)+a*(y-z)) (0:ℝ) ((x-u)+a*(y-z))
        simp only [sub_zero,zero_sub,abs_neg] at h
        rw [show (x-v+a*(y-z))-(x-u+a*(y-z))=u-v by ring] at h
        linarith [hsep u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hne]
      simpa [H,Finset.sum_filter] using (show (H.card:ℝ) ≤ 1 by exact_mod_cast hcard)
    _ = _ := by simp

/-- Exact affine pair energy average in the far case. -/
theorem renLiPairEnergy_far (P : Finset ℝ) {δ ρ y z : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0<ρ) (hfar : ρ ≤ |y-z|) :
    (∫ a, renLiPairEnergy P δ a y z ∂renLiCoefficientMeasure) ≤ (P.card:ℝ)^2*(4*δ/ρ) := by
  unfold renLiPairEnergy
  rw [integral_finset_sum _ (fun x _=>integrable_finset_sum P (fun x' _=>renLi_event_integrable (x-x') (y-z) δ))]
  calc
    _ ≤ ∑ x∈P,∑ x'∈P,4*δ/ρ := by
      apply Finset.sum_le_sum
      intro x hx
      rw [integral_finset_sum _ (fun x' _=>renLi_event_integrable (x-x') (y-z) δ)]
      exact Finset.sum_le_sum (fun x' hx'=>renLi_affine_event_integral (u:=x-x') hδ hρ hfar)
    _ = _ := by simp [pow_two,nsmul_eq_mul,mul_assoc]

/-- Real affine projection energy mean, using actual finite samples.
The near pairs pay only their genuine local cardinal bound. The far
pairs are averaged using exact scalar interval length. -/
theorem renLiProjectionEnergy_mean (P : Finset ℝ) {δ ρ L : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0<ρ) (hL : 0 ≤ L)
    (hsep : ∀ x∈P,∀ x'∈P,x≠x'→4*δ < |x-x'|)
    (hlocal : ∀ y∈P, ((renLiLocal P y ρ).card:ℝ) ≤ L) :
    (∫ a, renLiProjectionEnergy P δ a ∂renLiCoefficientMeasure) ≤
      (P.card:ℝ)^4*(4*δ/ρ)+(P.card:ℝ)^2*L := by
  unfold renLiProjectionEnergy
  rw [integral_finset_sum _ (fun y _=>integrable_finset_sum P (fun z _=>renLiPairEnergy_integrable P δ y z))]
  calc
    _ ≤ ∑ y∈P,∑ z∈P,((P.card:ℝ)^2*(4*δ/ρ)+if |z-y| ≤ ρ then (P.card:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro y hy
      rw [integral_finset_sum _ (fun z _=>renLiPairEnergy_integrable P δ y z)]
      apply Finset.sum_le_sum
      intro z hz
      by_cases h : |z-y| ≤ ρ
      · rw [if_pos h]
        have H := integral_mono (renLiPairEnergy_integrable P δ y z) (integrable_const (P.card:ℝ))
          (fun a=>renLiPairEnergy_trivial P hsep (a:=a) (y:=y) (z:=z))
        rw [integral_const,smul_eq_mul,renLiCoefficientMeasure_real,one_mul] at H
        exact H.trans (le_add_of_nonneg_left (by positivity))
      · rw [if_neg h,add_zero]
        exact renLiPairEnergy_far P hδ hρ (by rw [abs_sub_comm]; exact (lt_of_not_ge h).le)
    _ = (P.card:ℝ)^4*(4*δ/ρ)+∑ y∈P,∑ z∈P,if |z-y| ≤ ρ then (P.card:ℝ) else 0 := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      ring
    _  ≤  _ := by
      apply add_le_add_left
      calc
        _ ≤ ∑ _y∈P,(P.card:ℝ)*L := by
          apply Finset.sum_le_sum
          intro y hy
          rw [←Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hlocal y hy) (by positivity)
        _ = _ := by simp [pow_two,mul_assoc]

end
end Falconer
