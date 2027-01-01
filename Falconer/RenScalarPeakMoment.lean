import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Falconer.RenScalarFiniteFejer

namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

/-- An elementary local peak bound. A Lipschitz amplitude of height u
persists on a real interval of length u/L, converting an order-r
integrated Fourier moment into order-(r+1) pointwise control. The
extra exponent prevents an unjustified point-smoothing replacement
for a discrete law. -/
theorem renScalar_peak_moment (g : ℝ→ℝ) (hcont : Continuous g)
    (hg : ∀ x, 0≤g x ∧ g x≤1)
    {L : ℝ} (hL : 1≤L) (hlip : ∀ x y, |g x-g y|≤L*|x-y|)
    (r : ℕ) (s : ℝ) :
    (g s)^(r+1) ≤ L*(2:ℝ)^r * ∫ t in Icc (s-1) (s+1), (g t)^r := by
  let u := g s
  have hu : 0≤u := (hg s).1
  have hu1 : u≤1 := (hg s).2
  have hL0 : 0<L := by linarith
  let q := u/(2*L)
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := (div_le_one (by positivity)).mpr (by linarith [hu1,hL])
  let I := Icc (s-q) (s+q)
  let J := Icc (s-1) (s+1)
  have hIJ : I⊆J := Icc_subset_Icc (by linarith) (by linarith)
  have hI : IsCompact I := isCompact_Icc
  have hJ : IsCompact J := isCompact_Icc
  have hi : IntegrableOn (fun t => (g t)^r) I volume :=
    (hcont.pow r).continuousOn.integrableOn_compact hI
  have hj : IntegrableOn (fun t => (g t)^r) J volume :=
    (hcont.pow r).continuousOn.integrableOn_compact hJ
  have hbound (t : ℝ) (ht : t∈I) : (u/2)^r≤(g t)^r := by
    apply pow_le_pow_left₀ (by positivity)
    have H : |t-s|≤q := abs_le.mpr (by obtain ⟨h₁,h₂⟩ := ht; constructor <;> linarith)
    have H' := hlip t s
    have Hq : L*q=u/2 := by dsimp [q]; field_simp [hL0.ne'] <;> ring
    have H'' := H'.trans (mul_le_mul_of_nonneg_left H hL0.le)
    rw [Hq] at H''
    linarith [neg_le_of_abs_le H'']
  have hvol : volume.real I = 2*q := by
    dsimp [I,Measure.real]
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤s+q-(s-q))]
    ring
  have hlo := setIntegral_ge_of_const_le hI.measurableSet (hI.measure_lt_top.ne) hbound hi
  rw [hvol] at hlo
  have hmono := setIntegral_mono_set hj
    (ae_of_all _ fun t => pow_nonneg (hg t).1 _)
    (ae_of_all _ hIJ)
  have h := hlo.trans hmono
  have hqE : (u/2)^r*(2*q)* (L*(2:ℝ)^r)=u^(r+1) := by
    dsimp [q]
    rw [div_pow,pow_succ]
    field_simp [hL0.ne']
    ring
  have H := mul_le_mul_of_nonneg_right h (by positivity : 0≤L*(2:ℝ)^r)
  rw [hqE] at H
  exact H.trans_eq (mul_comm _ _)

variable {ι : Type*} [Fintype ι]

/-- Exact weighted transfer from an integrated moment to a finite
sampled higher moment. The only nonconcentration input is the actual
mass of original indices in every one-radius frequency interval. -/
theorem renScalar_weighted_peak_transfer
    (g : ℝ→ℝ) (hcont : Continuous g)
    (hg : ∀ x,0≤g x ∧ g x≤1)
    {L B C : ℝ} (hL : 1≤L) (hB : 0≤B) (hC : 0≤C)
    (hlip : ∀ x y, |g x-g y|≤L*|x-y|)
    (r : ℕ) (w y : ι→ℝ)
    (hw : ∀ i,0≤w i) (hy : ∀ i,|y i|≤B)
    (hball : ∀ s : ℝ, (∑ i, if |s-y i|≤1 then w i else 0)≤C) :
    (∑ i,w i*(g (y i))^(r+1)) ≤
      L*(2:ℝ)^r*C*∫ t in Icc (-B-1) (B+1), (g t)^r := by
  let J := Icc (-B-1) (B+1)
  let I := fun i : ι => Icc (y i-1) (y i+1)
  let f := fun t => (g t)^r
  have hJ : IsCompact J := isCompact_Icc
  have hI (i : ι) : IsCompact (I i) := isCompact_Icc
  have hsub (i : ι) : I i⊆J := Icc_subset_Icc
    (by linarith [(abs_le.mp (hy i)).1])
    (by linarith [(abs_le.mp (hy i)).2])
  have hfJ : IntegrableOn f J volume := (hcont.pow r).continuousOn.integrableOn_compact hJ
  have hfI (i : ι) : IntegrableOn f (I i) volume := hfJ.mono_set (hsub i)
  have hInd (i : ι) : IntegrableOn ((I i).indicator f) J volume := hfJ.indicator (hI i).measurableSet
  have hsum :
      (∑ i,w i*(∫ t in I i,f t)) =
        ∫ t in J, ∑ i,w i*((I i).indicator f t) := by
    rw [integral_finset_sum _ (fun i _ => (hInd i).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,integral_indicator (hI i).measurableSet,Measure.restrict_restrict (hI i).measurableSet,
      Set.inter_eq_left.mpr (hsub i)]
  have hpoint (t : ℝ) :
      (∑ i,w i*((I i).indicator f t)) ≤ C*f t := by
    have he : (∑ i,w i*((I i).indicator f t))=(∑ i, if |t-y i|≤1 then w i else 0)*f t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      have hi : t∈I i ↔ |t-y i|≤1 := by dsimp [I]; rw [abs_le]; constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
      by_cases ht : t∈I i
      · simp [Set.indicator_of_mem ht,hi.mp ht]
      · simp [Set.indicator_of_not_mem ht,show ¬|t-y i|≤1 from fun H => ht (hi.mpr H)]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hball t) (pow_nonneg (hg t).1 _)
  have hsumInt : IntegrableOn (fun t => ∑ i,w i*((I i).indicator f t)) J volume :=
    integrable_finset_sum _ (fun i _ => (hInd i).const_mul _)
  have hmass : (∑ i,w i*(∫ t in I i,f t)) ≤ C*∫ t in J,f t := by
    rw [hsum,←integral_const_mul]
    exact setIntegral_mono hsumInt (hfJ.const_mul C) hpoint
  calc
    _ ≤ ∑ i,w i*(L*(2:ℝ)^r * ∫ t in I i,f t) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (renScalar_peak_moment g hcont hg hL hlip r (y i)) (hw i)
    _ = L*(2:ℝ)^r*(∑ i,w i*(∫ t in I i,f t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring)

end
end Falconer
