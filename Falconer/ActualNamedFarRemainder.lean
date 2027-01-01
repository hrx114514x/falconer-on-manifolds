import Falconer.ActualNamedFarOriginal
import Falconer.ActualNamedFarLaw
import Falconer.ActualFarRemainder

open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval ComplexConjugate
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shellOriginalInternalAngular_measurable (Φ : E×E→ℝ) (b : E×E→ℂ)
    (hΦ : Measurable Φ) (hb : Measurable b) (R : ℝ) (α : Measure (DirectionSphere E))
    [IsFiniteMeasure α] (p : E×E) :
    Measurable (fun t=>shellOriginalInternalAngular Φ b R t α p) := by
  let f := fun (q : ℝ×DirectionSphere E) =>
    Complex.exp ((((R*q.1*(Φ (q.2,p.1)-Φ (q.2,p.2)):ℝ):ℂ)*Complex.I)) *
      b (p.1,q.2)*conj (b (p.2,q.2))
  have hw : Measurable (fun q : ℝ×DirectionSphere E => (q.2:E)) := measurable_subtype_coe.comp measurable_snd
  have hφ₁ := hΦ.comp (hw.prodMk (measurable_const (a:=p.1)))
  have hφ₂ := hΦ.comp (hw.prodMk (measurable_const (a:=p.2)))
  have hb₁ := hb.comp ((measurable_const (a:=p.1)).prodMk hw)
  have hb₂ := hb.comp ((measurable_const (a:=p.2)).prodMk hw)
  have hf : Measurable f := by
    unfold f
    exact ((Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ((measurable_const.mul measurable_fst).mul (hφ₁.sub hφ₂))).mul measurable_const)).mul hb₁).mul
      (Complex.continuous_conj.measurable.comp hb₂)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν:=α)).measurable

theorem shellOriginalInternalAngular_norm_le (Φ : E×E→ℝ) (b : E×E→ℂ)
    (R t : ℝ) (α : Measure (DirectionSphere E)) [IsFiniteMeasure α] (p : E×E)
    (hB : ∀ x (w : DirectionSphere E), ‖b (x,w)‖≤1) :
    ‖shellOriginalInternalAngular Φ b R t α p‖ ≤ α.real univ := by
  unfold shellOriginalInternalAngular
  have hh (w : DirectionSphere E) : ‖Complex.exp ((((R*t*(Φ (w,p.1)-Φ (w,p.2)):ℝ):ℂ)*Complex.I)) *
      b (p.1,w)*conj (b (p.2,w))‖≤1 := by
    simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_conj]
    exact (mul_le_mul (hB p.1 w) (hB p.2 w) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simpa only [one_mul] using norm_integral_le_of_norm_le_const (μ:=α) (Filter.Eventually.of_forall hh)

theorem shellOriginalInternalKernel_integrable (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (R : ℝ) (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂]
    (p : (E×E)×(E×E))
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1) :
    IntervalIntegrable (fun t=>(graphShellBump t:ℂ)*
      (shellOriginalInternalAngular Φ₁ b₁ R t α₁ p.1 *
        shellOriginalInternalAngular Φ₂ b₂ R t α₂ p.2)) volume (1/4) 4 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hMeas := (Complex.continuous_ofReal.measurable.comp graphShellBump.continuous.measurable).mul
    ((shellOriginalInternalAngular_measurable Φ₁ b₁ hΦ₁ hb₁ R α₁ p.1).mul
      (shellOriginalInternalAngular_measurable Φ₂ b₂ hΦ₂ hb₂ R α₂ p.2))
  apply (integrable_const (α₁.real univ*α₂.real univ)).mono' hMeas.aestronglyMeasurable
  filter_upwards [] with t
  change ‖(graphShellBump t:ℂ)*(shellOriginalInternalAngular Φ₁ b₁ R t α₁ p.1 *
        shellOriginalInternalAngular Φ₂ b₂ R t α₂ p.2)‖≤_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (graphShellBump_properties.2.1 t).1]
  calc
    _ ≤ 1*(α₁.real univ*α₂.real univ) := mul_le_mul (graphShellBump_properties.2.1 t).2
      (mul_le_mul (shellOriginalInternalAngular_norm_le Φ₁ b₁ R t α₁ p.1 hB₁)
        (shellOriginalInternalAngular_norm_le Φ₂ b₂ R t α₂ p.2 hB₂) (norm_nonneg _) measureReal_nonneg)
      (by positivity) zero_le_one
    _ = _ := by rw [one_mul]

/-- Exact actual radial-shell error between original internal kernel
and the two stationary angular polynomials, using the already verified
physical angular approximation inequalities. -/
theorem shellOriginalInternalKernel_stationary_bound
    {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) (V : ℝ) (D : E×E→ℝ)
    (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂]
    (p : (E×E)×(E×E)) (E₁ E₂ : ℝ) (hE₁ : 0≤E₁) (hV : 0<V)
    (hD₁ : 0<D p.1) (hD₂ : 0<D p.2)
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    (h₁ : ∀ t∈Icc (1/4:ℝ) 4, ‖shellOriginalInternalAngular Φ₁ b₁ V t α₁ p.1 -
      ∑ i, farStationaryTerm n (k i) V (D p.1) (s₁ i) t (a₁ p.1 i)‖≤E₁)
    (h₂ : ∀ t∈Icc (1/4:ℝ) 4, ‖shellOriginalInternalAngular Φ₂ b₂ V t α₂ p.2 -
      ∑ j, farStationaryTerm n (l j) V (D p.2) (s₂ j) t (a₂ p.2 j)‖≤E₂) :
    ‖shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ V α₁ α₂ p‖ ≤
      ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖+
      (15/4)*(E₁*α₂.real univ+(α₁.real univ+E₁)*E₂) := by
  let I₁ := fun t=>shellOriginalInternalAngular Φ₁ b₁ V t α₁ p.1
  let I₂ := fun t=>shellOriginalInternalAngular Φ₂ b₂ V t α₂ p.2
  let P₁ := fun t=>∑ i,farStationaryTerm n (k i) V (D p.1) (s₁ i) t (a₁ p.1 i)
  let P₂ := fun t=>∑ j,farStationaryTerm n (l j) V (D p.2) (s₂ j) t (a₂ p.2 j)
  have hInt := shellOriginalInternalKernel_integrable Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ V α₁ α₂ p hB₁ hB₂
  have hPoly : IntervalIntegrable (fun t=>(graphShellBump t:ℂ)*(P₁ t*P₂ t)) volume (1/4) 4 := by
    have h₁' : ContinuousOn P₁ (Icc (1/4:ℝ) 4) :=
      continuousOn_finset_sum _ (fun i _=>farStationaryTerm_continuousOn n (k i) V _ _ _ hV hD₁)
    have h₂' : ContinuousOn P₂ (Icc (1/4:ℝ) 4) :=
      continuousOn_finset_sum _ (fun j _=>farStationaryTerm_continuousOn n (l j) V _ _ _ hV hD₂)
    have h := (Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul (h₁'.mul h₂')
    rw [← uIcc_of_le (by norm_num : (1/4:ℝ)≤4)] at h
    exact h.intervalIntegrable
  have H := far_radial_pair_remainder I₁ I₂ P₁ P₂ measureReal_nonneg hE₁
    (fun t _=>shellOriginalInternalAngular_norm_le Φ₁ b₁ V t α₁ p.1 hB₁)
    (fun t _=>shellOriginalInternalAngular_norm_le Φ₂ b₂ V t α₂ p.2 hB₂) h₁ h₂
  have hdiff : shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ V α₁ α₂ p -
      actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p =
      ∫ t in (1/4:ℝ)..4,(graphShellBump t:ℂ)*(I₁ t*I₂ t-P₁ t*P₂ t) := by
    unfold shellOriginalInternalKernel actualNamedFarRadialPoly
    simp only [mul_assoc]
    change (∫ t in (1/4:ℝ)..4,(graphShellBump t:ℂ)*(I₁ t*I₂ t)) -
      (∫ t in (1/4:ℝ)..4,(graphShellBump t:ℂ)*(P₁ t*P₂ t)) = _
    rw [← intervalIntegral.integral_sub hInt hPoly]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have hsum : shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ V α₁ α₂ p =
      actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p +
      (shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ V α₁ α₂ p -
        actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p) := by ring
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add_left (by rwa [hdiff]) _)

end
end Falconer
