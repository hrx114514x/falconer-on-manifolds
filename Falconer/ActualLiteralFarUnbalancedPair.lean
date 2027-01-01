import Falconer.ActualFarUnbalancedAngleUniform
import Falconer.ActualFarComparableAngular
import Falconer.ActualNamedFarRemainder

open Set Metric MeasureTheory
open scoped ContDiff ComplexConjugate BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {I : Type} [Fintype I]

theorem actualFar_original_angular_eq
    (Φ : E×E→ℝ) (b : E×E→ℂ) (R t : ℝ)
    (α : Measure (DirectionSphere E)) (p:E×E) :
    shellOriginalInternalAngular Φ b R t α p =
      ∫ w, realPhaseExp (R*t) (Φ (w,p.1)-Φ (w,p.2))*(b (p.1,w)*conj (b (p.2,w))) ∂α := by
  unfold shellOriginalInternalAngular realPhaseExp
  apply integral_congr_ae
  filter_upwards [] with w
  ring

/-- Only the larger actual internal distance is expanded. The
other pair remains the original angular law, with no small-pair
smoothness or nonzero-distance assumption. -/
theorem actualFar_unbalanced_original_kernel
    (n J : ℕ) (ord : I→ℕ) :
    ∃ C≥(0:ℝ),∀ (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
      (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
      (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
      (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂]
      (p : (E×E)×(E×E)) (R D d S B Err : ℝ)
      (hR : 0<R) (hD : 0<D) (hgap : 2*d≤D)
      (hsmall : ∀ w : DirectionSphere E, |Φ₂ (w,p.2.1)-Φ₂ (w,p.2.2)|≤d)
      (hS : 1≤S) (hfreq : S^2≤R*D) (hB : 0≤B) (hErr : 0≤Err)
      (hmb₁ : ∀ x (w:DirectionSphere E),‖b₁ (x,w)‖≤1)
      (hmb₂ : ∀ x (w:DirectionSphere E),‖b₂ (x,w)‖≤1)
      (c : I→ℂ) (sign : I→ℝ)
      (hc : ∀ l,‖c l‖≤B*S^(ord l+ord l)) (hsign : ∀ l,sign l=1∨sign l= -1)
      (hpoly : ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular Φ₁ b₁ R t α₁ p.1-
          ∑ l,farStationaryTerm n (ord l) R D (sign l) t (c l)‖≤Err),
      ‖shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ R α₁ α₂ p‖≤
        C*B*(R*D)^(-(n:ℝ)/2)*(1+R*D/2)^(-(J:ℤ))*(α₂ univ).toReal+
          (15/4)*Err*(α₂ univ).toReal := by
  choose C hC HC using fun l:I=>far_stationary_unbalanced_angle_uniform n (ord l) J
  refine ⟨∑ l,C l,Finset.sum_nonneg (fun l _=>hC l),?_⟩
  intro Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ α₁ α₂ _ _ p R D d S B Err
    hR hD hgap hsmall hS hfreq hB hErr hmb₁ hmb₂ c sign hc hsign hpoly
  let phase₁ := fun w:DirectionSphere E=>Φ₁ (w,p.1.1)-Φ₁ (w,p.1.2)
  let phase₂ := fun w:DirectionSphere E=>Φ₂ (w,p.2.1)-Φ₂ (w,p.2.2)
  let mask₁ := fun w:DirectionSphere E=>b₁ (p.1.1,w)*conj (b₁ (p.1.2,w))
  let mask₂ := fun w:DirectionSphere E=>b₂ (p.2.1,w)*conj (b₂ (p.2.2,w))
  have hp₁ : Measurable phase₁ := by dsimp [phase₁]; fun_prop
  have hp₂ : Measurable phase₂ := by dsimp [phase₂]; fun_prop
  have hm₁ : Measurable mask₁ := (hb₁.comp (measurable_const.prodMk measurable_subtype_coe)).mul
    (Complex.continuous_conj.measurable.comp (hb₁.comp (measurable_const.prodMk measurable_subtype_coe)))
  have hm₂ : Measurable mask₂ := (hb₂.comp (measurable_const.prodMk measurable_subtype_coe)).mul
    (Complex.continuous_conj.measurable.comp (hb₂.comp (measurable_const.prodMk measurable_subtype_coe)))
  have hmb₁' (w:DirectionSphere E) : ‖mask₁ w‖≤1 := by
    dsimp [mask₁]
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hmb₁ _ _) (norm_nonneg _) (hmb₁ _ _)
  have hmb₂' (w:DirectionSphere E) : ‖mask₂ w‖≤1 := by
    dsimp [mask₂]
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hmb₂ _ _) (norm_nonneg _) (hmb₂ _ _)
  let F₁ := fun t=>shellOriginalInternalAngular Φ₁ b₁ R t α₁ p.1
  let F₂ := fun t=>shellOriginalInternalAngular Φ₂ b₂ R t α₂ p.2
  let P := fun t=>∑ l,farStationaryTerm n (ord l) R D (sign l) t (c l)
  have he₁ (t:ℝ) : F₁ t=∫ w,realPhaseExp (R*t) (phase₁ w)*mask₁ w ∂α₁ :=
    actualFar_original_angular_eq Φ₁ b₁ R t α₁ p.1
  have he₂ (t:ℝ) : F₂ t=∫ w,realPhaseExp (R*t) (phase₂ w)*mask₂ w ∂α₂ :=
    actualFar_original_angular_eq Φ₂ b₂ R t α₂ p.2
  have hcont₁ : Continuous F₁ := by
    rw [show F₁=(fun t=>∫ w,realPhaseExp (R*t) (phase₁ w)*mask₁ w ∂α₁) from funext he₁]
    exact (far_angular_integral_continuous α₁ phase₁ hp₁ mask₁ hm₁ 1 hmb₁').1.comp (continuous_const.mul continuous_id)
  have hcont₂ : Continuous F₂ := by
    rw [show F₂=(fun t=>∫ w,realPhaseExp (R*t) (phase₂ w)*mask₂ w ∂α₂) from funext he₂]
    exact (far_angular_integral_continuous α₂ phase₂ hp₂ mask₂ hm₂ 1 hmb₂').1.comp (continuous_const.mul continuous_id)
  have hcontP : ContinuousOn P (Icc (1/4:ℝ) 4) :=
    continuousOn_finset_sum Finset.univ fun l _=>farStationaryTerm_continuousOn n (ord l) R D (sign l) (c l) hR hD
  let f := fun t:ℝ=>(graphShellBump t:ℂ)*(F₁ t*F₂ t)
  let g := fun t:ℝ=>(graphShellBump t:ℂ)*(P t*F₂ t)
  have hf : ContinuousOn f (Icc (1/4:ℝ) 4) :=
    (Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul (hcont₁.mul hcont₂).continuousOn
  have hg : ContinuousOn g (Icc (1/4:ℝ) 4) :=
    (Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul (hcontP.mul hcont₂.continuousOn)
  have hfg : (∫ t in (1/4:ℝ)..4,f t)-(∫ t in (1/4:ℝ)..4,g t)=
      ∫ t in (1/4:ℝ)..4,(graphShellBump t:ℂ)*((F₁ t-P t)*F₂ t) := by
    rw [← uIcc_of_le (by norm_num : (1/4:ℝ)≤4)] at hf hg
    rw [← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [f,g]
    ring
  have habs : ‖∫ t in (1/4:ℝ)..4,(graphShellBump t:ℂ)*((F₁ t-P t)*F₂ t)‖≤
      (15/4)*Err*(α₂ univ).toReal := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=Err*(α₂ univ).toReal) ?_).trans_eq ?_
    · intro t ht
      have ht' : t∈Icc (1/4:ℝ) 4 := by rw [uIoc_of_le (by norm_num : (1/4:ℝ)≤4)] at ht; exact ⟨ht.1.le,ht.2⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (graphShellBump_properties.2.1 t).1,norm_mul]
      have H : ‖F₂ t‖≤(α₂ univ).toReal := shellOriginalInternalAngular_norm_le Φ₂ b₂ R t α₂ p.2 hmb₂
      calc
        _ ≤ 1*(Err*(α₂ univ).toReal) := mul_le_mul (graphShellBump_properties.2.1 t).2
          (mul_le_mul (hpoly t ht') H (norm_nonneg _) hErr) (by positivity) zero_le_one
        _ = _ := one_mul _
    · rw [show (4:ℝ)-(1/4)=15/4 by norm_num,abs_of_pos (by norm_num : (0:ℝ)<15/4)]
      ring
  let G := fun l (t:ℝ)=>(graphShellBump t:ℂ)*farStationaryTerm n (ord l) R D (sign l) t (c l)*F₂ t
  have hG (t:ℝ) : g t=∑ l,G l t := by
    simp only [g,G,P,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  have hgi (l:I) (_ : l∈Finset.univ) : IntervalIntegrable (G l) volume (1/4) 4 := by
    have H : ContinuousOn (G l) (Icc (1/4:ℝ) 4) :=
      ((Complex.continuous_ofReal.comp graphShellBump.continuous).continuousOn.mul
       (farStationaryTerm_continuousOn n (ord l) R D (sign l) (c l) hR hD)).mul hcont₂.continuousOn
    rw [← uIcc_of_le (by norm_num : (1/4:ℝ)≤4)] at H
    exact H.intervalIntegrable
  have hgBound : ‖∫ t in (1/4:ℝ)..4,g t‖≤
      (∑ l,C l)*B*(R*D)^(-(n:ℝ)/2)*(1+R*D/2)^(-(J:ℤ))*(α₂ univ).toReal := by
    simp_rw [hG]
    rw [intervalIntegral.integral_finset_sum hgi]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ l,C l*B*(R*D)^(-(n:ℝ)/2)*(1+R*D/2)^(-(J:ℤ))*(α₂ univ).toReal :=
        Finset.sum_le_sum fun l _=>by
          have H := HC l α₂ phase₂ hp₂ mask₂ hm₂ hR hD hgap hsmall hS hfreq hB (hc l)
            (A:=1) zero_le_one hmb₂' (hsign l)
          have he (t:ℝ) : F₂ t=∫ w,mask₂ w*Complex.exp ((((R*phase₂ w:ℝ):ℂ)*Complex.I)*(t:ℂ)) ∂α₂ := by
            rw [he₂]
            apply integral_congr_ae
            filter_upwards [] with w
            unfold realPhaseExp
            push_cast
            ring
          simpa only [G,he,mul_one] using H
      _ = _ := by simp only [Finset.sum_mul]
  change ‖∫ t in (1/4:ℝ)..4,f t‖≤_
  rw [show (∫ t in (1/4:ℝ)..4,f t) =
    (∫ t in (1/4:ℝ)..4,g t)+((∫ t in (1/4:ℝ)..4,f t)-(∫ t in (1/4:ℝ)..4,g t)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hgBound (by rw [hfg]; exact habs))

end
end Falconer
