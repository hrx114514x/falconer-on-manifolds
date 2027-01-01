import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.ActualChargedTransfer
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
def ActualSequencePreparedMaskShell {X:Type*} [MeasurableSpace X]
    (m:ℕ→Measure X) (D:X→ℝ) (G:ℕ→Set X) : Prop :=
  ∃ K:ℕ→Set X,(∀ N,MeasurableSet (K N) ∧ K N⊆G N) ∧
    ∃ mask:ℕ→X→ℝ≥0∞,(∀ N,Measurable (mask N)) ∧ (∀ N p,mask N p≤1) ∧
      (∀ N p,p∈K N→mask N p=1) ∧
      ∃ C e H γ:ℝ,0≤C ∧ 0<e ∧ 0≤H ∧ 0<γ ∧
      (∀ N,m N (K N)ᶜ≤ENNReal.ofReal (C*((2:ℝ)^N)^(-e))) ∧
      (∀ n:ℕ,let R := (2:ℝ)^(n+1)
        (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier ((m (n+1)).withDensity (mask (n+1)) |>.map D) r‖^2))≤
          ENNReal.ofReal (H*R^(-γ)))
theorem actual_sequencePreparedMaskShell_add_disjoint {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : ℕ→Measure X) [∀ N,IsFiniteMeasure (m₁ N)] [∀ N,IsFiniteMeasure (m₂ N)]
    (C : Set X) (hC : MeasurableSet C) (h₁ : ∀ N,m₁ N Cᶜ=0) (h₂ : ∀ N,m₂ N C=0)
    (D : X→ℝ) (hD : Measurable D) (G : ℕ→Set X)
    (H₁ : ActualSequencePreparedMaskShell m₁ D G) (H₂ : ActualSequencePreparedMaskShell m₂ D G) :
    ActualSequencePreparedMaskShell (fun N=>m₁ N+m₂ N) D G := by
  classical
  obtain ⟨K₁,hK₁,b₁,hb₁,hb₁le,hb₁K,A₁,e₁,B₁,γ₁,hA₁,he₁,hB₁,hγ₁,hR₁,hS₁⟩ := H₁
  obtain ⟨K₂,hK₂,b₂,hb₂,hb₂le,hb₂K,A₂,e₂,B₂,γ₂,hA₂,he₂,hB₂,hγ₂,hR₂,hS₂⟩ := H₂
  let K := fun N => (K₁ N∩C) ∪ (K₂ N∩Cᶜ)
  let b := fun N => C.piecewise (b₁ N) (b₂ N)
  have hbm (N:ℕ) : Measurable (b N) := (hb₁ N).piecewise hC (hb₂ N)
  have hbl (N:ℕ) (p:X) : b N p≤1 := by
    by_cases hp:p∈C
    · simpa [b,piecewise_eq_of_mem _ _ _ hp] using hb₁le N p
    · simpa [b,piecewise_eq_of_not_mem _ _ _ hp] using hb₂le N p
  refine ⟨K,?_,b,hbm,hbl,?_,A₁+A₂,min e₁ e₂,2*(B₁+B₂),min γ₁ γ₂,
    add_nonneg hA₁ hA₂,lt_min he₁ he₂,by positivity,lt_min hγ₁ hγ₂,?_,?_⟩
  · intro N
    exact ⟨((hK₁ N).1.inter hC).union ((hK₂ N).1.inter hC.compl),
      union_subset ((inter_subset_left).trans (hK₁ N).2) ((inter_subset_left).trans (hK₂ N).2)⟩
  · intro N p hp
    rcases hp with hp|hp
    · rw [show b N p=b₁ N p from piecewise_eq_of_mem _ _ _ hp.2]
      exact hb₁K N p hp.1
    · rw [show b N p=b₂ N p from piecewise_eq_of_not_mem _ _ _ hp.2]
      exact hb₂K N p hp.1
  · intro N
    have hL : (K N)ᶜ⊆(K₁ N)ᶜ∪Cᶜ := by
      intro p hp
      by_cases hc:p∈C
      · exact Or.inl (fun hk=>hp (Or.inl ⟨hk,hc⟩))
      · exact Or.inr hc
    have hR : (K N)ᶜ⊆(K₂ N)ᶜ∪C := by
      intro p hp
      by_cases hc:p∈C
      · exact Or.inr hc
      · exact Or.inl (fun hk=>hp (Or.inr ⟨hk,hc⟩))
    have hl := (measure_mono (μ:=m₁ N) hL).trans (measure_union_le _ _)
    have hr := (measure_mono (μ:=m₂ N) hR).trans (measure_union_le _ _)
    rw [h₁ N,add_zero] at hl
    rw [h₂ N,add_zero] at hr
    have hbase : (1:ℝ)≤2^N := one_le_pow₀ (by norm_num)
    rw [Measure.add_apply]
    calc
      _ ≤ ENNReal.ofReal (A₁*((2:ℝ)^N)^(-e₁)) + ENNReal.ofReal (A₂*((2:ℝ)^N)^(-e₂)) :=
        add_le_add (hl.trans (hR₁ N)) (hr.trans (hR₂ N))
      _ ≤ ENNReal.ofReal (A₁*((2:ℝ)^N)^(-min e₁ e₂)) + ENNReal.ofReal (A₂*((2:ℝ)^N)^(-min e₁ e₂)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_left _ _))) hA₁))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_right _ _))) hA₂))
      _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  · intro n
    let N := n+1
    let R := (2:ℝ)^N
    let τ₁ := ((m₁ N).withDensity (b₁ N)).map D
    let τ₂ := ((m₂ N).withDensity (b₂ N)).map D
    have hAE₁ : ∀ᵐ p ∂(m₁ N),p∈C := ae_iff.mpr (h₁ N)
    have hAE₂ : ∀ᵐ p ∂(m₂ N),p∈Cᶜ := ae_iff.mpr (by simpa using h₂ N)
    have hd₁ : (m₁ N).withDensity (b N)=(m₁ N).withDensity (b₁ N) := by
      apply withDensity_congr_ae
      filter_upwards [hAE₁] with p hp
      exact piecewise_eq_of_mem _ _ _ hp
    have hd₂ : (m₂ N).withDensity (b N)=(m₂ N).withDensity (b₂ N) := by
      apply withDensity_congr_ae
      filter_upwards [hAE₂] with p hp
      exact piecewise_eq_of_not_mem _ _ _ hp
    have hmap : ((m₁ N+m₂ N).withDensity (b N)).map D=τ₁+τ₂ := by
      rw [withDensity_add_measure,hd₁,hd₂,Measure.map_add _ _ hD]
    letI : IsFiniteMeasure ((m₁ N).withDensity (b₁ N)) := charged_bounded_density_finite _ _ _ (by simp) (hb₁le N)
    letI : IsFiniteMeasure ((m₂ N).withDensity (b₂ N)) := charged_bounded_density_finite _ _ _ (by simp) (hb₂le N)
    letI : IsFiniteMeasure τ₁ := Measure.isFiniteMeasure_map _ _
    letI : IsFiniteMeasure τ₂ := Measure.isFiniteMeasure_map _ _
    have hf (r:ℝ) : spatialMeasureFourier (τ₁+τ₂) r=spatialMeasureFourier τ₁ r+spatialMeasureFourier τ₂ r := by
      unfold spatialMeasureFourier
      exact integral_add_measure (integrable_spatialFourierChar τ₁ r) (integrable_spatialFourierChar τ₂ r)
    have hpoint (r:ℝ) : ENNReal.ofReal (‖spatialMeasureFourier (τ₁+τ₂) r‖^2)≤
        2*(ENNReal.ofReal (‖spatialMeasureFourier τ₁ r‖^2)+ENNReal.ofReal (‖spatialMeasureFourier τ₂ r‖^2)) := by
      rw [hf,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have h := norm_add_le (spatialMeasureFourier τ₁ r) (spatialMeasureFourier τ₂ r)
      have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith [sq_nonneg (‖spatialMeasureFourier τ₁ r‖-‖spatialMeasureFourier τ₂ r‖)]
    change (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier ((m₁ N+m₂ N).withDensity (b N) |>.map D) r‖^2))≤_
    rw [hmap]
    have hf₁ : Measurable (fun r=>ENNReal.ofReal (‖spatialMeasureFourier τ₁ r‖^2)) :=
      ((spatialMeasureFourier_measurable τ₁).norm.pow_const _).ennreal_ofReal
    have hf₂ : Measurable (fun r=>ENNReal.ofReal (‖spatialMeasureFourier τ₂ r‖^2)) :=
      ((spatialMeasureFourier_measurable τ₂).norm.pow_const _).ennreal_ofReal
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_const_mul _ (hf₁.add hf₂),lintegral_add_left hf₁]
    have hbase : 1≤R := by dsimp [R,N]; exact one_le_pow₀ (by norm_num)
    refine (mul_le_mul_left' (add_le_add (hS₁ n) (hS₂ n)) _).trans ?_
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hq₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_left γ₁ γ₂))) hB₁
    have hq₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_right γ₁ γ₂))) hB₂
    change 2*(B₁*R^(-γ₁)+B₂*R^(-γ₂))≤2*(B₁+B₂)*R^(-min γ₁ γ₂)
    nlinarith
end
end Falconer
