import Falconer.ActualNearShellTransition
open Set MeasureTheory Filter
open scoped ComplexConjugate BigOperators
namespace Falconer
noncomputable section
variable {E Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace Z] {d : ℕ}
/-- Both near and far terms are integrable in a positive finite shell
measure when the original finite child transforms have square energy.
No support cancellation or angular removal is used in the far term. -/
theorem nearShellTerms_integrable (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) (s₁ s₂ : Finset (Fin d→ℤ))
    (σ : Measure Z) (f : NearShellGridPair d→Z→ℂ)
    (hf : ∀ i∈s₁×ˢs₂, Measurable (f i))
    (hi : ∀ i∈s₁×ˢs₂, Integrable (fun z => ‖f i z‖^2) σ) :
    Integrable (fun z => nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z)) σ ∧
      Integrable (fun z => farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z)) σ := by
  classical
  have hpair (i j : NearShellGridPair d) (hi' : i∈s₁×ˢs₂) (hj' : j∈s₁×ˢs₂) :
      Integrable (fun z => f i z*conj (f j z)) σ := by
    apply (((hi i hi').add (hi j hj')).const_mul (1/2:ℝ)).mono'
      (((hf i hi').mul (Complex.continuous_conj.measurable.comp (hf j hj'))).aestronglyMeasurable)
    filter_upwards [] with z
    change ‖f i z*conj (f j z)‖ ≤ 1/2*(‖f i z‖^2+‖f j z‖^2)
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖f i z‖-‖f j z‖)]
  constructor
  · unfold nearShellTerm
    exact integrable_finset_sum _ (fun i hi' => integrable_finset_sum _ (fun j hj' => hpair i j hi' (Finset.mem_filter.mp hj').1))
  · unfold farShellTerm
    exact integrable_finset_sum _ (fun i hi' => integrable_finset_sum _ (fun j hj' => hpair i j hi' (Finset.mem_filter.mp hj').1))
/-- The actual product's squared norm split yields an integrated
upper bound with the near and far terms still separate. -/
theorem nearShell_integrated_split_bound (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) (s₁ s₂ : Finset (Fin d→ℤ))
    (σ : Measure Z) (f : NearShellGridPair d→Z→ℂ)
    (hf : ∀ i∈s₁×ˢs₂, Measurable (f i))
    (hi : ∀ i∈s₁×ˢs₂, Integrable (fun z => ‖f i z‖^2) σ)
    (F : Z→ℂ) (m M : ℝ)
    (he : ∀ z, ‖F z‖^2=(m/M)^2*(nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z)+
      farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z)).re) :
    (∫ z,‖F z‖^2 ∂σ) ≤ (m/M)^2*
      (‖∫ z,nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z) ∂σ‖+
       ‖∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z) ∂σ‖) := by
  let N := fun z => nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z)
  let D := fun z => farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>f i z)
  obtain ⟨hN,hD⟩ := nearShellTerms_integrable b o₁ o₂ h k s₁ s₂ σ f hf hi
  calc
    _ = ∫ z,(m/M)^2*(N z+D z).re ∂σ := integral_congr_ae (Eventually.of_forall he)
    _ = (m/M)^2*((∫ z,N z ∂σ)+(∫ z,D z ∂σ)).re := by
      rw [integral_const_mul]
      congr 1
      have hh := integral_re (hN.add hD)
      change (∫ z, (N z+D z).re ∂σ) = (∫ z, N z+D z ∂σ).re at hh
      rw [hh,integral_add hN hD]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [Complex.add_re]
      exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
end
end Falconer
