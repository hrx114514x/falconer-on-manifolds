import Falconer.ActualFarPolynomialEnergyAE
import Falconer.ActualNamedFarLaw

open Set MeasureTheory
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical

/-- The stationary-polynomial constant is chosen before the original
pair measures, ensuring a true uniform bound after grouping. -/
theorem far_stationary_polynomial_energy_ae_uniform
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (n : ℕ) (k : I₁ → ℕ) (l : I₂ → ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
      (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (D₁ : X → ℝ) (D₂ : Y → ℝ) (h₁ : Measurable D₁) (h₂ : Measurable D₂)
      {V P c S B₁ B₂ : ℝ}
      (sign₁ : I₁ → ℝ) (sign₂ : I₂ → ℝ) (a₁ : X → I₁ → ℂ) (a₂ : Y → I₂ → ℂ),
      0 < V → 0 < P → 0 < c → 1 ≤ S → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ᵐ p ∂α.prod β, c/P ≤ D₁ p.1 ∧ c/P ≤ D₂ p.2 ∧
        S^2 ≤ V*D₁ p.1 ∧ S^2 ≤ V*D₂ p.2 ∧
        (∀ i, ‖a₁ p.1 i‖ ≤ B₁*S^(k i+k i)) ∧ (∀ i, ‖a₂ p.2 i‖ ≤ B₂*S^(l i+l i))) →
      (∀ i, sign₁ i = 1 ∨ sign₁ i = -1) → (∀ i, sign₂ i = 1 ∨ sign₂ i = -1) →
      (∫⁻ p : X × Y, ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
        (∑ i, farStationaryTerm n (k i) V (D₁ p.1) (sign₁ i) t (a₁ p.1 i)) *
        (∑ i, farStationaryTerm n (l i) V (D₂ p.2) (sign₂ i) t (a₂ p.2 i))‖ₑ ∂α.prod β) ≤
        ENNReal.ofReal (C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))) *
        (((α.prod α) (Prod.map D₁ D₁ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) *
          ((β.prod β) (Prod.map D₂ D₂ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ)) := by
  obtain ⟨C,hC,HC⟩ := far_stationary_polynomial_pair n k l
  let M := ∑' j : ℤ, TranslatedBinCollision.offsetWeight j
  have hM : 0 ≤ M := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  refine ⟨C*M,mul_nonneg hC hM,?_⟩
  intro X Y _ _ α β _ _ D₁ D₂ h₁ h₂ V P c S B₁ B₂ s₁ s₂ a₁ a₂ hV hP hc hS hB₁ hB₂ hfull hs₁ hs₂
  let K := C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have H := TranslatedBinCollision.kernel_pushforward_bound (inv_pos.mpr hV) α β D₁ D₂ h₁ h₂
  refine (lintegral_mono_ae (g := fun p : X × Y => ENNReal.ofReal K * ENNReal.ofReal (TranslatedBinCollision.collisionKernel V⁻¹ (Prod.map D₁ D₂ p))) (hfull.mono (fun p hp => ?_))).trans ?_
  · rw [← ofReal_norm_eq_enorm]
    obtain ⟨hd₁,hd₂,hf₁,hf₂,ha₁,ha₂⟩ := hp
    have h := ENNReal.ofReal_le_ofReal (HC s₁ s₂ (a₁ p.1) (a₂ p.2)
      hV hP hc hd₁ hd₂ hS hf₁ hf₂ hB₁ hB₂ ha₁ ha₂ hs₁ hs₂)
    change _ ≤ ENNReal.ofReal K * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hK]
    exact h
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left' H _).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul hK]
    congr 2
    dsimp [K,M]
    ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- Both actual retained stationary angular factors pay the same
named positive D state (or its original fixed maximum). All pair
laws are original class product submeasures. -/
theorem actualNamedFar_polynomial_energy
    {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀
      (A : ℕ→ℝ) (q a t i : ℕ)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (P₁ Q₁ P₂ Q₂ : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
      (w₁ : SuffixParent b o C P₁×SuffixParent b o C Q₁→DirectionSphere E)
      (w₂ : SuffixParent b o C P₂×SuffixParent b o C Q₂→DirectionSphere E)
      (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
      (Cf M V P c S B₁ B₂ Z : ℝ) (hM : 0<M) (hV : 0<V)
      (hP : 0<P) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (hwidth : V⁻¹≤Cf*(2:ℝ)^(-(t:ℝ)))
      (hG₁ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₁ N)
        (suffixParentLeaf b o C Q₁ N) w₁))
      (hG₂ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₂ N)
        (suffixParentLeaf b o C Q₂ N) w₂))
      (α β : Measure (E×E)) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (hα : α ≤ (ρ.prod ρ).restrict (actualNamedFarTestSet (N:=N) A q a t i b o C P₁ Q₁ F w₁))
      (hβ : β ≤ (ρ.prod ρ).restrict (actualNamedFarTestSet (N:=N) A q a t i b o C P₂ Q₂ F w₂))
      (hZ₁ : suffixNamedD (N:=N) A q a t i b o C P₁ Q₁ F w₁ D ρ Cf M≤Z)
      (hZ₂ : suffixNamedD (N:=N) A q a t i b o C P₂ Q₂ F w₂ D ρ Cf M≤Z)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (ha : ∀ᵐ p ∂α.prod β, c/P≤D p.1 ∧ c/P≤D p.2 ∧ S^2≤V*D p.1 ∧ S^2≤V*D p.2 ∧
        (∀ i,‖a₁ p.1 i‖≤B₁*S^(k i+k i)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(l j+l j))),
      (∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂α.prod β) ≤
        ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z := by
  obtain ⟨K,hK,HK⟩ := far_stationary_polynomial_energy_ae_uniform n k l
  refine ⟨K,hK,?_⟩
  intro A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ α β _ _ hα hβ hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ ha
  let Mfac := M^4*((2:ℝ)^(t-a))⁻¹
  have hMfac : 0≤Mfac := by dsimp [Mfac]; positivity
  have hZ : 0≤Z := (suffixNamedD_nonneg (N:=N) A q a t i b o C P₁ Q₁ F w₁ D ρ Cf M).trans hZ₁
  have h₁ := actualNamedFar_collision_le_of_measure A q a t i b o C P₁ Q₁ F w₁ D hD ρ Cf M V hM hV hwidth hG₁ α hα
  have h₂ := actualNamedFar_collision_le_of_measure A q a t i b o C P₂ Q₂ F w₂ D hD ρ Cf M V hM hV hwidth hG₂ β hβ
  have h₁' : (α.prod α) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0) ≤ ENNReal.ofReal (Mfac*Z) :=
    h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hZ₁ hMfac))
  have h₂' : (β.prod β) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0) ≤ ENNReal.ofReal (Mfac*Z) :=
    h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hZ₂ hMfac))
  have H := HK α β D D hD hD s₁ s₂ a₁ a₂ hV hP hc hS hB₁ hB₂ ha hs₁ hs₂
  unfold actualNamedFarRadialPoly
  refine H.trans ?_
  let Cfac := K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))
  have hCfac : 0≤Cfac := by dsimp [Cfac]; positivity
  change ENNReal.ofReal Cfac * _ ≤ ENNReal.ofReal (Cfac*Mfac)*ENNReal.ofReal Z
  have hprod : ((α.prod α) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) *
      ((β.prod β) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) ≤ ENNReal.ofReal (Mfac*Z) := by
    calc
      _ ≤ (ENNReal.ofReal (Mfac*Z))^(1/2:ℝ)*(ENNReal.ofReal (Mfac*Z))^(1/2:ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h₁' (by norm_num)) (ENNReal.rpow_le_rpow h₂' (by norm_num))
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ ENNReal.ofReal Cfac*ENNReal.ofReal (Mfac*Z) := mul_le_mul_left' hprod _
    _ = _ := by rw [ENNReal.ofReal_mul hMfac,← mul_assoc,← ENNReal.ofReal_mul hCfac]

end
end Falconer
