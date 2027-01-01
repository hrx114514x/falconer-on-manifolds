import Falconer.ActualFarPolynomialEnergyAE
import Falconer.ActualFarCoarseQuadruples
import Falconer.RenActualPointCubeTests

open Set Metric MeasureTheory
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {d : ℕ}
abbrev FarCoarseQuad (d : ℕ) := NearShellGridPair d × NearShellGridPair d

def farSourcePairLaw (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ)
    (h : ℝ) (μ : Measure E) (q q' : Fin d → ℤ) : Measure (E×E) :=
  (μ.restrict (renPhysicalCell b o h q)).prod (μ.restrict (renPhysicalCell b o h q'))

/-- On an actual coarse quadruple, integrate over the original four
restricted endpoint measures, not a fictitious density of distance.
The true distance pushforward collision self-energy is the only
remaining nested-state input. Summing the quadruples costs only the
two free physical grid-cell counts and bounded partner degrees. -/
theorem actualFar_cell_energy_sum {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (n : ℕ) (k : I₁ → ℕ) (l : I₂ → ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : Fin d → ℝ)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D₁ D₂ : E×E → ℝ) (h₁ : Measurable D₁) (h₂ : Measurable D₂) :
    ∃ C ≥ (0:ℝ), ∀ {V P c S B₁ B₂ h : ℝ} (hh : 0<h)
      (s₁ s₂ : Finset (Fin d → ℤ)) (Q : Finset (FarCoarseQuad d))
      (K : ℕ) (L : ℝ) (hL : 0≤L) (hK : L+2*(d:ℝ)≤K)
      (sign₁ : I₁ → ℝ) (sign₂ : I₂ → ℝ)
      (a₁ : FarCoarseQuad d → E×E → I₁ → ℂ)
      (a₂ : FarCoarseQuad d → E×E → I₂ → ℂ)
      (Z : ℝ≥0∞),
      0 < V → 0 < P → 0 < c → 1 ≤ S → 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ i, sign₁ i=1 ∨ sign₁ i = -1) → (∀ i, sign₂ i=1 ∨ sign₂ i = -1) →
      (∀ q ∈ Q, q.1 ∈ s₁ ×ˢ s₂ ∧ q.2 ∈ s₁ ×ˢ s₂ ∧
        ∃ x x' y y' : E,
          x ∈ renPhysicalCell b o₁ h q.1.1 ∧ x' ∈ renPhysicalCell b o₁ h q.2.1 ∧
          y ∈ renPhysicalCell b o₂ h q.1.2 ∧ y' ∈ renPhysicalCell b o₂ h q.2.2 ∧
          dist x x' ≤ L*h ∧ dist y y' ≤ L*h) →
      let α := fun q : FarCoarseQuad d => farSourcePairLaw b o₁ h μ q.1.1 q.2.1
      let β := fun q : FarCoarseQuad d => farSourcePairLaw b o₂ h ν q.1.2 q.2.2
      (∀ q∈Q, ∀ᵐ p ∂(α q).prod (β q),
        c/P ≤ D₁ p.1 ∧ c/P ≤ D₂ p.2 ∧ S^2 ≤ V*D₁ p.1 ∧ S^2 ≤ V*D₂ p.2 ∧
          (∀ i, ‖a₁ q p.1 i‖ ≤ B₁*S^(k i+k i)) ∧ (∀ i, ‖a₂ q p.2 i‖ ≤ B₂*S^(l i+l i))) →
      (∀ q∈Q, (α q).prod (α q) (Prod.map D₁ D₁ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0) ≤ Z) →
      (∀ q∈Q, (β q).prod (β q) (Prod.map D₂ D₂ ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0) ≤ Z) →
      (∑ q∈Q, ∫⁻ p : (E×E) × (E×E), ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
        (∑ i, farStationaryTerm n (k i) V (D₁ p.1) (sign₁ i) t (a₁ q p.1 i)) *
        (∑ i, farStationaryTerm n (l i) V (D₂ p.2) (sign₂ i) t (a₂ q p.2 i))‖ₑ
          ∂(α q).prod (β q)) ≤
      (↑(s₁.card*s₂.card*(2*K+1)^(2*d)) : ℝ≥0∞) *
        ENNReal.ofReal (C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))) * Z := by
  classical
  -- Choose the coefficient constant using a one-point probability.
  -- The actual polynomial constant is independent of the laws, so extract it
  -- directly by the preceding finite coefficient theorem.
  obtain ⟨C,hC,HC⟩ := far_stationary_polynomial_pair n k l
  let M := ∑' j : ℤ, TranslatedBinCollision.offsetWeight j
  have hM : 0 ≤ M := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  refine ⟨C*M,mul_nonneg hC hM,?_⟩
  intro V P c S B₁ B₂ h hh s₁ s₂ Q K L hL hK sgn₁ sgn₂ a₁ a₂ Z hV hP hc hS hB₁ hB₂ hs₁ hs₂ hQ
  dsimp only
  intro hfull hself₁ hself₂
  let α := fun q : FarCoarseQuad d => farSourcePairLaw b o₁ h μ q.1.1 q.2.1
  let β := fun q : FarCoarseQuad d => farSourcePairLaw b o₂ h ν q.1.2 q.2.2
  let G := C*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))
  have hG : 0≤G := by dsimp [G]; positivity
  have hbound (q : FarCoarseQuad d) (hq : q∈Q) :
      (∫⁻ p : (E×E) × (E×E), ‖∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
        (∑ i, farStationaryTerm n (k i) V (D₁ p.1) (sgn₁ i) t (a₁ q p.1 i)) *
        (∑ i, farStationaryTerm n (l i) V (D₂ p.2) (sgn₂ i) t (a₂ q p.2 i))‖ₑ
          ∂(α q).prod (β q)) ≤ ENNReal.ofReal (G*M)*Z := by
    haveI : IsFiniteMeasure (α q) := by dsimp [α,farSourcePairLaw]; infer_instance
    haveI : IsFiniteMeasure (β q) := by dsimp [β,farSourcePairLaw]; infer_instance
    have H := TranslatedBinCollision.kernel_pushforward_bound (inv_pos.mpr hV) (α q) (β q) D₁ D₂ h₁ h₂
    refine (lintegral_mono_ae (g := fun p : (E×E)×(E×E) => ENNReal.ofReal G *
      ENNReal.ofReal (TranslatedBinCollision.collisionKernel V⁻¹ (Prod.map D₁ D₂ p)))
      ((hfull q hq).mono (fun p hp => ?_))).trans ?_
    · obtain ⟨hd₁,hd₂,hf₁,hf₂,ha₁,ha₂⟩ := hp
      rw [← ofReal_norm_eq_enorm]
      change _ ≤ ENNReal.ofReal G * ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul hG]
      exact ENNReal.ofReal_le_ofReal (HC sgn₁ sgn₂ (a₁ q p.1) (a₂ q p.2)
        hV hP hc hd₁ hd₂ hS hf₁ hf₂ hB₁ hB₂ ha₁ ha₂ hs₁ hs₂)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_left' H _).trans ?_
      rw [← mul_assoc,← ENNReal.ofReal_mul hG]
      apply mul_le_mul_left'
      have hprod : ((α q).prod (α q) (Prod.map D₁ D₁ ⁻¹'
          TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) *
          ((β q).prod (β q) (Prod.map D₂ D₂ ⁻¹'
          TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) ≤ Z := by
        calc
          _ ≤ Z^(1/2:ℝ)*Z^(1/2:ℝ) := by
            gcongr
            · exact hself₁ q hq
            · exact hself₂ q hq
          _ = Z := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)];
                       norm_num
      exact hprod
  have hcard := far_coarse_halfOpen_quadruples_card b o₁ o₂ hh s₁ s₂ Q K L hL hK hQ
  have hcost : ENNReal.ofReal (G*M) = ENNReal.ofReal ((C*M)*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))) := by
    congr 1
    dsimp [G]
    ring
  calc
    _ ≤ ∑ q∈Q, ENNReal.ofReal (G*M)*Z := Finset.sum_le_sum hbound
    _ = (Q.card : ℝ≥0∞) * ENNReal.ofReal (G*M)*Z := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    _ ≤ _ := by
      rw [hcost]
      gcongr
end
end Falconer
