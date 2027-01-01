import Falconer.ActualLiteralFarUnbalancedPair
import Falconer.ActualLiteralNamedFarBandGeometry

open Set Metric MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {I J : Type} [Fintype I] [Fintype J]

/-- The original physical kernel is unchanged when the two internal
pairs and their angular laws are interchanged. -/
theorem shellOriginalInternalKernel_pair_swap
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (R : ℝ)
    (α₁ α₂ : Measure (DirectionSphere E)) (p : (E×E)×(E×E)) :
    shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ R α₁ α₂ p=
    shellOriginalInternalKernel Φ₂ Φ₁ b₂ b₁ R α₂ α₁ (p.2,p.1) := by
  unfold shellOriginalInternalKernel
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [mul_comm (shellOriginalInternalAngular Φ₁ b₁ R t α₁ p.1)]

/-- The actual noncomparable portion of the far band pays a common
bound, using one genuine stationary polynomial only at the larger
distance. The held smaller internal pair is never expanded. -/
theorem actualFar_unbalanced_original_both
    (n Jorder : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ C≥(0:ℝ),∀ (Φ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
      (hΦ : Measurable Φ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
      (α : Measure (DirectionSphere E)) [IsFiniteMeasure α]
      (D : E×E→ℝ) (p : (E×E)×(E×E)) (hcmp : p∉actualFarComparable D)
      (R S B Err Z : ℝ) (hR : 0<R) (hS : 1≤S) (hB : 0≤B) (hErr : 0≤Err) (hZ : 0≤Z)
      (hphase₁ : ∀ w:DirectionSphere E,|Φ (w,p.1.1)-Φ (w,p.1.2)|≤D p.1)
      (hphase₂ : ∀ w:DirectionSphere E,|Φ (w,p.2.1)-Φ (w,p.2.2)|≤D p.2)
      (hmb₁ : ∀ x (w:DirectionSphere E), ‖b₁ (x,w)‖≤1)
      (hmb₂ : ∀ x (w:DirectionSphere E), ‖b₂ (x,w)‖≤1)
      (c₁ : I→ℂ) (c₂ : J→ℂ) (s₁ : I→ℝ) (s₂ : J→ℝ)
      (hc₁ : ∀ l,‖c₁ l‖≤B*S^(ord₁ l+ord₁ l)) (hc₂ : ∀ l,‖c₂ l‖≤B*S^(ord₂ l+ord₂ l))
      (hs₁ : ∀ l,s₁ l=1∨s₁ l= -1) (hs₂ : ∀ l,s₂ l=1∨s₂ l= -1)
      (hlarge₁ : 2*D p.2<D p.1→0<D p.1 ∧ S^2≤R*D p.1 ∧
        (R*D p.1)^(-(n:ℝ)/2)*(1+R*D p.1/2)^(-(Jorder:ℤ))≤Z ∧
        ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular Φ b₁ R t α p.1-
          ∑ l,farStationaryTerm n (ord₁ l) R (D p.1) (s₁ l) t (c₁ l)‖≤Err)
      (hlarge₂ : 2*D p.1<D p.2→0<D p.2 ∧ S^2≤R*D p.2 ∧
        (R*D p.2)^(-(n:ℝ)/2)*(1+R*D p.2/2)^(-(Jorder:ℤ))≤Z ∧
        ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular Φ b₂ R t α p.2-
          ∑ l,farStationaryTerm n (ord₂ l) R (D p.2) (s₂ l) t (c₂ l)‖≤Err),
      ‖shellOriginalInternalKernel Φ Φ b₁ b₂ R α α p‖≤
        C*B*Z*(α univ).toReal+(15/4)*Err*(α univ).toReal := by
  obtain ⟨C₁,hC₁,H₁⟩ := actualFar_unbalanced_original_kernel (E:=E) n Jorder ord₁
  obtain ⟨C₂,hC₂,H₂⟩ := actualFar_unbalanced_original_kernel (E:=E) n Jorder ord₂
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro Φ b₁ b₂ hΦ hb₁ hb₂ α _ D p hcmp R S B Err Z hR hS hB hErr hZ hphase₁ hphase₂ hmb₁ hmb₂ c₁ c₂ s₁ s₂ hc₁ hc₂ hs₁ hs₂ hlarge₁ hlarge₂
  rcases actualFarComparable_compl_gap D p hcmp with h|h
  · obtain ⟨hD,hf,hz,hpoly⟩ := hlarge₂ h
    rw [shellOriginalInternalKernel_pair_swap]
    refine (H₂ Φ Φ b₂ b₁ hΦ hΦ hb₂ hb₁ α α (p.2,p.1) R (D p.2) (D p.1) S B Err
      hR hD h.le hphase₁ hS hf hB hErr hmb₂ hmb₁ c₂ s₂ hc₂ hs₂ hpoly).trans ?_
    apply add_le_add_right
    calc
      _ = C₂*B*((R*D p.2)^(-(n:ℝ)/2)*(1+R*D p.2/2)^(-(Jorder:ℤ)))*(α univ).toReal := by ring
      _ ≤ (C₁+C₂)*B*Z*(α univ).toReal := by gcongr; linarith
  · obtain ⟨hD,hf,hz,hpoly⟩ := hlarge₁ h
    refine (H₁ Φ Φ b₁ b₂ hΦ hΦ hb₁ hb₂ α α p R (D p.1) (D p.2) S B Err
      hR hD h.le hphase₂ hS hf hB hErr hmb₁ hmb₂ c₁ s₁ hc₁ hs₁ hpoly).trans ?_
    apply add_le_add_right
    calc
      _ = C₁*B*((R*D p.1)^(-(n:ℝ)/2)*(1+R*D p.1/2)^(-(Jorder:ℤ)))*(α univ).toReal := by ring
      _ ≤ (C₁+C₂)*B*Z*(α univ).toReal := by gcongr; linarith

end
end Falconer
