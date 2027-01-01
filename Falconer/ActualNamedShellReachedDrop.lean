import Falconer.ActualBOriginalChildTransport
import Falconer.ActualGraphChildReachedDrop
import Falconer.ActualGraphChildSplitBounded
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Original named child H after exact finite splitting and dropping
spatially constant reached angular blocks. Model normalization, phase,
radial depth, original parent restriction and actual graph measure
are unchanged. The remaining child symbols alone require induction. -/
theorem shellNamedH_reached_blocks_drop {S : Set E} {I J : Type}
    (s : Finset I) (t : Finset J) (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a M₁ M₂ : ℝ) (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (f : I→E×E→ℂ) (g : J→E×E→ℂ)
    (c : I→DirectionSphere E→ℂ) (k : J→DirectionSphere E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hf : ∀ i∈s,Measurable (f i)) (hg : ∀ j∈t,Measurable (g j))
    (hfB : ∀ i∈s,∀ x (q : DirectionSphere E), ‖f i (x,q)‖≤1)
    (hgB : ∀ j∈t,∀ x (q : DirectionSphere E), ‖g j (x,q)‖≤1)
    (hP₁ : ∀ w : DirectionSphere E,∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E,∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    (h₁ : ∀ x∈X,∀ q : DirectionSphere E,b₁ (x,q)=∑ i∈s,c i q*f i (x,q))
    (h₂ : ∀ y∈Y,∀ q : DirectionSphere E,b₂ (y,q)=∑ j∈t,k j q*g j (y,q))
    (d : ℕ) {R P : ℝ} (hR : 0<R) (hP : 0<P) (C D H : ℝ≥0∞)
    (hc : ∀ i∈s,∀ q,‖c i q‖ₑ≤C) (hk : ∀ j∈t,∀ q,‖k j q‖ₑ≤D)
    (hH : ∀ i∈s,∀ j∈t,shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ (f i) (g j) d P R≤H) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R ≤
      ((s.card:ℝ≥0∞)*(t.card:ℝ≥0∞))^2*(C*D)^2*H := by
  classical
  let μS := shellGraphCellMeasure S F μ X
  let νS := shellGraphCellMeasure S G ν Y
  letI : IsFiniteMeasure μS := shellGraphCellMeasure_finite S hS F μ X
  letI : IsFiniteMeasure νS := shellGraphCellMeasure_finite S hS G ν Y
  let α := ((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)
  let Q := ENNReal.ofReal ((R/P)^d)
  have hQ : Q≠0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hQt : Q≠∞ := ENNReal.ofReal_ne_top
  have hmX : ∀ᵐ x ∂μS, x∈shellGraphNormalizedParent S F X := by
    rw [←show μS.restrict (shellGraphNormalizedParent S F X)=μS from
      shellGraphCellMeasure_parent_restrict hS F μ hX hXS]
    exact ae_restrict_mem (shellGraphNormalizedParent_measurable F hX)
  have hmY : ∀ᵐ x ∂νS, x∈shellGraphNormalizedParent S G Y := by
    rw [←show νS.restrict (shellGraphNormalizedParent S G Y)=νS from
      shellGraphCellMeasure_parent_restrict hS G ν hY hYS]
    exact ae_restrict_mem (shellGraphNormalizedParent_measurable G hY)
  have hsplit₁ (q : DirectionSphere E) : ∀ᵐ x ∂μS, shellGraphCellSymbol S F b₁ q x=
      ∑ i∈s,c i q*shellGraphCellSymbol S F (f i) q x := by
    filter_upwards [hmX] with x hx
    exact h₁ (F.symm x) hx q
  have hsplit₂ (q : DirectionSphere E) : ∀ᵐ x ∂νS, shellGraphCellSymbol S G b₂ q x=
      ∑ j∈t,k j q*shellGraphCellSymbol S G (g j) q x := by
    filter_upwards [hmY] with x hx
    exact h₂ (G.symm x) hx q
  have hchild (i : I×J) (hi : i∈s×ˢt) :
      (∫⁻ z,‖actualGraphChild Ψ a R μS νS (shellGraphCellSymbol S F (f i.1))
        (shellGraphCellSymbol S G (g i.2)) z/((M₁*M₂:ℝ):ℂ)‖ₑ^2 ∂actualGraphParameterMeasure α)≤H/Q := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hQ) (Or.inl hQt)).mpr
    rw [mul_comm]
    exact (shellNamedH_eq_actualGraphChild hS F G μ ν X Y hX hY hXS hYS Ψ a M₁ M₂
      Φ₁ Φ₂ (f i.1) (g i.2) hΦ₁ hΦ₂ (hf _ (Finset.mem_product.mp hi).1)
      (hg _ (Finset.mem_product.mp hi).2) hP₁ hP₂ d hR hP) ▸ hH _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2
  have HB := actualGraphChild_angular_block_drop s t Ψ a R (M₁*M₂) μS νS
    (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂)
    (fun i=>shellGraphCellSymbol S F (f i)) (fun j=>shellGraphCellSymbol S G (g j)) c k hsplit₁ hsplit₂
    (fun i hi q r=>actualGraphEndpoint_integrable_of_bound hU hΨ a R hdom μS
      _ (shellGraphCellSymbol_measurable S F (f i) (hf i hi)) (fun q x=>hfB i hi _ q) q r)
    (fun j hj q r=>actualGraphEndpoint_integrable_of_bound hU hΨ a R hdom νS
      _ (shellGraphCellSymbol_measurable S G (g j) (hg j hj)) (fun q x=>hgB j hj _ q) q r)
    α C D hc hk (fun i hi=>(actualGraphChild_measurable hU hΨ a R hdom μS νS _ _
      (shellGraphCellSymbol_measurable S F (f i.1) (hf _ (Finset.mem_product.mp hi).1))
      (shellGraphCellSymbol_measurable S G (g i.2) (hg _ (Finset.mem_product.mp hi).2))).div_const _) (H/Q) hchild
  rw [shellNamedH_eq_actualGraphChild hS F G μ ν X Y hX hY hXS hYS Ψ a M₁ M₂
    Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hP₁ hP₂ d hR hP]
  refine (mul_le_mul_left' HB Q).trans_eq ?_
  calc
    _ = ((s.card:ℝ≥0∞)*(t.card:ℝ≥0∞))^2*(C*D)^2*(Q*(H/Q)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_div_cancel hQ hQt]
end
end Falconer
