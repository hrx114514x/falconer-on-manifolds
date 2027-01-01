import Falconer.RadialActualOuterWitness
import Falconer.RadialActualContactBounds

/-! Concrete dyadic annular partition for an outer contact on a
physical Frostman parent. It supplies the actual annulus sets, radii
and number of annuli to the original witness-only outer payment. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

def radialPhysicalRadius (a : ℝ) (k : ℕ) : ℝ := a/(2:ℝ)^k

def radialPhysicalAnnulus (a : ℝ) (z : X) (k : ℕ) : Set X :=
  closedBall z (radialPhysicalRadius a k) \ closedBall z (radialPhysicalRadius a (k+1))

theorem radialPhysicalRadius_anti {a : ℝ} (ha : 0 ≤ a) :
    Antitone (radialPhysicalRadius a) := by
  intro i j hij
  exact div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

theorem radialPhysicalAnnulus_measurable (a : ℝ) (z : X) (k : ℕ) :
    MeasurableSet (radialPhysicalAnnulus a z k) :=
  isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet

theorem radialPhysicalAnnulus_sub (a : ℝ) (z : X) (k : ℕ) :
    radialPhysicalAnnulus a z k ⊆ closedBall z (radialPhysicalRadius a k) := diff_subset

theorem radialPhysicalAnnulus_cover (a : ℝ) (z : X) {i j : ℕ} (hij : i ≤ j) :
    closedBall z (radialPhysicalRadius a i) ⊆
      closedBall z (radialPhysicalRadius a j) ∪
        ⋃ k ∈ Finset.Ico i j, radialPhysicalAnnulus a z k := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    intro y hy
    rcases ih hy with hb | ha
    · by_cases hc : y ∈ closedBall z (radialPhysicalRadius a (j+1))
      · exact Or.inl hc
      · exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_Ico.mpr ⟨hj,by omega⟩,hb,hc⟩)
    · obtain ⟨k,hk,hy⟩ := mem_iUnion₂.mp ha
      exact Or.inr (mem_iUnion₂.mpr ⟨k,Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hk).1,((Finset.mem_Ico.mp hk).2).trans (Nat.lt_succ_self j)⟩,hy⟩)

theorem radialPhysicalAnnulus_range_card {i j N : ℕ} (hj : j ≤ N) :
    ((Finset.Ico i j).card:ℝ)+1 ≤ (N:ℝ)+1 := by
  push_cast [Nat.card_Ico]
  simp only [add_le_add_iff_right]
  exact_mod_cast (Nat.sub_le j i).trans hj

variable {P E : Type*} [MeasurableSpace P] [PseudoMetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Actual outer dyadic partition, with conditional ball bounds and
reverse-law annulus estimates at the checked physical radii. The
abstract cover, measurable annuli and annulus-count premises are
discharged. The only remaining inputs are the corresponding real
ball/annulus estimates and numerical margin. -/
theorem radialActualParent_outer_dyadic (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q W : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q) (hW : MeasurableSet W)
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (hΓW : Γ ⊆ Prod.fst ⁻¹' W)
    (π : P × X → E) (hπ : Measurable π) (r a : ℝ)
    (N i j : ℕ) (hN : 0 < N) (hij : i ≤ j) (hjN : j ≤ N)
    (q e l θ : ℝ) (he : 0 ≤ e) (hν : ν univ ≤ 1)
    (hcount : (N:ℝ)+1 ≤ ((2:ℝ)^N)^(θ/2-e-l))
    (hdiam : ∀ z ∈ (C∩Q)∩W, Q ⊆ closedBall z (radialPhysicalRadius a i))
    (hball : ∀ z ∈ (C∩Q)∩W, ∀ k, i ≤ k → k ≤ j →
      radialActualParentLaw μ C Q (closedBall z (radialPhysicalRadius a k)) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-q*((k:ℝ)/N-(i:ℝ)/N)+l)))
    (hcap : ∀ z ∈ (C∩Q)∩W, ∀ k ∈ Finset.Ico i j, ∀ y ∈ radialPhysicalAnnulus a z k,
      (ν.restrict (Prod.mk z ⁻¹' Γ)) {p | y ∈ Q ∧ dist (π (p,z)) (π (p,y)) ≤ r} ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-q*((j:ℝ)/N-(k:ℝ)/N)+e))) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π r
      (ENNReal.ofReal (((2:ℝ)^N)^(-q*((j:ℝ)/N-(i:ℝ)/N)+θ)))) ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-θ/2))*(μ.restrict C) Q := by
  let R := (2:ℝ)^N
  apply radialActualParent_outer_on_witnesses μ ν C Q W hC hQ hW Γ hΓ hΓW π hπ r
    (Finset.Ico i j) (radialPhysicalAnnulus a)
    (fun z => closedBall z (radialPhysicalRadius a j)) R q ((i:ℝ)/N) ((j:ℝ)/N)
    e l θ (by exact one_le_pow₀ (by norm_num)) he (fun k => (k:ℝ)/N)
    ((radialPhysicalAnnulus_range_card (i:=i) hjN).trans hcount) hν
  filter_upwards [ae_restrict_mem ((hC.inter hQ).inter hW)] with z hz
  refine ⟨radialPhysicalAnnulus_measurable a z,isClosed_closedBall.measurableSet,
    (hdiam z hz).trans (radialPhysicalAnnulus_cover a z hij),
    hcap z hz,?_,hball z hz j hij le_rfl⟩
  intro k hk
  exact (measure_mono (radialPhysicalAnnulus_sub a z k)).trans
    (hball z hz k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2.le)

end
end Falconer
