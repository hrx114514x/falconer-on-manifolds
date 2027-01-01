import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Finite packing of high projected-mass centers, independent of the
straight-tube incidence estimate. The transverse measure may be singular
or atomic. Its full original probability normalization is essential. -/

open Set Metric MeasureTheory
open scoped ENNReal BigOperators

namespace Falconer

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radial_middle_ballMass_measurable (ν : Measure E) [SFinite ν] (r : ℝ) :
    Measurable (fun x => ν (closedBall x r)) := by
  let D : Set (E × E) := {p | dist p.1 p.2 ≤ r}
  have hD : MeasurableSet D :=
    (continuous_fst.dist continuous_snd).measurable measurableSet_Iic
  convert measurable_measure_prodMk_left (ν := ν) hD using 1
  funext x
  congr 1
  ext y
  simp [D, mem_closedBall, dist_comm]

theorem radial_middle_high_measurable (ν : Measure E) [IsFiniteMeasure ν]
    (r t : ℝ) : MeasurableSet {x | t < ν.real (closedBall x r)} :=
  measurableSet_lt measurable_const
    (radial_middle_ballMass_measurable ν r).ennreal_toReal

omit [SecondCountableTopology E] in
theorem radial_middle_packing (ν : Measure E) [IsProbabilityMeasure ν]
    {r t : ℝ} (ht : 0 < t) (S : Finset E)
    (hhigh : ∀ x ∈ S, t < ν.real (closedBall x r))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r < dist x y) :
    (S.card : ℝ) < 1/t := by
  let B (x : E) := closedBall x r
  have hd : PairwiseDisjoint (S : Set E) B := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    have h₁ := mem_closedBall.mp hzx
    have h₂ := mem_closedBall.mp hzy
    have h₃ := dist_triangle x z y
    rw [dist_comm x z] at h₃
    linarith [hsep x hx y hy hxy]
  have hm : ∑ x ∈ S, ν.real (B x) ≤ 1 := by
    simpa only [measureReal_univ_eq_one] using
      (sum_measureReal_le_measureReal_univ (μ := ν)
        (fun _ _ => isClosed_closedBall.measurableSet) hd)
  by_cases hS : S.Nonempty
  · have hlt : ∑ x ∈ S, t < ∑ x ∈ S, ν.real (B x) :=
      Finset.sum_lt_sum_of_nonempty hS (fun x hx => hhigh x hx)
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    exact (lt_div_iff₀ ht).2 (hlt.trans_le hm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [ht]

omit [SecondCountableTopology E] in
theorem radial_middle_high_finite_cover (ν : Measure E) [IsProbabilityMeasure ν]
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    ∃ S : Finset E, (∀ x ∈ S, t < ν.real (closedBall x r)) ∧
      (S.card : ℝ) < 1/t ∧
      {x | t < ν.real (closedBall x r)} ⊆ ⋃ y ∈ S, closedBall y (2*r) := by
  classical
  let P (S : Finset E) := (∀ x ∈ S, t < ν.real (closedBall x r)) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r < dist x y
  let K : Set ℕ := {n | ∃ S : Finset E, P S ∧ S.card = n}
  have hpack (S : Finset E) (hS : P S) : (S.card : ℝ) < 1/t :=
    radial_middle_packing ν ht S hS.1 hS.2
  have hk : BddAbove K := by
    obtain ⟨N,hN⟩ := exists_nat_ge (1/t)
    refine ⟨N,?_⟩
    rintro n ⟨S,hS,rfl⟩
    exact_mod_cast (hpack S hS).le.trans hN
  obtain ⟨n,⟨S,hS,hcard⟩,hn⟩ := hk.exists_isGreatest_of_nonempty
    (show K.Nonempty from ⟨0,∅,by simp [P],rfl⟩)
  refine ⟨S,hS.1,hpack S hS,?_⟩
  intro x hx
  by_contra hnocover
  have hfar (y : E) (hy : y ∈ S) : 2*r < dist x y :=
    lt_of_not_ge fun h => hnocover (mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr h⟩)
  have hnot : x ∉ S := by
    intro hxS
    have hbad := hfar x hxS
    simp only [dist_self] at hbad
    linarith
  have hS' : P (insert x S) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hS.1 y hy
    · intro i hi j hj hij
      by_cases hiX : i = x
      · subst i
        exact hfar j (Finset.mem_of_mem_insert_of_ne hj hij.symm)
      · have hiS := Finset.mem_of_mem_insert_of_ne hi hiX
        by_cases hjX : j = x
        · subst j
          simpa only [dist_comm] using hfar i hiS
        · exact hS.2 i hiS j (Finset.mem_of_mem_insert_of_ne hj hjX) hij
  have hbad := hn (show (insert x S).card ∈ K from ⟨insert x S,hS',rfl⟩)
  rw [Finset.card_insert_of_not_mem hnot,← hcard] at hbad
  omega

variable {V : Type*} [MeasurableSpace V]

/-- A measurable transverse projection pulls back enlarged balls to
parallel tubes in the linear case. The tested mass is the original
probability of the tube, not any witness-only restricted probability. -/
theorem radial_middle_projection_high_cover (μ : Measure V) [IsProbabilityMeasure μ]
    (π : V → E) (hπ : Measurable π) {r δ q c : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    MeasurableSet {x : V | δ^(q+c/2) < μ.real (π ⁻¹' closedBall (π x) r)} ∧
    ∃ S : Finset E, (S.card : ℝ) < δ^(-q-c/2) ∧
      {x : V | δ^(q+c/2) < μ.real (π ⁻¹' closedBall (π x) r)}
        ⊆ ⋃ y ∈ S, π ⁻¹' closedBall y (2*r) := by
  let ν := μ.map π
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hπ.aemeasurable
  have hm (y : E) : ν.real (closedBall y r) = μ.real (π ⁻¹' closedBall y r) := by
    simp only [ν, measureReal_def, Measure.map_apply hπ isClosed_closedBall.measurableSet]
  constructor
  · have hh := (radial_middle_high_measurable ν r (δ^(q+c/2))).preimage hπ
    convert hh using 1
    ext x
    simp [hm]
  · obtain ⟨S,_,hcard,hcover⟩ := radial_middle_high_finite_cover ν hr
      (Real.rpow_pos_of_pos hδ (q+c/2))
    have heq : 1/δ^(q+c/2) = δ^(-q-c/2) := by
      rw [show -q-c/2 = -(q+c/2) by ring, Real.rpow_neg hδ.le, one_div]
    refine ⟨S,heq ▸ hcard,?_⟩
    intro x hx
    have hy : π x ∈ {y | δ^(q+c/2) < ν.real (closedBall y r)} := by
      rw [mem_setOf_eq,hm]
      exact hx
    obtain ⟨y,hyS,hyb⟩ := mem_iUnion₂.mp (hcover hy)
    exact mem_iUnion₂.mpr ⟨y,hyS,hyb⟩

section LinearTubes

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

omit [MeasurableSpace W] [BorelSpace W] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] in
/-- Every transverse-ball preimage is invariant along the kernel,
so for a projection with one-dimensional kernel these are parallel
straight tubes with the same axial direction. -/
theorem radial_middle_tube_kernel_invariant (P : W →L[ℝ] U) (a : U) (r : ℝ)
    (x v : W) (hv : P v = 0) :
    x+v ∈ P ⁻¹' closedBall a r ↔ x ∈ P ⁻¹' closedBall a r := by
  simp [hv]

theorem radial_middle_linear_tube_cover (μ : Measure W) [IsProbabilityMeasure μ]
    (P : W →L[ℝ] U) {r δ q c : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    MeasurableSet {x : W | δ^(q+c/2) < μ.real (P ⁻¹' closedBall (P x) r)} ∧
    ∃ S : Finset U, (S.card : ℝ) < δ^(-q-c/2) ∧
      ({x : W | δ^(q+c/2) < μ.real (P ⁻¹' closedBall (P x) r)}
        ⊆ ⋃ a ∈ S, P ⁻¹' closedBall a (2*r)) ∧
      (∀ a ∈ S, ∀ x v : W, P v = 0 →
        (x+v ∈ P ⁻¹' closedBall a (2*r) ↔ x ∈ P ⁻¹' closedBall a (2*r))) := by
  obtain ⟨hm,S,hcard,hcover⟩ := radial_middle_projection_high_cover μ P
    P.continuous.measurable hr hδ (q:=q) (c:=c)
  exact ⟨hm,S,hcard,hcover,fun a _ x v hv =>
    radial_middle_tube_kernel_invariant P a (2*r) x v hv⟩

end LinearTubes

end Falconer
