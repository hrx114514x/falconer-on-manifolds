import Falconer.RadialActualOneScale

/-! The actual middle and outer local payments on the original
conditional parent law. The only middle input is the good-direction
straight tube incidence estimate and actual Taylor comparison; the
whole high-score cover and original product payment follow. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

variable {X P E U : Type*} [MeasurableSpace X] [MeasurableSpace P]
  [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]

def radialActualParentLaw (μ : Measure X) (C Q : Set X) : Measure X :=
  ((μ.restrict C) Q)⁻¹ • (μ.restrict C).restrict Q

theorem radialActualParentLaw_prob (μ : Measure X) [IsFiniteMeasure μ]
    (C Q : Set X) (h : (μ.restrict C) Q ≠ 0) :
    IsProbabilityMeasure (radialActualParentLaw μ C Q) := by
  constructor
  simp only [radialActualParentLaw,Measure.smul_apply,Measure.restrict_apply_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

instance radialActualParentLaw_finite (μ : Measure X) [IsFiniteMeasure μ] (C Q : Set X) :
    IsFiniteMeasure (radialActualParentLaw μ C Q) := by
  by_cases h : (μ.restrict C) Q = 0
  · constructor
    simp [radialActualParentLaw,Measure.smul_apply,h]
  · haveI := radialActualParentLaw_prob μ C Q h
    infer_instance

theorem radialActualParentLaw_apply (μ : Measure X) (C Q : Set X)
    (hQ : MeasurableSet Q) (A : Set X) :
    radialActualParentLaw μ C Q A = (μ.restrict C) (Q ∩ A) / (μ.restrict C) Q := by
  rw [radialActualParentLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hQ,
    inter_comm A Q,div_eq_mul_inv,mul_comm]

/-- Transfer the conditional-parent score payment to the original
unrenormalized product; no reciprocal parent mass multiplies this loss. -/
theorem radialActualParent_payment (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q)
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (π : P × X → E)
    (hπ : Measurable π) (r : ℝ) (a ε : ℝ≥0∞)
    (hpayment : ((μ.restrict (C∩Q)).prod ν)
      (Γ ∩ {zp | a < radialActualParentLaw μ C Q
        {y | dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}}) ≤ ε * (μ.restrict C) Q) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π r a) ≤ ε * (μ.restrict C) Q := by
  rw [Measure.restrict_prod_eq_prod_univ] at hpayment
  have hS : MeasurableSet (Γ ∩ {zp | a < radialActualParentLaw μ C Q
        {y | dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}}) := by
    apply hΓ.inter
    have hm := RadialOuterContact.contact_score_measurable (radialActualParentLaw μ C Q) π hπ r
    exact measurableSet_lt measurable_const hm
  rw [Measure.restrict_apply hS] at hpayment
  apply (le_of_eq ?_).trans hpayment
  congr 1
  ext zp
  simp only [radialActualBadParent,radialActualParentLaw_apply μ C Q hQ,mem_inter_iff,
    mem_preimage,mem_prod,mem_univ,mem_setOf_eq,and_true]
  tauto

/-- Vanishing parent mass pays zero in the original product, independent of
the score. -/
theorem radialActualParent_zero (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q)
    (Γ : Set (X × P)) (π : P × X → E) (r : ℝ) (a ε : ℝ≥0∞)
    (hz : (μ.restrict C) Q = 0) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π r a) ≤ ε * (μ.restrict C) Q := by
  have hz' : μ (C∩Q) = 0 := by rwa [Measure.restrict_apply hQ,inter_comm] at hz
  calc
    _ ≤ (μ.prod ν) ((C∩Q) ×ˢ univ) := measure_mono fun zp hzp => ⟨hzp.1.2,mem_univ _⟩
    _ = _ := by rw [Measure.prod_prod,hz',hz,zero_mul,mul_zero]

/-- Outer score payment via the actual annular integration against the
normalized parent, on the original witness marginal and fibre. -/
theorem radialActualParent_outer (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q)
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (π : P × X → E) (hπ : Measurable π)
    (r : ℝ) {I : Type*} (s : Finset I) (Ann : X → I → Set X) (Ball : X → Set X)
    (R q u v e l θ : ℝ) (hR : 1 ≤ R) (he : 0 ≤ e) (w : I → ℝ)
    (hcount : (s.card : ℝ)+1 ≤ R^(θ/2-e-l)) (hν : ν univ ≤ 1)
    (hdata : ∀ᵐ z ∂μ.restrict (C∩Q),
      (∀ i, MeasurableSet (Ann z i)) ∧ MeasurableSet (Ball z) ∧
      (Q ⊆ Ball z ∪ ⋃ i ∈ s, Ann z i) ∧
      (∀ i ∈ s, ∀ y ∈ Ann z i, (ν.restrict (Prod.mk z ⁻¹' Γ))
        {p | y ∈ Q ∧ dist (π (p,z)) (π (p,y)) ≤ r} ≤ ENNReal.ofReal (R^(-q*(v-w i)+e))) ∧
      (∀ i ∈ s, radialActualParentLaw μ C Q (Ann z i) ≤ ENNReal.ofReal (R^(-q*(w i-u)+l))) ∧
      (radialActualParentLaw μ C Q (Ball z) ≤ ENNReal.ofReal (R^(-q*(v-u)+l)))) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π r (ENNReal.ofReal (R^(-q*(v-u)+θ)))) ≤
      ENNReal.ofReal (R^(-θ/2)) * (μ.restrict C) Q := by
  apply radialActualParent_payment μ ν C Q hC hQ Γ hΓ π hπ
  have hp := RadialOuterContact.actual_outer_pair_payment (μ.restrict (C∩Q)) ν
      (radialActualParentLaw μ C Q) Γ hΓ π hπ r Q hQ s Ann Ball
      R q u v e l θ hR he w hcount hν hdata
  have heq (z : X × P) :
      radialActualParentLaw μ C Q {y | dist (π (z.2,z.1)) (π (z.2,y)) ≤ r} =
      radialActualParentLaw μ C Q {y | y ∈ Q ∧ dist (π (z.2,z.1)) (π (z.2,y)) ≤ r} := by
    rw [radialActualParentLaw_apply μ C Q hQ,radialActualParentLaw_apply μ C Q hQ]
    congr 2
    ext y
    simp [and_assoc]
  simpa only [← heq,Measure.restrict_apply_univ,Measure.restrict_apply hQ,inter_comm Q C] using hp

variable [MeasurableSpace U] [MetricSpace U] [BorelSpace U]
  [SecondCountableTopology U]

/-- Good directions yield the actual middle payment by selecting the
projection only for the pointwise estimate. No measurable choice of a
base witness or projection is needed. The upper bound on every small
union of parallel (projection-fibre) tubes is precisely the deep Ren
premise, and the Taylor implication is the separate curved geometry. -/
theorem radialActualParent_middle_good (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q)
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (π : P × X → E) (hπ : Measurable π)
    (r ℓ δ q c : ℝ) (hℓ : 0 ≤ ℓ) (hδ : 0 < δ) (hν : ν univ ≤ 1)
    (hgood : ∀ p, (∃ z∈C∩Q, (z,p) ∈ Γ) →
      ∃ proj : X → U, Measurable proj ∧
        (∀ z ∈ C∩Q, (z,p) ∈ Γ → ∀ y ∈ C∩Q,
          dist (π (p,z)) (π (p,y)) ≤ r → dist (proj z) (proj y) ≤ ℓ) ∧
        (∀ S : Finset U, (S.card:ℝ) < δ^(-q-c/2) →
          radialActualParentLaw μ C Q (⋃ b ∈ S, proj ⁻¹' closedBall b (2*ℓ)) ≤
            ENNReal.ofReal (δ^c))) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π r (ENNReal.ofReal (δ^(q+c/2))))
      ≤ ENNReal.ofReal (δ^c) * (μ.restrict C) Q := by
  by_cases hzero : (μ.restrict C) Q = 0
  · exact radialActualParent_zero μ ν C Q hC hQ Γ π r _ _ hzero
  let ρ := radialActualParentLaw μ C Q
  haveI : IsProbabilityMeasure ρ := radialActualParentLaw_prob μ C Q hzero
  let μp := μ.restrict (C∩Q)
  let m := (μ.restrict C) Q
  have hm : μp univ = m := by
    simp [μp,m,Measure.restrict_apply hQ,inter_comm]
  have hρ (S : Set X) : μp S = m * ρ S := by
    have he : (μ.restrict C).restrict Q = μp := by
      rw [Measure.restrict_restrict hQ,inter_comm Q C]
    rw [show ρ = m⁻¹ • μp by rw [← he]; rfl,Measure.smul_apply,smul_eq_mul,← mul_assoc,
      ENNReal.mul_inv_cancel hzero (measure_ne_top _ _),one_mul]
  have hsupport (S : Set X) : ρ S = ρ (S ∩ (C∩Q)) := by
    have he : (μ.restrict C).restrict Q = μp := by
      rw [Measure.restrict_restrict hQ,inter_comm Q C]
    simp only [ρ,radialActualParentLaw,he,Measure.smul_apply,μp,
      Measure.restrict_apply' (hC.inter hQ)]
    simp [inter_assoc]
  apply radialActualParent_payment μ ν C Q hC hQ Γ hΓ π hπ
  let A := Γ ∩ {zp | ENNReal.ofReal (δ^(q+c/2)) < ρ
    {y | dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}}
  have hA : MeasurableSet A := hΓ.inter (measurableSet_lt measurable_const
    (RadialOuterContact.contact_score_measurable ρ π hπ r))
  change (μp.prod ν) A ≤ _
  rw [Measure.prod_apply_symm hA]
  have hpin (p : P) : μp ((fun z => (z,p)) ⁻¹' A) ≤ ENNReal.ofReal (δ^c)*m := by
    by_cases hp : ∃ z∈C∩Q, (z,p) ∈ Γ
    · obtain ⟨proj,hproj,hlin,hRen⟩ := hgood p hp
      obtain ⟨_,S,hSc,hcover⟩ := radial_middle_projection_high_cover ρ proj hproj
        hℓ hδ (q:=q) (c:=c)
      have hsub : ((fun z => (z,p)) ⁻¹' A) ∩ (C∩Q) ⊆
          ⋃ b ∈ S, proj ⁻¹' closedBall b (2*ℓ) := by
        intro z hz
        apply hcover
        have hscore := hz.1.2
        change ENNReal.ofReal (δ^(q+c/2)) < ρ
          {y | dist (π (p,z)) (π (p,y)) ≤ r} at hscore
        have hle : ρ {y | dist (π (p,z)) (π (p,y)) ≤ r} ≤
            ρ (proj ⁻¹' closedBall (proj z) ℓ) := by
          rw [hsupport {y | dist (π (p,z)) (π (p,y)) ≤ r}]
          exact measure_mono fun y hy => mem_closedBall.mpr
            (by rw [dist_comm]; exact hlin z hz.2 hz.1.1 y hy.2 hy.1)
        exact (ENNReal.ofReal_lt_iff_lt_toReal (Real.rpow_nonneg hδ.le _)
          (measure_ne_top _ _)).mp (hscore.trans_le hle)
      rw [hρ,hsupport ((fun z => (z,p)) ⁻¹' A), mul_comm]
      exact mul_le_mul_right' ((measure_mono hsub).trans (hRen S hSc)) _
    · have hE : ((fun z => (z,p)) ⁻¹' A) ∩ (C∩Q) = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        exact fun z hz => hp ⟨z,hz.2,hz.1.1⟩
      rw [show μp ((fun z => (z,p)) ⁻¹' A) = μ
          (((fun z => (z,p)) ⁻¹' A) ∩ (C∩Q)) by exact Measure.restrict_apply' (hC.inter hQ),
        hE,measure_empty]
      exact zero_le _
  calc
    _ ≤ ∫⁻ _ : P, ENNReal.ofReal (δ^c)*m ∂ν := lintegral_mono hpin
    _ = (ENNReal.ofReal (δ^c)*m)*ν univ := lintegral_const _
    _ ≤ ENNReal.ofReal (δ^c)*m := by simpa only [mul_one] using mul_le_mul_left' hν _

/-- The common bad direction set at one parent is removed from the
original relation by integrating its reverse pushforward fibre. -/
theorem radialActualDirectionParent_payment (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q) (Γ : Set (X × P))
    (hΓ : MeasurableSet Γ) (rev : X × P → U) (hrev : Measurable rev)
    (B : Set U) (hB : MeasurableSet B) (ε : ℝ≥0∞)
    (hbad : ∀ᵐ z ∂μ.restrict (C∩Q), (ν.restrict (Prod.mk z ⁻¹' Γ))
      {p | rev (z,p) ∈ B} ≤ ε) :
    (μ.prod ν) ((Γ ∩ Prod.fst ⁻¹' (C∩Q)) ∩ rev ⁻¹' B) ≤ ε * (μ.restrict C) Q := by
  let A := Γ ∩ rev ⁻¹' B
  have hA : MeasurableSet A := hΓ.inter (hrev hB)
  have hE : ((μ.restrict (C∩Q)).prod ν) A =
      (μ.prod ν) ((Γ ∩ Prod.fst ⁻¹' (C∩Q)) ∩ rev ⁻¹' B) := by
    rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply hA]
    congr 1
    ext zp
    simp only [A,mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true]
    tauto
  rw [← hE,Measure.prod_apply hA]
  have hbad' : ∀ᵐ z ∂μ.restrict (C∩Q), ν (Prod.mk z ⁻¹' A) ≤ ε := by
    filter_upwards [hbad] with z hz
    have hm : MeasurableSet {p | rev (z,p) ∈ B} := (hrev.comp measurable_prodMk_left) hB
    rw [Measure.restrict_apply hm] at hz
    simpa [A,preimage_inter,inter_comm] using hz
  calc
    _ ≤ ∫⁻ _ : X, ε ∂μ.restrict (C∩Q) := lintegral_mono_ae hbad'
    _ = _ := by simp [Measure.restrict_apply hQ,inter_comm]

/-- There is no measurable choice of good direction required. The
pruned relation is explicitly the complement of a finite union of
the given measurable bad sets in each original class parent. -/
def radialActualDirectionGood {J I : Type*}
    (Γ : Set (X × P)) (rev : X × P → U) (classes : Finset I)
    (C : I → Set X) (tree : I → RadialActualClassTree X J)
    (B : I → J → Set U) : Set (X × P) :=
  Γ \ ⋃ i ∈ classes, ⋃ n ∈ (tree i).parents 1,
    ((Γ ∩ Prod.fst ⁻¹' (C i∩(tree i).cell n)) ∩ rev ⁻¹' (B i n))

theorem radialActualDirectionGood_measurable {J I : Type*}
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (rev : X × P → U) (hrev : Measurable rev)
    (classes : Finset I) (C : I → Set X) (hC : ∀ i, MeasurableSet (C i))
    (tree : I → RadialActualClassTree X J) (B : I → J → Set U)
    (hB : ∀ i n, MeasurableSet (B i n)) :
    MeasurableSet (radialActualDirectionGood Γ rev classes C tree B) := by
  exact hΓ.diff (classes.measurableSet_biUnion fun i _ =>
    ((tree i).parents 1).measurableSet_biUnion fun n _ =>
      (hΓ.inter (measurable_fst ((hC i).inter ((tree i).cell_measurable n)))).inter
        (hrev (hB i n)))

/-- Weighted bad direction deletion across every original class and
middle parent. No term proportional to the number of parents/classes. -/
theorem radialActualDirectionGood_payment {J I : Type*}
    (μ : Measure X) (ν : Measure P) [IsProbabilityMeasure μ] [SFinite ν]
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (rev : X × P → U) (hrev : Measurable rev)
    (classes : Finset I) (C : I → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : PairwiseDisjoint (↑classes : Set I) C)
    (tree : I → RadialActualClassTree X J) (B : I → J → Set U)
    (hB : ∀ i n, MeasurableSet (B i n)) (ε : ℝ≥0∞)
    (hbad : ∀ i ∈ classes, ∀ n ∈ (tree i).parents 1,
      ∀ᵐ z ∂μ.restrict (C i∩(tree i).cell n), (ν.restrict (Prod.mk z ⁻¹' Γ))
        {p | rev (z,p) ∈ B i n} ≤ ε) :
    (μ.prod ν) (Γ \ radialActualDirectionGood Γ rev classes C tree B) ≤ ε := by
  have hsub : Γ \ radialActualDirectionGood Γ rev classes C tree B ⊆
      ⋃ i ∈ classes, ⋃ n ∈ (tree i).parents 1,
        ((Γ ∩ Prod.fst ⁻¹' (C i∩(tree i).cell n)) ∩ rev ⁻¹' (B i n)) := by
    intro zp hz
    by_contra hn
    exact hz.2 ⟨hz.1,hn⟩
  apply (measure_mono hsub).trans
  apply (measure_biUnion_finset_le _ _).trans
  have hm : (∑ i ∈ classes, μ (C i)) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj (fun i _ => hC i)]
    exact (measure_mono (subset_univ _)).trans_eq (by simp)
  calc
    _ ≤ ∑ i ∈ classes, ε * μ (C i) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (measure_biUnion_finset_le _ _).trans
      calc
        _ ≤ ∑ n ∈ (tree i).parents 1, ε * (μ.restrict (C i)) ((tree i).cell n) :=
          Finset.sum_le_sum fun n hn => radialActualDirectionParent_payment μ ν
            (C i) ((tree i).cell n) (hC i) ((tree i).cell_measurable n) Γ hΓ rev hrev
            (B i n) (hB i n) ε (hbad i hi n hn)
        _ = ε * ∑ n ∈ (tree i).parents 1, (μ.restrict (C i)) ((tree i).cell n) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ ε * μ (C i) := by
          rw [← measure_biUnion_finset ((tree i).parent_disjoint 1 (by omega))
            (fun n _ => (tree i).cell_measurable n)]
          exact mul_le_mul_left' ((measure_mono (subset_univ _)).trans_eq
            (by simp [Measure.restrict_apply_univ])) _
    _ = ε * ∑ i ∈ classes, μ (C i) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε := by simpa only [mul_one] using mul_le_mul_left' hm ε

/-- Directly match the middle power from the geometric contact interval
to the exact three-factor assembly and its common deletion budget. -/
theorem radialActualParent_middle_factor (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν] (C Q : Set X)
    (hC : MeasurableSet C) (hQ : MeasurableSet Q)
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (π : P × X → E) (hπ : Measurable π)
    (r ℓ R q A B c h : ℝ) (hℓ : 0 ≤ ℓ) (hR : 1 < R) (hν : ν univ ≤ 1)
    (hh : h ≤ B-A) (hh0 : 0 ≤ h) (hc : 0 ≤ c)
    (hgood : ∀ p, (∃ z∈C∩Q, (z,p) ∈ Γ) →
      ∃ proj : X → U, Measurable proj ∧
        (∀ z ∈ C∩Q, (z,p) ∈ Γ → ∀ y ∈ C∩Q,
          dist (π (p,z)) (π (p,y)) ≤ r → dist (proj z) (proj y) ≤ ℓ) ∧
        (∀ S : Finset U, (S.card:ℝ) < (R^(-(B-A)))^(-q-c/2) →
          radialActualParentLaw μ C Q (⋃ b ∈ S, proj ⁻¹' closedBall b (2*ℓ)) ≤
            ENNReal.ofReal ((R^(-(B-A)))^c))) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π r
        (radialActualContactFactor R q A B c (c*h/20) 1)) ≤
      ENNReal.ofReal (R^(-c*h/40)) * (μ.restrict C) Q := by
  have hR0 : 0 < R := by linarith
  have hδ : 0 < R^(-(B-A)) := Real.rpow_pos_of_pos hR0 _
  have hp := radialActualParent_middle_good μ ν C Q hC hQ Γ hΓ π hπ
    r ℓ (R^(-(B-A))) q c hℓ hδ hν hgood
  have he : (R^(-(B-A)))^(q+c/2) = R^(-(q+c/2)*(B-A)) := by
    rw [← Real.rpow_mul hR0.le]
    congr 1
    ring
  rw [he] at hp
  unfold radialActualContactFactor
  apply hp.trans
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_mul hR0.le]
  apply Real.rpow_le_rpow_of_exponent_le hR.le
  nlinarith [mul_le_mul_of_nonneg_left hh hc, mul_nonneg hc hh0]

/-- Every surviving witness in an original class middle parent has a
direction outside that parent's bad direction set. -/
theorem radialActualDirectionGood_avoid {J I : Type*}
    (Γ : Set (X × P)) (rev : X × P → U) (classes : Finset I)
    (C : I → Set X) (tree : I → RadialActualClassTree X J)
    (B : I → J → Set U)
    (i : I) (hi : i ∈ classes) (n : J) (hn : n ∈ (tree i).parents 1)
    (zp : X × P) (hzp : zp ∈ radialActualDirectionGood Γ rev classes C tree B)
    (hcell : zp.1 ∈ C i∩(tree i).cell n) :
    rev zp ∉ B i n := by
  intro hb
  exact hzp.2 (mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr
    ⟨n,hn,⟨hzp.1,hcell⟩,hb⟩⟩)

end
end Falconer
