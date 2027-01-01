import Falconer.PlateStageStart
import Falconer.PlateTransverseEvents

/-! Stage-tagged transverse certificates: the initial batch is paid once,
including transverse intersections between certificates from different depths. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d e : ℕ} {P : Type*} [DecidableEq P]
variable (C : FrostmanCube d) (D : FrostmanCube e)
variable (T : ℕ → Finset (PlateAddr d × PlateAddr e))
variable (ev : ℕ → PlateAddr d → List (P × Finset (PlateAddr e)))

open Classical in
def plateBatchLabels (I : Finset ℕ) : Finset (ℕ × PlateEventLabel d e P) :=
  I.biUnion fun n => (plateEventLabels (T n) (ev n)).image (Prod.mk n)

open Classical in
def plateBatchEndpointLabels (I : Finset ℕ) (x : Fin d → ℝ) :
    Finset (ℕ × PlateEventLabel d e P) :=
  I.biUnion fun n => (plateEndpointLabels C (T n) (ev n) x).image (Prod.mk n)

theorem plateBatchLabels_mem (I : Finset ℕ) (i : ℕ × PlateEventLabel d e P) :
    i ∈ plateBatchLabels T ev I ↔ i.1 ∈ I ∧ i.2 ∈ plateEventLabels (T i.1) (ev i.1) := by
  rcases i with ⟨n,i⟩
  simp [plateBatchLabels, Finset.mem_biUnion, Finset.mem_image]

theorem plateBatchEndpointLabels_mem (I : Finset ℕ) (x : Fin d → ℝ)
    (i : ℕ × PlateEventLabel d e P) :
    i ∈ plateBatchEndpointLabels C T ev I x ↔
      i ∈ plateBatchLabels T ev I ∧ x ∈ (C.descend i.2.1).carrier := by
  classical
  constructor
  · intro h
    obtain ⟨n,hn,hh⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
    subst i
    obtain ⟨hj,hx⟩ := Finset.mem_filter.mp hj
    exact ⟨(plateBatchLabels_mem T ev I (n,j)).mpr ⟨hn,hj⟩,hx⟩
  · rintro ⟨hi,hx⟩
    obtain ⟨hn,hj⟩ := (plateBatchLabels_mem T ev I i).mp hi
    exact Finset.mem_biUnion.mpr ⟨i.1,hn,Finset.mem_image.mpr
      ⟨i.2,Finset.mem_filter.mpr ⟨hj,hx⟩,Prod.eta i⟩⟩

theorem plateBatchEndpointLabels_count (I : Finset ℕ) (x : Fin d → ℝ)
    (depth K : ℕ → ℕ) (hT : ∀ n ∈ I, plateDepth (depth n) (T n))
    (hk : ∀ n ∈ I, ∀ a, (ev n a).length ≤ K n) :
    (plateBatchEndpointLabels C T ev I x).card ≤ ∑ n ∈ I, K n := by
  classical
  unfold plateBatchEndpointLabels
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro n hn
  exact Finset.card_image_le.trans
    (plateEndpointLabels_card C (T n) (hT n hn) (ev n) x (K n) (hk n hn))

variable {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

def plateBatchRelation (I : Finset ℕ) : Set ((Fin e → ℝ) × (Fin d → ℝ)) :=
  ⋃ i ∈ plateBatchLabels T ev I, plateEventRelation C D i.2

def plateBatchPairGap (i j : ℕ × PlateEventLabel d e P)
    (label : (ℕ × PlateEventLabel d e P) → (Fin e → ℝ) → H) (δ : ℝ) :
    Set ((Fin e → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ))) :=
  {p | (p.1,p.2.1) ∈ plateEventRelation C D i.2 ∧
       (p.1,p.2.2) ∈ plateEventRelation C D j.2 ∧
       δ < dist (label i p.1) (label j p.1)}

def plateBatchGaps (I : Finset ℕ)
    (label : (ℕ × PlateEventLabel d e P) → (Fin e → ℝ) → H) (δ : ℝ) :
    Set ((Fin e → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ))) :=
  ⋃ i ∈ plateBatchLabels T ev I, ⋃ j ∈ plateBatchLabels T ev I,
    plateBatchPairGap C D i j label δ

theorem plateBatchRelation_stage_union (I : Finset ℕ) :
    plateBatchRelation C D T ev I =
      ⋃ n ∈ I, ⋃ i ∈ plateEventLabels (T n) (ev n), plateEventRelation C D i := by
  ext p
  simp only [plateBatchRelation, mem_iUnion]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i.1,((plateBatchLabels_mem T ev I i).mp hi).1,i.2,
      ((plateBatchLabels_mem T ev I i).mp hi).2,h⟩
  · rintro ⟨n,hn,i,hi,h⟩
    exact ⟨(n,i),(plateBatchLabels_mem T ev I (n,i)).mpr ⟨hn,hi⟩,h⟩

theorem plateBatchRelation_exact (I : Finset ℕ)
    (F : ℕ → Finset (PlateAddr d × PlateAddr e)) (w : PlateAddr e → ℝ)
    (pattern : ℕ → PlateAddr d → P → Finset (PlateAddr e)) (τ : ℕ → ℝ)
    (htrace : ∀ n ∈ I, ∀ a, PlateRowTrace w (pattern n a) (τ n)
      (plateRow (T n) a) (ev n a) (plateRow (F n) a)) :
    plateBatchRelation C D T ev I =
      (Prod.swap : (Fin e → ℝ) × (Fin d → ℝ) → _) ⁻¹'
        (⋃ n ∈ I, plateTableSet C D (T n \ F n)) := by
  rw [plateBatchRelation_stage_union]
  ext p
  simp only [mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨n,hn,i,hi,h⟩
    refine ⟨n,hn,?_⟩
    have he := plateEvent_union_exact C D (T n) (F n) w (pattern n) (τ n)
      (ev n) (htrace n hn)
    have hh : p ∈ ⋃ i ∈ plateEventLabels (T n) (ev n), plateEventRelation C D i :=
      mem_iUnion₂.mpr ⟨i,hi,h⟩
    rw [← he] at hh
    exact hh
  · rintro ⟨n,hn,h⟩
    have he := plateEvent_union_exact C D (T n) (F n) w (pattern n) (τ n)
      (ev n) (htrace n hn)
    have hh : p ∈ (Prod.swap : (Fin e → ℝ) × (Fin d → ℝ) → _) ⁻¹'
        plateTableSet C D (T n \ F n) := h
    rw [he] at hh
    obtain ⟨i,hi,hr⟩ := mem_iUnion₂.mp hh
    exact ⟨n,hn,i,hi,hr⟩

theorem plateBatchRelation_measurable (I : Finset ℕ) :
    MeasurableSet (plateBatchRelation C D T ev I) :=
  (plateBatchLabels T ev I).measurableSet_biUnion fun i _ =>
    plateEventRelation_measurable C D i.2

theorem plateBatchGaps_measurable (I : Finset ℕ)
    (label : (ℕ × PlateEventLabel d e P) → (Fin e → ℝ) → H)
    (hl : ∀ i, Measurable (label i)) (δ : ℝ) :
    MeasurableSet (plateBatchGaps C D T ev I label δ) := by
  apply (plateBatchLabels T ev I).measurableSet_biUnion
  intro i hi
  apply (plateBatchLabels T ev I).measurableSet_biUnion
  intro j hj
  exact ((measurable_fst.prodMk measurable_snd.fst) (plateEventRelation_measurable C D i.2)).inter
    (((measurable_fst.prodMk measurable_snd.snd) (plateEventRelation_measurable C D j.2)).inter
      (measurableSet_lt measurable_const (((hl i).comp measurable_fst).dist ((hl j).comp measurable_fst))))

theorem plateBatchGaps_cover (I : Finset ℕ)
    (label : (ℕ × PlateEventLabel d e P) → (Fin e → ℝ) → H) (δ : ℝ)
    (x x' : Fin d → ℝ) :
    {y | (y,(x,x')) ∈ plateBatchGaps C D T ev I label δ} ⊆
      ⋃ i ∈ plateBatchEndpointLabels C T ev I x,
        ⋃ j ∈ plateBatchEndpointLabels C T ev I x',
          {y | (y,(x,x')) ∈ plateBatchPairGap C D i j label δ} := by
  intro y hy
  simp only [plateBatchGaps, mem_setOf_eq, mem_iUnion] at hy ⊢
  obtain ⟨i,hi,j,hj,h⟩ := hy
  exact ⟨i,(plateBatchEndpointLabels_mem C T ev I x i).mpr ⟨hi,h.1.2⟩,
    j,(plateBatchEndpointLabels_mem C T ev I x' j).mpr ⟨hj,h.2.1.2⟩,h⟩

theorem plateBatch_payment (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (I : Finset ℕ) (depth K : ℕ → ℕ) (hT : ∀ n ∈ I, plateDepth (depth n) (T n))
    (hk : ∀ n ∈ I, ∀ a, (ev n a).length ≤ K n)
    (label : (ℕ × PlateEventLabel d e P) → (Fin e → ℝ) → H)
    (hl : ∀ i, Measurable (label i)) (δ : ℝ) (B M : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hB : ∀ x x' i, i ∈ plateBatchEndpointLabels C T ev I x →
      ∀ j, j ∈ plateBatchEndpointLabels C T ev I x' →
        ν {y | (y,(x,x')) ∈ plateBatchPairGap C D i j label δ} ≤ B)
    (band : (Fin e → ℝ) → H → Set (Fin d → ℝ))
    (Earlier : Set ((Fin e → ℝ) × (Fin d → ℝ)))
    (hsub : plateBatchRelation C D T ev I ⊆ Earlier)
    (hband : ∀ y i, μ ((Prod.mk y ⁻¹' Earlier) ∩ band y (label i y)) ≤ M)
    (hgeom : ∀ y x x' i, i ∈ plateBatchLabels T ev I → ∀ j, j ∈ plateBatchLabels T ev I →
      (y,x) ∈ plateEventRelation C D i.2 → (y,x') ∈ plateEventRelation C D j.2 →
      dist (label i y) (label j y) ≤ δ → x' ∈ band y (label i y)) :
    (ν.prod μ) (plateBatchRelation C D T ev I) ≤
      M + (((∑ n ∈ I, K n : ℕ) : ℝ≥0∞) * (∑ n ∈ I, K n : ℕ) * B) ^ (1/(2:ℝ)) := by
  have hG := plateBatchGaps_measurable C D T ev I label hl δ
  have hD := plateBatchRelation_measurable C D T ev I
  let L := plateBatchRelation C D T ev I
  let G := plateBatchGaps C D T ev I label δ
  have hg : (ν.prod (μ.prod μ)) G ≤
      (((∑ n ∈ I, K n : ℕ) : ℝ≥0∞) * (∑ n ∈ I, K n : ℕ) * B) := by
    rw [Measure.prod_apply_symm hG]
    calc
      _ ≤ ∫⁻ _ : (Fin d → ℝ) × (Fin d → ℝ),
          (((∑ n ∈ I, K n : ℕ) : ℝ≥0∞) * (∑ n ∈ I, K n : ℕ) * B) ∂(μ.prod μ) := by
        apply lintegral_mono
        intro p
        exact PlatePairAverage.certificate_pair_union ν
          (plateBatchEndpointLabels C T ev I p.1) (plateBatchEndpointLabels C T ev I p.2) _
          (fun i j => {y | (y,(p.1,p.2)) ∈ plateBatchPairGap C D i j label δ}) B _ _
          (by exact_mod_cast plateBatchEndpointLabels_count C T ev I p.1 depth K hT hk)
          (by exact_mod_cast plateBatchEndpointLabels_count C T ev I p.2 depth K hT hk)
          (plateBatchGaps_cover C D T ev I label δ p.1 p.2) (hB p.1 p.2)
      _ = _ := by simp
  apply (PlatePairAverage.original_pair_payment μ ν L hD G hG M hMt ?_).trans
  · exact add_le_add_left (ENNReal.rpow_le_rpow
      ((measure_mono (inter_subset_left.trans inter_subset_left)).trans hg) (by norm_num)) M
  · intro y x hx
    change (y,x) ∈ L at hx
    simp only [L,plateBatchRelation,mem_iUnion] at hx
    obtain ⟨i,hi,hxi⟩ := hx
    apply (measure_mono (show _ ⊆ (Prod.mk y ⁻¹' Earlier) ∩ band y (label i y) from ?_)).trans
      (hband y i)
    intro x' hx'
    have hx'' : (y,x') ∈ L := hx'.1
    simp only [L,plateBatchRelation,mem_iUnion] at hx''
    obtain ⟨j,hj,hxj⟩ := hx''
    refine ⟨hsub hx'.1,hgeom y x x' i hi j hj hxi hxj (le_of_not_gt ?_)⟩
    intro hgap
    apply hx'.2
    change (y,(x,x')) ∈ G
    simp only [G,plateBatchGaps,mem_iUnion]
    exact ⟨i,hi,j,hj,hxi,hxj,hgap⟩

section Delayed
variable {Q : Type*} [DecidableEq Q]
variable (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (band : ℕ → PlateAddr d → P → Set (Fin e → ℝ))
  (revBand : ℕ → PlateAddr e → Q → Set (Fin d → ℝ))
  (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (start J : ℕ)

local notation "S" => plateDelayedChoice C D μ ν band revBand τ hτ start
local notation "I" => Finset.Ico start J

theorem plateDelayedBatch_first_exact :
    plateBatchRelation C D (fun n => plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start n).1 1) (fun n => (S n).first) I =
      (Prod.swap : (Fin e → ℝ) × (Fin d → ℝ) → _) ⁻¹'
        (⋃ n ∈ I, plateDelayedFirstLoss C D μ ν band revBand τ hτ start n) := by
  exact plateBatchRelation_exact C D (fun n => plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start n).1 1) (fun n => (S n).first) I
    (fun n => (S n).firstTable) (D.plateCellWeight ν)
    (fun n a => D.plateHitPattern (n+1) (band (n+1) a)) (fun n => τ (n+1))
    (fun n _ => (S n).traceFirst)

theorem plateDelayedBatch_first_count (x : Fin d → ℝ) :
    (plateBatchEndpointLabels C (fun n => plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start n).1 1) (fun n => (S n).first) I x).card ≤
      ∑ n ∈ I, ⌊1/τ (n+1)⌋₊ := by
  exact plateBatchEndpointLabels_count C (fun n => plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start n).1 1) (fun n => (S n).first) I x
    (fun n => n+1) (fun n => ⌊1/τ (n+1)⌋₊)
    (fun n _ => plateRefine_depth _ n 1 (plateDelayedSeq C D μ ν band revBand τ hτ start n).2)
    (fun n _ a => Nat.le_floor ((S n).countFirst a))

theorem plateDelayedBatch_reverse_exact :
    plateBatchRelation D C (fun n => plateSwap (S n).firstTable)
      (fun n => (S n).reverse) I =
        ⋃ n ∈ I, plateDelayedReverseLoss C D μ ν band revBand τ hτ start n := by
  rw [plateBatchRelation_exact D C (fun n => plateSwap (S n).firstTable)
    (fun n => (S n).reverse) I (fun n => plateSwap (S n).table)
    (C.plateCellWeight μ) (fun n b => C.plateHitPattern (n+1) (revBand (n+1) b))
    (fun n => τ (n+1)) (fun n _ => (S n).traceReverse)]
  ext p
  simp only [mem_preimage,mem_iUnion]
  have he (n : ℕ) : plateSwap (S n).firstTable \ plateSwap (S n).table =
      plateSwap ((S n).firstTable \ (S n).table) := by
    ext q
    rcases q with ⟨a,b⟩
    simp only [Finset.mem_sdiff,mem_plateSwap]
  constructor
  · rintro ⟨n,hn,h⟩
    rw [he n] at h
    have h' : p.swap ∈ plateTableSet D C
        (plateSwap ((S n).firstTable \ (S n).table)) := h
    rw [← plateTable_swap_preimage C D] at h'
    exact ⟨n,hn,by simpa [plateDelayedReverseLoss] using h'⟩
  · rintro ⟨n,hn,h⟩
    refine ⟨n,hn,?_⟩
    rw [he n, ← plateTable_swap_preimage C D]
    simpa [plateDelayedReverseLoss] using h

theorem plateDelayedBatch_reverse_count (y : Fin e → ℝ) :
    (plateBatchEndpointLabels D (fun n => plateSwap (S n).firstTable)
      (fun n => (S n).reverse) I y).card ≤ ∑ n ∈ I, ⌊1/τ (n+1)⌋₊ := by
  exact plateBatchEndpointLabels_count D (fun n => plateSwap (S n).firstTable)
    (fun n => (S n).reverse) I y (fun n => n+1) (fun n => ⌊1/τ (n+1)⌋₊)
    (fun n _ => plateSwap_depth (fun p hp => plateRefine_depth _ n 1
      (plateDelayedSeq C D μ ν band revBand τ hτ start n).2 p ((S n).firstSub hp)))
    (fun n _ b => Nat.le_floor ((S n).countReverse b))

/-- The actual original loss is charged once in each orientation, not
once per stage. This combines the two tagged batch payments. -/
theorem plateDelayedBatch_mass_of_orientation (hJ : start ≤ J)
    (B₁ B₂ : ℝ≥0∞)
    (h₁ : (ν.prod μ) (plateBatchRelation C D (fun n => plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start n).1 1) (fun n => (S n).first) I) ≤ B₁)
    (h₂ : (μ.prod ν) (plateBatchRelation D C (fun n => plateSwap (S n).firstTable)
      (fun n => (S n).reverse) I) ≤ B₂) :
    (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start start \
      plateDelayedSet C D μ ν band revBand τ hτ start J) ≤ B₁+B₂ := by
  apply plateDelayedBatch_split_mass C D μ ν band revBand τ hτ start J hJ B₁ B₂
  · rw [plateDelayedBatch_first_exact C D μ ν band revBand τ hτ start J] at h₁
    have hm : MeasurableSet (⋃ n ∈ I, plateDelayedFirstLoss C D μ ν band revBand τ hτ start n) :=
      (Finset.Ico start J).measurableSet_biUnion fun n _ => plateTableSet_measurable C D _
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hm]
    exact h₁
  · rw [plateDelayedBatch_reverse_exact C D μ ν band revBand τ hτ start J] at h₂
    exact h₂

/-- A positive original coarse limit from the batch pair budgets and
the late geometric tail. All payments concern the same original measures. -/
theorem plateDelayedBatch_coarse_limit (hJ : start ≤ J)
    (hμ : μ C.carrier = 1) (hν : ν D.carrier = 1)
    (M B₁ B₂ K q : ℝ≥0∞) (ω : ℝ) (hω : 0 < ω)
    (h₁ : (ν.prod μ) (plateBatchRelation C D
      (fun n => plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start n).1 1)
      (fun n => (S n).first) I) ≤ B₁)
    (h₂ : (μ.prod ν) (plateBatchRelation D C (fun n => plateSwap (S n).firstTable)
      (fun n => (S n).reverse) I) ≤ B₂)
    (hlate : ∀ j ≥ J, (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start j \
      plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) ≤ K*q^j)
    (hfin : B₁+B₂ + K*q^J*(1-q)⁻¹ ≠ ⊤)
    (hbudget : M + (B₁+B₂ + K*q^J*(1-q)⁻¹) ≤ 1) :
    M ≤ (μ.prod ν) (⋂ N, plateCoarseSet C D
      (fun j => (plateDelayedSeq C D μ ν band revBand τ hτ start j).1) ω N) := by
  rw [plateCoarseSet_limit C D _ ω hω (plateDelayedSeq_refinement C D μ ν band revBand τ hτ start)]
  exact plateDelayedSet_limit_mass C D μ ν band revBand τ hτ start J hJ hμ hν M _ K q
    (plateDelayedBatch_mass_of_orientation C D μ ν band revBand τ hτ start J hJ B₁ B₂ h₁ h₂)
    hlate hfin hbudget

end Delayed

end
end FrostmanCube
end Falconer
