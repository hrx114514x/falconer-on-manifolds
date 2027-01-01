import Falconer.PlateStageSequence
import Falconer.PlatePairAverage

/-! The gap events are formed using the actual greedy trace certificates
and their removed cells. The transverse cost uses at most the two lists
at the two fixed endpoints, not the total number of grid rows. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d e : ℕ} {P : Type*} [DecidableEq P]

abbrev PlateEventLabel (d e : ℕ) (P : Type*) :=
  PlateAddr d × (P × Finset (PlateAddr e))

def plateEventLabels (T : Finset (PlateAddr d × PlateAddr e))
    (ev : PlateAddr d → List (P × Finset (PlateAddr e))) :
    Finset (PlateEventLabel d e P) :=
  (T.image Prod.fst).biUnion fun a => (ev a).toFinset.image (Prod.mk a)

def plateEventRelation (C : FrostmanCube d) (D : FrostmanCube e)
    (i : PlateEventLabel d e P) : Set ((Fin e → ℝ) × (Fin d → ℝ)) :=
  D.plateRowCarrier i.2.2 ×ˢ (C.descend i.1).carrier

theorem plateEventRelation_measurable (C : FrostmanCube d) (D : FrostmanCube e)
    (i : PlateEventLabel d e P) : MeasurableSet (plateEventRelation C D i) := by
  apply (D.plateRowCarrier_measurable _).prod
  let A := C.descend i.1
  change MeasurableSet A.carrier
  have h : A.carrier = ⋂ k : Fin d, (fun x : Fin d → ℝ => x k) ⁻¹' Ico (A.origin k) (A.origin k + A.side) := by
    ext x; simp [carrier]
  rw [h]
  exact MeasurableSet.iInter fun k => (measurable_pi_apply k) measurableSet_Ico

theorem plateEventLabel_mem {T : Finset (PlateAddr d × PlateAddr e)}
    {ev : PlateAddr d → List (P × Finset (PlateAddr e))}
    {i : PlateEventLabel d e P} :
    i ∈ plateEventLabels T ev ↔ i.1 ∈ T.image Prod.fst ∧ i.2 ∈ ev i.1 := by
  constructor
  · intro hi
    obtain ⟨a,ha,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hi
    rcases i with ⟨b,u⟩
    cases he
    exact ⟨ha,List.mem_toFinset.mp ht⟩
  · rintro ⟨ha,ht⟩
    exact Finset.mem_biUnion.mpr ⟨i.1,ha,Finset.mem_image.mpr ⟨i.2,List.mem_toFinset.mpr ht,by cases i; rfl⟩⟩

theorem plateEvent_union_exact (C : FrostmanCube d) (D : FrostmanCube e)
    (T F : Finset (PlateAddr d × PlateAddr e))
    (w : PlateAddr e → ℝ) (pattern : PlateAddr d → P → Finset (PlateAddr e)) (τ : ℝ)
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (htrace : ∀ a, PlateRowTrace w (pattern a) τ (plateRow T a) (ev a) (plateRow F a)) :
    (Prod.swap : (Fin e → ℝ) × (Fin d → ℝ) → _) ⁻¹' plateTableSet C D (T \ F) =
      ⋃ i ∈ plateEventLabels T ev, plateEventRelation C D i := by
  ext p
  rcases p with ⟨y,x⟩
  change (x,y) ∈ plateTableSet C D (T \ F) ↔ _
  rw [plateTable_mem]
  simp only [Set.mem_iUnion,plateEventRelation,Set.mem_prod,plateRowCarrier]
  constructor
  · rintro ⟨a,b,hab,hx,hy⟩
    obtain ⟨t,ht,hb⟩ := (plateTable_removed_label_iff T F w pattern τ ev htrace a b).mp hab
    exact ⟨(a,t), plateEventLabel_mem.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hab).1,ht⟩, ⟨b,hb,hy⟩,hx⟩
  · rintro ⟨⟨a,t⟩,hi,⟨b,hb,hy⟩,hx⟩
    exact ⟨a,b,(plateTable_removed_label_iff T F w pattern τ ev htrace a b).mpr
      ⟨t,(plateEventLabel_mem.mp hi).2,hb⟩,hx,hy⟩

open Classical in
def plateEndpointLabels (C : FrostmanCube d)
    (T : Finset (PlateAddr d × PlateAddr e))
    (ev : PlateAddr d → List (P × Finset (PlateAddr e))) (x : Fin d → ℝ) :
    Finset (PlateEventLabel d e P) :=
  (plateEventLabels T ev).filter fun i => x ∈ (C.descend i.1).carrier

theorem plateEndpointLabels_card (C : FrostmanCube d)
    (T : Finset (PlateAddr d × PlateAddr e)) {n : ℕ} (hT : plateDepth n T)
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (x : Fin d → ℝ) (K : ℕ) (hk : ∀ a, (ev a).length ≤ K) :
    (plateEndpointLabels C T ev x).card ≤ K := by
  classical
  by_cases h : (plateEndpointLabels C T ev x).Nonempty
  · obtain ⟨q,hq⟩ := h
    have hq' := Finset.mem_filter.mp hq
    have hq'' := (plateEventLabel_mem.mp hq'.1).1
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hq''
    have hlenq := (hT r hr).1
    have hsub : plateEndpointLabels C T ev x ⊆ (ev q.1).toFinset.image (Prod.mk q.1) := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      obtain ⟨ri,hri,hei⟩ := Finset.mem_image.mp (plateEventLabel_mem.mp hi'.1).1
      have heq : i.1 = q.1 :=
        C.descend_eq_of_mem _ _ (by rw [←hei, ←he, (hT ri hri).1,hlenq]) hi'.2 hq'.2
      refine Finset.mem_image.mpr ⟨i.2, List.mem_toFinset.mpr ?_, ?_⟩
      · rw [←heq]
        exact (plateEventLabel_mem.mp hi'.1).2
      · exact Prod.ext heq.symm rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      ((List.toFinset_card_le _).trans (hk q.1)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]; exact Nat.zero_le _

variable {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]

def platePairGap (C : FrostmanCube d) (D : FrostmanCube e)
    (i j : PlateEventLabel d e P) (label : PlateEventLabel d e P → (Fin e → ℝ) → H)
    (δ : ℝ) : Set ((Fin e → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ))) :=
  {p | (p.1,p.2.1) ∈ plateEventRelation C D i ∧
       (p.1,p.2.2) ∈ plateEventRelation C D j ∧
       δ < dist (label i p.1) (label j p.1)}

theorem platePairGap_measurable (C : FrostmanCube d) (D : FrostmanCube e)
    (i j : PlateEventLabel d e P) (label : PlateEventLabel d e P → (Fin e → ℝ) → H)
    (hl : ∀ i, Measurable (label i)) (δ : ℝ) :
    MeasurableSet (platePairGap C D i j label δ) := by
  exact ((measurable_fst.prodMk measurable_snd.fst) (plateEventRelation_measurable C D i)).inter
    (((measurable_fst.prodMk measurable_snd.snd) (plateEventRelation_measurable C D j)).inter
    (measurableSet_lt measurable_const (((hl i).comp measurable_fst).dist ((hl j).comp measurable_fst))))

def plateAllGaps (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e))
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (label : PlateEventLabel d e P → (Fin e → ℝ) → H) (δ : ℝ) :
    Set ((Fin e → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ))) :=
  ⋃ i ∈ plateEventLabels T ev, ⋃ j ∈ plateEventLabels T ev, platePairGap C D i j label δ

theorem plateAllGaps_measurable (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e))
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (label : PlateEventLabel d e P → (Fin e → ℝ) → H)
    (hl : ∀ i, Measurable (label i)) (δ : ℝ) :
    MeasurableSet (plateAllGaps C D T ev label δ) :=
  (plateEventLabels T ev).measurableSet_biUnion fun i _ =>
    (plateEventLabels T ev).measurableSet_biUnion fun j _ =>
      platePairGap_measurable C D i j label hl δ

theorem plateAllGaps_section_cover (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e))
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (label : PlateEventLabel d e P → (Fin e → ℝ) → H) (δ : ℝ)
    (x x' : Fin d → ℝ) :
    {y | (y,(x,x')) ∈ plateAllGaps C D T ev label δ} ⊆
    ⋃ i ∈ plateEndpointLabels C T ev x, ⋃ j ∈ plateEndpointLabels C T ev x',
      {y | (y,(x,x')) ∈ platePairGap C D i j label δ} := by
  classical
  intro y hy
  simp only [plateAllGaps,Set.mem_setOf_eq,Set.mem_iUnion] at hy ⊢
  obtain ⟨i,hi,j,hj,h⟩ := hy
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,h.1.2⟩,j,Finset.mem_filter.mpr ⟨hj,h.2.1.2⟩,h⟩

theorem plateAllGaps_mass (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Finset (PlateAddr d × PlateAddr e)) {n : ℕ} (hT : plateDepth n T)
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (label : PlateEventLabel d e P → (Fin e → ℝ) → H)
    (hl : ∀ i, Measurable (label i)) (δ : ℝ) (K : ℕ)
    (hk : ∀ a, (ev a).length ≤ K) (B : ℝ≥0∞)
    (hB : ∀ x x' i, i ∈ plateEndpointLabels C T ev x →
        ∀ j, j ∈ plateEndpointLabels C T ev x' →
          ν {y | (y,(x,x')) ∈ platePairGap C D i j label δ} ≤ B) :
    (ν.prod (μ.prod μ)) (plateAllGaps C D T ev label δ) ≤ (K:ℝ≥0∞)*K*B := by
  rw [Measure.prod_apply_symm (plateAllGaps_measurable C D T ev label hl δ)]
  calc
    _ ≤ ∫⁻ _ : (Fin d → ℝ) × (Fin d → ℝ), (K:ℝ≥0∞)*K*B ∂(μ.prod μ) := by
      apply lintegral_mono
      intro p
      exact PlatePairAverage.certificate_pair_union ν
        (plateEndpointLabels C T ev p.1) (plateEndpointLabels C T ev p.2) _
        (fun i j => {y | (y,(p.1,p.2)) ∈ platePairGap C D i j label δ}) B K K
        (by exact_mod_cast plateEndpointLabels_card C T hT ev p.1 K hk)
        (by exact_mod_cast plateEndpointLabels_card C T hT ev p.2 K hk)
        (plateAllGaps_section_cover C D T ev label δ p.1 p.2) (hB p.1 p.2)
    _ = _ := by simp

/-- The degree/geometry estimate is now paid entirely against the original
probabilities. The cluster premise refers to one earlier plate per fixed
reference point, not to a measurable choice of such a point. -/
theorem plateTrace_oriented_payment (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T F : Finset (PlateAddr d × PlateAddr e)) {n : ℕ} (hT : plateDepth n T)
    (w : PlateAddr e → ℝ) (pattern : PlateAddr d → P → Finset (PlateAddr e)) (τ : ℝ)
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (htrace : ∀ a, PlateRowTrace w (pattern a) τ (plateRow T a) (ev a) (plateRow F a))
    (label : PlateEventLabel d e P → (Fin e → ℝ) → H)
    (hl : ∀ i, Measurable (label i)) (δ : ℝ) (K : ℕ)
    (hk : ∀ a, (ev a).length ≤ K) (B M : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hB : ∀ x x' i, i ∈ plateEndpointLabels C T ev x →
        ∀ j, j ∈ plateEndpointLabels C T ev x' →
          ν {y | (y,(x,x')) ∈ platePairGap C D i j label δ} ≤ B)
    (hcluster : ∀ y x, (x,y) ∈ plateTableSet C D (T \ F) →
      μ {x' | (x',y) ∈ plateTableSet C D (T \ F) ∧
        (y,(x,x')) ∉ plateAllGaps C D T ev label δ} ≤ M) :
    (ν.prod μ) ((Prod.swap : (Fin e → ℝ) × (Fin d → ℝ) → _) ⁻¹'
      plateTableSet C D (T \ F)) ≤ M + ((K:ℝ≥0∞)*K*B) ^ (1/(2:ℝ)) := by
  let A : Set ((Fin e → ℝ) × (Fin d → ℝ)) := Prod.swap ⁻¹' plateTableSet C D (T \ F)
  let G := plateAllGaps C D T ev label δ
  have hm : MeasurableSet A := measurable_swap (plateTableSet_measurable C D _)
  have hg := plateAllGaps_measurable C D T ev label hl δ
  have h := PlatePairAverage.original_pair_payment μ ν A hm G hg M hMt hcluster
  apply h.trans
  apply add_le_add_left
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact (measure_mono (inter_subset_left.trans inter_subset_left)).trans
    (plateAllGaps_mass C D μ ν T hT ev label hl δ K hk B hB)

theorem plateTrace_cluster_from_earlier (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ))
    (T F : Finset (PlateAddr d × PlateAddr e))
    (w : PlateAddr e → ℝ) (pattern : PlateAddr d → P → Finset (PlateAddr e)) (τ : ℝ)
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (htrace : ∀ a, PlateRowTrace w (pattern a) τ (plateRow T a) (ev a) (plateRow F a))
    (label : PlateEventLabel d e P → (Fin e → ℝ) → H)
    (δ : ℝ) (Earlier : Set ((Fin d → ℝ) × (Fin e → ℝ)))
    (hsub : plateTableSet C D (T \ F) ⊆ Earlier)
    (band : (Fin e → ℝ) → H → Set (Fin d → ℝ)) (M : ℝ≥0∞)
    (hband : ∀ y i, μ ({x | (x,y) ∈ Earlier} ∩ band y (label i y)) ≤ M)
    (hgeom : ∀ y x x' i, i ∈ plateEventLabels T ev →
      ∀ j, j ∈ plateEventLabels T ev →
      (y,x) ∈ plateEventRelation C D i → (y,x') ∈ plateEventRelation C D j →
      dist (label i y) (label j y) ≤ δ → x' ∈ band y (label i y)) :
    ∀ y x, (x,y) ∈ plateTableSet C D (T \ F) →
      μ {x' | (x',y) ∈ plateTableSet C D (T \ F) ∧
        (y,(x,x')) ∉ plateAllGaps C D T ev label δ} ≤ M := by
  intro y x hx
  have he := plateEvent_union_exact C D T F w pattern τ ev htrace
  have hx' : (y,x) ∈ ⋃ i ∈ plateEventLabels T ev, plateEventRelation C D i := by
    rw [←he]; exact hx
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨i,hi,hr⟩ := hx'
  apply (measure_mono (show _ ⊆ {z | (z,y) ∈ Earlier} ∩ band y (label i y) from ?_)).trans (hband y i)
  intro z hz
  have hz' : (y,z) ∈ ⋃ j ∈ plateEventLabels T ev, plateEventRelation C D j := by
    rw [←he]; exact hz.1
  simp only [Set.mem_iUnion] at hz'
  obtain ⟨j,hj,hs⟩ := hz'
  refine ⟨hsub hz.1,hgeom y x z i hi j hj hr hs (le_of_not_gt ?_)⟩
  intro hgap
  apply hz.2
  simp only [plateAllGaps,Set.mem_iUnion]
  exact ⟨i,hi,j,hj,hr,hs,hgap⟩

theorem plateTable_swap_preimage (C : FrostmanCube d) (D : FrostmanCube e)
    (T : Finset (PlateAddr d × PlateAddr e)) :
    (Prod.swap : (Fin e → ℝ) × (Fin d → ℝ) → _) ⁻¹' plateTableSet C D T =
      plateTableSet D C (plateSwap T) := by
  ext p
  rcases p with ⟨y,x⟩
  change (x,y) ∈ plateTableSet C D T ↔ (y,x) ∈ plateTableSet D C (plateSwap T)
  rw [plateTable_mem,plateTable_mem]
  constructor
  · rintro ⟨a,b,h,ha,hb⟩
    exact ⟨b,a,mem_plateSwap.mpr h,hb,ha⟩
  · rintro ⟨b,a,h,hb,ha⟩
    exact ⟨a,b,mem_plateSwap.mp h,ha,hb⟩

theorem plateTable_swap_mass (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Finset (PlateAddr d × PlateAddr e)) :
    (ν.prod μ) (plateTableSet D C (plateSwap T)) = (μ.prod ν) (plateTableSet C D T) := by
  rw [←plateTable_swap_preimage, ← Measure.prod_swap, Measure.map_apply measurable_swap]
  · congr 1
  · exact measurable_swap (plateTableSet_measurable C D T)

/-- The first and reverse trace estimates contribute exactly once to the
actual stage loss. In particular, there is no cell-count factor in this
last payment step. -/
theorem plateStage_payment_add (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Q : Type*} {n : ℕ} {T : Finset (PlateAddr d × PlateAddr e)} (hT : plateDepth n T)
    {band : PlateAddr d → P → Set (Fin e → ℝ)}
    {revBand : PlateAddr e → Q → Set (Fin d → ℝ)} {τ : ℝ}
    (s : PlateStageData C D μ ν n T band revBand τ)
    (L₁ L₂ : ℝ≥0∞)
    (h₁ : (ν.prod μ) (plateTableSet D C (plateSwap (T \ s.firstTable))) ≤ L₁)
    (h₂ : (μ.prod ν) (plateTableSet C D (s.firstTable \ s.table)) ≤ L₂) :
    (μ.prod ν) (plateTableSet C D (T \ s.table)) ≤ L₁+L₂ := by
  have hf : plateDepth n s.firstTable := fun p hp => hT p (s.firstSub hp)
  have hs : plateDepth n s.table := fun p hp => hf p (s.tableSub hp)
  rw [plateTable_swap_mass C D μ ν] at h₁
  have h := plateTable_two_deletions C D T s.firstTable s.table n hT hf hs s.firstSub s.tableSub
  rw [h.2]
  exact (measure_union_le _ _).trans (add_le_add h₁ h₂)

theorem plateStage_first_endpoint_card (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    {Q : Type*} {n : ℕ} {T : Finset (PlateAddr d × PlateAddr e)} (hT : plateDepth n T)
    {band : PlateAddr d → P → Set (Fin e → ℝ)}
    {revBand : PlateAddr e → Q → Set (Fin d → ℝ)} {τ : ℝ}
    (s : PlateStageData C D μ ν n T band revBand τ) (x : Fin d → ℝ) :
    ((plateEndpointLabels C T s.first x).card : ℝ) ≤ 1/τ := by
  have h := plateEndpointLabels_card C T hT s.first x ⌊1/τ⌋₊ (fun a =>
    Nat.le_floor (s.countFirst a))
  have hnon : 0 ≤ 1/τ := (Nat.cast_nonneg (s.first []).length).trans (s.countFirst [])
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hnon)

theorem plateStage_reverse_endpoint_card (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    {Q : Type*} [DecidableEq Q] {n : ℕ} {T : Finset (PlateAddr d × PlateAddr e)} (hT : plateDepth n T)
    {band : PlateAddr d → P → Set (Fin e → ℝ)}
    {revBand : PlateAddr e → Q → Set (Fin d → ℝ)} {τ : ℝ}
    (s : PlateStageData C D μ ν n T band revBand τ) (y : Fin e → ℝ) :
    ((plateEndpointLabels D (plateSwap s.firstTable) s.reverse y).card : ℝ) ≤ 1/τ := by
  have hf : plateDepth n s.firstTable := fun p hp => hT p (s.firstSub hp)
  have h := plateEndpointLabels_card D (plateSwap s.firstTable) (plateSwap_depth hf)
    s.reverse y ⌊1/τ⌋₊ (fun b => Nat.le_floor (s.countReverse b))
  have hnon : 0 ≤ 1/τ := (Nat.cast_nonneg (s.reverse []).length).trans (s.countReverse [])
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hnon)

end
end FrostmanCube
end Falconer
