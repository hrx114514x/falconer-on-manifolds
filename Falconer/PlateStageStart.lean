import Falconer.PlateStageSequence
import Falconer.PlateCoarseAssembly
import Falconer.PlateInitialLoss

/-! Start-depth-aware coarse preparation. Before the prescribed start there
is only physical refinement; no original pair is discarded. -/
open Set MeasureTheory
open scoped ENNReal BigOperators Topology
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d e : ℕ} {P Q : Type*}
variable (C : FrostmanCube d) (D : FrostmanCube e)
  (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (band : ℕ → PlateAddr d → P → Set (Fin e → ℝ))
  (revBand : ℕ → PlateAddr e → Q → Set (Fin d → ℝ))
  (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) (start : ℕ)

/-- The first deletion can occur in the step from start to start+1. -/
def plateDelayedSeq : (j : ℕ) → {T : Finset (PlateAddr d × PlateAddr e) // plateDepth j T}
  | 0 => ⟨{([],[])},by simp [plateDepth]⟩
  | j+1 =>
    let prev := plateDelayedSeq j
    let R := plateRefine prev.1 1
    let hR := plateRefine_depth prev.1 j 1 prev.2
    if start ≤ j then
      let s := choosePlateStage C D μ ν (j+1) R hR
        (band (j+1)) (revBand (j+1)) (τ (j+1)) (hτ (j+1))
      ⟨s.table,fun p hp => hR p (s.firstSub (s.tableSub hp))⟩
    else ⟨R,hR⟩

def plateDelayedChoice (j : ℕ) :
    PlateStageData C D μ ν (j+1)
      (plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start j).1 1)
      (band (j+1)) (revBand (j+1)) (τ (j+1)) :=
  choosePlateStage C D μ ν (j+1) _
    (plateRefine_depth _ j 1 (plateDelayedSeq C D μ ν band revBand τ hτ start j).2)
    (band (j+1)) (revBand (j+1)) (τ (j+1)) (hτ (j+1))

theorem plateDelayedSeq_active (j : ℕ) (hj : start ≤ j) :
    (plateDelayedSeq C D μ ν band revBand τ hτ start (j+1)).1 =
      (plateDelayedChoice C D μ ν band revBand τ hτ start j).table := by
  rw [plateDelayedSeq]
  simp only [if_pos hj,plateDelayedChoice]

theorem plateDelayedSeq_inactive (j : ℕ) (hj : j < start) :
    (plateDelayedSeq C D μ ν band revBand τ hτ start (j+1)).1 =
      plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start j).1 1 := by
  rw [plateDelayedSeq]
  simp only [if_neg (Nat.not_le.mpr hj)]

theorem plateDelayedSeq_refinement (j : ℕ) :
    (plateDelayedSeq C D μ ν band revBand τ hτ start (j+1)).1 ⊆
      plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start j).1 1 := by
  by_cases hj : start ≤ j
  · rw [plateDelayedSeq_active C D μ ν band revBand τ hτ start j hj]
    let s := plateDelayedChoice C D μ ν band revBand τ hτ start j
    exact s.tableSub.trans s.firstSub
  · rw [plateDelayedSeq_inactive C D μ ν band revBand τ hτ start j (Nat.lt_of_not_ge hj)]

def plateDelayedSet (j : ℕ) : Set ((Fin d → ℝ) × (Fin e → ℝ)) :=
  plateTableSet C D (plateDelayedSeq C D μ ν band revBand τ hτ start j).1

theorem plateDelayedSet_antitone : Antitone (plateDelayedSet C D μ ν band revBand τ hτ start) :=
  plateTable_antitone C D _ (plateDelayedSeq_refinement C D μ ν band revBand τ hτ start)

theorem plateDelayedSet_inactive (j : ℕ) (hj : j < start) :
    plateDelayedSet C D μ ν band revBand τ hτ start (j+1) =
      plateDelayedSet C D μ ν band revBand τ hτ start j := by
  unfold plateDelayedSet
  rw [plateDelayedSeq_inactive C D μ ν band revBand τ hτ start j hj,plateRefine_exact]

theorem plateDelayedSet_full (j : ℕ) (hj : j ≤ start) :
    plateDelayedSet C D μ ν band revBand τ hτ start j = C.carrier ×ˢ D.carrier := by
  induction j with
  | zero =>
    ext p
    rcases p with ⟨x,y⟩
    simp [plateDelayedSet,plateDelayedSeq,plateTable_mem,descend]
  | succ j ih =>
    rw [plateDelayedSet_inactive C D μ ν band revBand τ hτ start j (by omega)]
    exact ih (by omega)

theorem plateDelayedSet_zero_loss (j : ℕ) (hj : j < start) :
    (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start j \
      plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) = 0 := by
  rw [plateDelayedSet_inactive C D μ ν band revBand τ hτ start j hj,sdiff_self]
  simp

theorem plateDelayedSeq_bands (j : ℕ) (hj : start ≤ j) :
    (∀ a p, ν (plateRowSet D (plateDelayedSeq C D μ ν band revBand τ hτ start (j+1)).1 a ∩ band (j+1) a p) ≤
      ENNReal.ofReal (τ (j+1))) ∧
    (∀ b q, μ (plateRowSet C (plateSwap (plateDelayedSeq C D μ ν band revBand τ hτ start (j+1)).1) b ∩ revBand (j+1) b q) ≤
      ENNReal.ofReal (τ (j+1))) := by
  rw [plateDelayedSeq_active C D μ ν band revBand τ hτ start j hj]
  let s := plateDelayedChoice C D μ ν band revBand τ hτ start j
  exact ⟨s.firstBound,s.reverseBound⟩

/-- The actual initial batch pays its union of deleted original pairs,
rather than summing potentially overlapping enlarged plate bounds. -/
theorem plateDelayedSet_batch (J : ℕ) (hJ : start ≤ J) :
    plateDelayedSet C D μ ν band revBand τ hτ start start \
      plateDelayedSet C D μ ν band revBand τ hτ start J =
      ⋃ j ∈ Finset.Ico start J,
        plateDelayedSet C D μ ν band revBand τ hτ start j \
          plateDelayedSet C D μ ν band revBand τ hτ start (j+1) := by
  let G := plateDelayedSet C D μ ν band revBand τ hτ start
  have hG := plateDelayedSet_antitone C D μ ν band revBand τ hτ start
  change G start \ G J = _
  ext x
  simp only [Set.mem_diff, Set.mem_iUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨hx,hnot⟩
    by_contra! h
    have hall : ∀ n : ℕ, n ≤ J-start → x ∈ G (start+n) := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        intro hn
        have hm := ih (by omega)
        have hk : start+n < J := by omega
        simpa [Nat.add_assoc] using h (start+n) ⟨by omega,hk⟩ hm
    exact hnot (by have he : start+(J-start) = J := by omega
                   simpa [he] using hall (J-start) le_rfl)
  · rintro ⟨j,⟨hj,hj'⟩,hx,hn⟩
    exact ⟨hG hj hx,fun h => hn (hG (by omega) h)⟩

/-- The complete finite certificate batch for a fixed family of
row addresses (for instance, the uniquely occupied row of a pin at each
depth). Labels include their stage, so repeated geometric certificates
at different depths do not collapse into one. -/
def plateDelayedBatchFirst (J : ℕ) (a : ℕ → PlateAddr d) :
    Finset (ℕ × (P × Finset (PlateAddr e))) := by
  classical
  exact (Finset.Ico start J).biUnion fun j =>
    ((plateDelayedChoice C D μ ν band revBand τ hτ start j).first (a j)).toFinset.image
      (fun p => (j,p))

theorem plateDelayedBatchFirst_mem (J : ℕ) (a : ℕ → PlateAddr d)
    (j : ℕ) (p : P × Finset (PlateAddr e)) :
    (j,p) ∈ plateDelayedBatchFirst C D μ ν band revBand τ hτ start J a ↔
      start ≤ j ∧ j < J ∧
        p ∈ (plateDelayedChoice C D μ ν band revBand τ hτ start j).first (a j) := by
  classical
  unfold plateDelayedBatchFirst
  simp only [Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨k,⟨hk,hk'⟩,q,hq,he⟩
    have hkj : k = j := congrArg Prod.fst he
    have hqp : q = p := congrArg Prod.snd he
    subst k
    subst q
    exact ⟨hk,hk',hq⟩
  · rintro ⟨hj,hj',hp⟩
    exact ⟨j,⟨hj,hj'⟩,p,hp,rfl⟩

theorem plateDelayedBatchFirst_card (J : ℕ) (a : ℕ → PlateAddr d) :
    ((plateDelayedBatchFirst C D μ ν band revBand τ hτ start J a).card : ℝ) ≤
      ∑ j ∈ Finset.Ico start J, 1/τ (j+1) := by
  classical
  let F : ℕ → Finset (ℕ × (P × Finset (PlateAddr e))) := fun j =>
    ((plateDelayedChoice C D μ ν band revBand τ hτ start j).first (a j)).toFinset.image (fun p => (j,p))
  change (((Finset.Ico start J).biUnion F).card : ℝ) ≤ _
  calc
    _ ≤ ((∑ j ∈ Finset.Ico start J, (F j).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Ico start J, ((F j).card : ℝ) := by push_cast; rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply le_trans _ ((plateDelayedChoice C D μ ν band revBand τ hτ start j).countFirst (a j))
      have hc : (F j).card ≤ ((plateDelayedChoice C D μ ν band revBand τ hτ start j).first (a j)).length :=
        Finset.card_image_le.trans (List.toFinset_card_le _)
      exact_mod_cast hc

def plateDelayedBatchReverse (J : ℕ) (a : ℕ → PlateAddr e) :
    Finset (ℕ × (Q × Finset (PlateAddr d))) := by
  classical
  exact (Finset.Ico start J).biUnion fun j =>
    ((plateDelayedChoice C D μ ν band revBand τ hτ start j).reverse (a j)).toFinset.image
      (fun p => (j,p))

theorem plateDelayedBatchReverse_mem (J : ℕ) (a : ℕ → PlateAddr e)
    (j : ℕ) (p : Q × Finset (PlateAddr d)) :
    (j,p) ∈ plateDelayedBatchReverse C D μ ν band revBand τ hτ start J a ↔
      start ≤ j ∧ j < J ∧
        p ∈ (plateDelayedChoice C D μ ν band revBand τ hτ start j).reverse (a j) := by
  classical
  unfold plateDelayedBatchReverse
  simp only [Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨k,⟨hk,hk'⟩,q,hq,he⟩
    have hkj : k = j := congrArg Prod.fst he
    have hqp : q = p := congrArg Prod.snd he
    subst k
    subst q
    exact ⟨hk,hk',hq⟩
  · rintro ⟨hj,hj',hp⟩
    exact ⟨j,⟨hj,hj'⟩,p,hp,rfl⟩

theorem plateDelayedBatchReverse_card (J : ℕ) (a : ℕ → PlateAddr e) :
    ((plateDelayedBatchReverse C D μ ν band revBand τ hτ start J a).card : ℝ) ≤
      ∑ j ∈ Finset.Ico start J, 1/τ (j+1) := by
  classical
  let F : ℕ → Finset (ℕ × (Q × Finset (PlateAddr d))) := fun j =>
    ((plateDelayedChoice C D μ ν band revBand τ hτ start j).reverse (a j)).toFinset.image (fun p => (j,p))
  change (((Finset.Ico start J).biUnion F).card : ℝ) ≤ _
  calc
    _ ≤ ((∑ j ∈ Finset.Ico start J, (F j).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Ico start J, ((F j).card : ℝ) := by push_cast; rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply le_trans _ ((plateDelayedChoice C D μ ν band revBand τ hτ start j).countReverse (a j))
      have hc : (F j).card ≤ ((plateDelayedChoice C D μ ν band revBand τ hτ start j).reverse (a j)).length :=
        Finset.card_image_le.trans (List.toFinset_card_le _)
      exact_mod_cast hc

/-- A genuine forward deletion from a prescribed pin row is recorded
in its actual finite, stage-tagged initial batch. -/
theorem plateDelayedBatch_first_label (J : ℕ) (a : ℕ → PlateAddr d)
    (j : ℕ) (hj : start ≤ j) (hj' : j < J) (b : PlateAddr e)
    (h : (a j,b) ∈ (plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start j).1 1) \
      (plateDelayedChoice C D μ ν band revBand τ hτ start j).firstTable) :
    ∃ p : P × Finset (PlateAddr e),
      (j,p) ∈ plateDelayedBatchFirst C D μ ν band revBand τ hτ start J a ∧ b ∈ p.2 := by
  let s := plateDelayedChoice C D μ ν band revBand τ hτ start j
  obtain ⟨p,hp,hb⟩ := (plateTable_removed_label_iff _ _ _ _ _ _ s.traceFirst (a j) b).mp h
  exact ⟨p,(plateDelayedBatchFirst_mem C D μ ν band revBand τ hτ start J a j p).mpr
    ⟨hj,hj',hp⟩,hb⟩

/-- Reverse deletion labels are recorded against the same original
surviving first-orientation table, and the two batches are separate. -/
theorem plateDelayedBatch_reverse_label (J : ℕ) (b : ℕ → PlateAddr e)
    (j : ℕ) (hj : start ≤ j) (hj' : j < J) (a : PlateAddr d)
    (h : (a,b j) ∈ (plateDelayedChoice C D μ ν band revBand τ hτ start j).firstTable \
      (plateDelayedChoice C D μ ν band revBand τ hτ start j).table) :
    ∃ p : Q × Finset (PlateAddr d),
      (j,p) ∈ plateDelayedBatchReverse C D μ ν band revBand τ hτ start J b ∧ a ∈ p.2 := by
  let s := plateDelayedChoice C D μ ν band revBand τ hτ start j
  have hswap : (b j,a) ∈ plateSwap s.firstTable \ plateSwap s.table := by
    simpa using h
  obtain ⟨p,hp,ha⟩ := (plateTable_removed_label_iff _ _ _ _ _ _ s.traceReverse (b j) a).mp hswap
  exact ⟨p,(plateDelayedBatchReverse_mem C D μ ν band revBand τ hτ start J b j p).mpr
    ⟨hj,hj',hp⟩,ha⟩

/-- The two actual orientation-specific deleted sets in the active stage. -/
def plateDelayedFirstLoss (j : ℕ) :
    Set ((Fin d → ℝ) × (Fin e → ℝ)) :=
  plateTableSet C D (plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start j).1 1 \
    (plateDelayedChoice C D μ ν band revBand τ hτ start j).firstTable)

def plateDelayedReverseLoss (j : ℕ) :
    Set ((Fin d → ℝ) × (Fin e → ℝ)) :=
  plateTableSet C D ((plateDelayedChoice C D μ ν band revBand τ hτ start j).firstTable \
    (plateDelayedChoice C D μ ν band revBand τ hτ start j).table)

theorem plateDelayedLoss_split (j : ℕ) (hj : start ≤ j) :
    Disjoint (plateDelayedFirstLoss C D μ ν band revBand τ hτ start j)
      (plateDelayedReverseLoss C D μ ν band revBand τ hτ start j) ∧
    plateDelayedSet C D μ ν band revBand τ hτ start j \
      plateDelayedSet C D μ ν band revBand τ hτ start (j+1) =
      plateDelayedFirstLoss C D μ ν band revBand τ hτ start j ∪
        plateDelayedReverseLoss C D μ ν band revBand τ hτ start j := by
  let s := plateDelayedChoice C D μ ν band revBand τ hτ start j
  let R := plateRefine (plateDelayedSeq C D μ ν band revBand τ hτ start j).1 1
  have hR := plateRefine_depth _ j 1 (plateDelayedSeq C D μ ν band revBand τ hτ start j).2
  have hF : plateDepth (j+1) s.firstTable := fun p hp => hR p (s.firstSub hp)
  have hT : plateDepth (j+1) s.table := fun p hp => hF p (s.tableSub hp)
  obtain ⟨hd,he⟩ := plateTable_two_deletions C D R s.firstTable s.table (j+1)
    hR hF hT s.firstSub s.tableSub
  refine ⟨hd,?_⟩
  unfold plateDelayedSet
  rw [plateDelayedSeq_active C D μ ν band revBand τ hτ start j hj,
    ← plateRefine_exact C D (plateDelayedSeq C D μ ν band revBand τ hτ start j).1 1]
  change plateTableSet C D R \ plateTableSet C D s.table = _
  rw [← plateTable_sdiff_exact C D R s.table (j+1) hR hT]
  exact he

/-- The initial batch consists only of the union of the original two
orientation batches, to which the uniform diffuse and transversal
pair estimates can be applied once per orientation. -/
theorem plateDelayedBatch_split_mass (J : ℕ) (hJ : start ≤ J)
    (B₁ B₂ : ℝ≥0∞)
    (h₁ : (μ.prod ν) (⋃ j ∈ Finset.Ico start J,
      plateDelayedFirstLoss C D μ ν band revBand τ hτ start j) ≤ B₁)
    (h₂ : (μ.prod ν) (⋃ j ∈ Finset.Ico start J,
      plateDelayedReverseLoss C D μ ν band revBand τ hτ start j) ≤ B₂) :
    (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start start \
      plateDelayedSet C D μ ν band revBand τ hτ start J) ≤ B₁ + B₂ := by
  rw [plateDelayedSet_batch C D μ ν band revBand τ hτ start J hJ]
  apply (measure_mono (show (⋃ j ∈ Finset.Ico start J,
      plateDelayedSet C D μ ν band revBand τ hτ start j \
        plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) ⊆
      (⋃ j ∈ Finset.Ico start J, plateDelayedFirstLoss C D μ ν band revBand τ hτ start j) ∪
      (⋃ j ∈ Finset.Ico start J, plateDelayedReverseLoss C D μ ν band revBand τ hτ start j) from by
        intro x hx
        obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp hx
        rw [(plateDelayedLoss_split C D μ ν band revBand τ hτ start j (Finset.mem_Ico.mp hj).1).2] at hx
        rcases hx with hx | hx
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨j,hj,hx⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,hx⟩))).trans
  exact (measure_union_le _ _).trans (add_le_add h₁ h₂)

/-- Deletion after the initial batch has a geometric budget in the
same original product probability measure. -/
theorem plateDelayedSet_limit_mass (J : ℕ) (hJ : start ≤ J)
    (hμ : μ C.carrier = 1) (hν : ν D.carrier = 1)
    (M B K q : ℝ≥0∞)
    (hbatch : (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start start \
      plateDelayedSet C D μ ν band revBand τ hτ start J) ≤ B)
    (hlate : ∀ j ≥ J, (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start j \
      plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) ≤ K*q^j)
    (hfin : B + K*q^J*(1-q)⁻¹ ≠ ⊤)
    (hbudget : M + (B + K*q^J*(1-q)⁻¹) ≤ 1) :
    M ≤ (μ.prod ν) (⋂ j, plateDelayedSet C D μ ν band revBand τ hτ start j) := by
  let G := plateDelayedSet C D μ ν band revBand τ hτ start
  let L := ⋂ j, G j
  have hG := plateDelayedSet_antitone C D μ ν band revBand τ hτ start
  have hm (j : ℕ) : MeasurableSet (G j) := plateTableSet_measurable C D _
  have hL : MeasurableSet L := MeasurableSet.iInter hm
  have hmass : (μ.prod ν) (G start) = 1 := by
    change (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start start) = 1
    rw [plateDelayedSet_full C D μ ν band revBand τ hτ start start le_rfl,
      Measure.prod_prod,hμ,hν,one_mul]
  have htail : (μ.prod ν) (G J \ L) ≤ K*q^J*(1-q)⁻¹ := by
    change (μ.prod ν) (G J \ ⋂ j,G j) ≤ _
    rw [plate_nested_tail_set G hG J]
    exact plate_geometric_measure_tail (μ.prod ν) (fun n => G n \ G (n+1)) K q J
      (fun n => hlate _ (Nat.le_add_right J n))
  have hsub : G start \ L ⊆ (G start \ G J) ∪ (G J \ L) := by
    intro x hx
    by_cases hj : x ∈ G J
    · exact Or.inr ⟨hj,hx.2⟩
    · exact Or.inl ⟨hx.1,hj⟩
  have hremoved : (μ.prod ν) (G start \ L) ≤ B + K*q^J*(1-q)⁻¹ :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hbatch htail))
  have hsplit : (μ.prod ν) (G start \ L) + (μ.prod ν) L = 1 := by
    have h := measure_diff_add_inter (μ:=μ.prod ν) (G start) hL
    rwa [inter_eq_right.mpr (iInter_subset G start),hmass] at h
  apply ENNReal.le_of_add_le_add_left hfin
  calc
    B + K*q^J*(1-q)⁻¹ + M = M + (B + K*q^J*(1-q)⁻¹) := add_comm _ _
    _ ≤ 1 := hbudget
    _ = (μ.prod ν) (G start \ L) + (μ.prod ν) L := hsplit.symm
    _ ≤ B + K*q^J*(1-q)⁻¹ + (μ.prod ν) L := add_le_add_right hremoved _

/-- Conditional end-to-end initial diffuse and transverse payment on the
actual delayed coarse construction. The two initial bounds are the
original-measure pair-averaging outputs and must be proved geometrically,
rather than assumed for normalized or resampled relations. -/
theorem plateDelayedCoarse_positive (J : ℕ) (hJ : start ≤ J)
    (hμ : μ C.carrier = 1) (hν : ν D.carrier = 1)
    (M M₁ M₂ E₁ E₂ K q : ℝ≥0∞) (ω : ℝ) (hω : 0 < ω)
    (h₁ : (μ.prod ν) (⋃ j ∈ Finset.Ico start J,
      plateDelayedFirstLoss C D μ ν band revBand τ hτ start j) ≤
        M₁ + E₁ ^ (1/(2:ℝ)))
    (h₂ : (μ.prod ν) (⋃ j ∈ Finset.Ico start J,
      plateDelayedReverseLoss C D μ ν band revBand τ hτ start j) ≤
        M₂ + E₂ ^ (1/(2:ℝ)))
    (hlate : ∀ j ≥ J, (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ start j \
      plateDelayedSet C D μ ν band revBand τ hτ start (j+1)) ≤ K*q^j)
    (hfin : (M₁ + E₁^(1/(2:ℝ)) + (M₂ + E₂^(1/(2:ℝ)))) +
        K*q^J*(1-q)⁻¹ ≠ ⊤)
    (hbudget : M + ((M₁ + E₁^(1/(2:ℝ)) + (M₂ + E₂^(1/(2:ℝ)))) +
        K*q^J*(1-q)⁻¹) ≤ 1) :
    M ≤ (μ.prod ν) (⋂ N, plateCoarseSet C D
      (fun j => (plateDelayedSeq C D μ ν band revBand τ hτ start j).1) ω N) := by
  rw [plateCoarseSet_limit C D _ ω hω (plateDelayedSeq_refinement C D μ ν band revBand τ hτ start)]
  exact plateDelayedSet_limit_mass C D μ ν band revBand τ hτ start J hJ hμ hν
    M _ K q (plateDelayedBatch_split_mass C D μ ν band revBand τ hτ start J hJ _ _ h₁ h₂)
    hlate hfin hbudget

end
end FrostmanCube
end Falconer
