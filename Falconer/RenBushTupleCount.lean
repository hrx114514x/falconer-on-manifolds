import Falconer.RenGramWitness

/-! Count all valid finite greedy tuples, rather than using a measurable
choice or counting one arbitrary chosen tuple per base point. -/
open Set Submodule
open scoped BigOperators
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def renBushTuples (S : Finset E) (p₀ : E) (r : ℝ) (m : ℕ) : Finset (Fin m → E) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin m => S)).filter (fun p =>
    ∀ i, ∀ u ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio i), r ≤ ‖p i-p₀-u‖)

theorem renBushTuples_mem {S : Finset E} {p₀ : E} {r : ℝ} {m : ℕ} (p : Fin m → E) :
    p ∈ renBushTuples S p₀ r m ↔ (∀ i, p i ∈ S) ∧
      ∀ i, ∀ u ∈ Submodule.span ℝ ((fun j => p j-p₀) '' Set.Iio i), r ≤ ‖p i-p₀-u‖ := by
  classical
  simp [renBushTuples, Fintype.mem_piFinset]

def renBushExtensions (S : Finset E) (p₀ : E) (r : ℝ) {m : ℕ} (p : Fin m → E) : Finset E := by
  classical
  exact S.filter fun x => ∀ u ∈ Submodule.span ℝ (Set.range (fun j => p j-p₀)), r ≤ ‖x-p₀-u‖

theorem renBushExtensions_card (S : Finset E) (p₀ : E) (r : ℝ) {m : ℕ}
    (p : Fin m → E) (K : ℕ)
    (h : letI := Classical.propDecidable
      (S.filter (fun x => ∃ u ∈ Submodule.span ℝ (Set.range (fun j => p j-p₀)),
        ‖x-p₀-u‖ < r)).card + K ≤ S.card) :
    K ≤ (renBushExtensions S p₀ r p).card := by
  classical
  let Bad := S.filter (fun x => ∃ u ∈ Submodule.span ℝ (Set.range (fun j => p j-p₀)),
    ‖x-p₀-u‖ < r)
  have he : renBushExtensions S p₀ r p = S \ Bad := by
    ext x
    simp [renBushExtensions,Bad,not_lt, and_assoc]
    aesop
  rw [he, Finset.card_sdiff (Finset.filter_subset _ _)]
  change Bad.card+K ≤ S.card at h
  change K ≤ S.card-Bad.card
  omega

theorem renBushSnoc_mem {S : Finset E} {p₀ : E} {r : ℝ} {m : ℕ}
    (p : Fin m → E) (x : E) (hp : p ∈ renBushTuples S p₀ r m)
    (hx : x ∈ renBushExtensions S p₀ r p) :
    Fin.snoc p x ∈ renBushTuples S p₀ r (m+1) := by
  classical
  obtain ⟨hp,hspan⟩ := (renBushTuples_mem p).mp hp
  have hx' : x ∈ S ∧ ∀ u ∈ Submodule.span ℝ (Set.range (fun j => p j-p₀)), r ≤ ‖x-p₀-u‖ := by
    simpa [renBushExtensions] using hx
  obtain ⟨hx,havoid⟩ := hx'
  let P : Fin (m+1) → E := Fin.snoc p x
  apply (renBushTuples_mem P).mpr
  refine ⟨?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [P] using hx
    · simpa [P] using hp j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro u hu
      rw [show P (Fin.last m) = x by simp [P]]
      apply havoid u
      apply (span_mono ?_) hu
      rintro _ ⟨j,hj,rfl⟩
      refine Fin.lastCases ?_ (fun l => ?_) j hj
      · intro hh
        exact (lt_irrefl _ (show Fin.last m < Fin.last m from hh)).elim
      · intro hh
        exact ⟨l,by simp [P]⟩
    · intro u hu
      rw [show P j.castSucc = p j by simp [P]]
      apply hspan j u
      apply (span_mono ?_) hu
      rintro _ ⟨l,hl,rfl⟩
      refine Fin.lastCases ?_ (fun z => ?_) l hl
      · intro hh
        exact (not_lt_of_ge (Fin.le_last j.castSucc) (show Fin.last m < j.castSucc from hh)).elim
      · intro hh
        exact ⟨z,Fin.castSucc_lt_castSucc_iff.mp hh,by simp [P]⟩

/-- Every admissible prefix has at least K children, and the children's
snoc images are disjoint for distinct prefixes. Thus the number of
valid n-tuples is at least K^n. -/
theorem renBushTuples_card_lower (S : Finset E) (p₀ : E) (r : ℝ) (n K : ℕ)
    (h : ∀ V : Submodule ℝ E, Module.finrank ℝ V < n →
      letI := Classical.propDecidable
      (S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r)).card + K ≤ S.card) :
    K^n ≤ (renBushTuples S p₀ r n).card := by
  classical
  have hmain : ∀ m ≤ n, K^m ≤ (renBushTuples S p₀ r m).card := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hu : (fun i : Fin 0 => Fin.elim0 i : Fin 0 → E) ∈ renBushTuples S p₀ r 0 :=
        (renBushTuples_mem _).mpr ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      simpa using Finset.card_pos.mpr ⟨_,hu⟩
    | succ m ih =>
      intro hm
      let T := renBushTuples S p₀ r m
      let exts := fun p : Fin m → E => (renBushExtensions S p₀ r p).image (fun x : E => (Fin.snoc p x : Fin (m+1) → E))
      have hcard (p : Fin m → E) : K ≤ (exts p).card := by
        unfold exts
        rw [Finset.card_image_of_injective]
        · apply renBushExtensions_card S p₀ r p K
          exact h _ ((renSpan_range_finrank_le (fun j => p j-p₀)).trans_lt (by omega))
        · intro x y he
          simpa using congrFun he (Fin.last m)
      have hdis : (↑T : Set (Fin m → E)).PairwiseDisjoint exts := by
        intro p hp q hq hpq
        change Disjoint (exts p) (exts q)
        rw [Finset.disjoint_left]
        intro f hf hf'
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hf
        obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hf'
        apply hpq
        funext j
        simpa using congrFun (he.trans he'.symm) j.castSucc
      have hsub : T.biUnion exts ⊆ renBushTuples S p₀ r (m+1) := by
        intro f hf
        obtain ⟨p,hp,hf⟩ := Finset.mem_biUnion.mp hf
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
        exact renBushSnoc_mem p x hp hx
      calc
        _ = K^m*K := by rw [pow_succ]
        _ ≤ T.card*K := Nat.mul_le_mul_right K (ih (by omega))
        _ = ∑ _p ∈ T,K := by simp [nsmul_eq_mul]
        _ ≤ ∑ p ∈ T,(exts p).card := Finset.sum_le_sum (fun p _ => hcard p)
        _ = (T.biUnion exts).card := (Finset.card_biUnion hdis).symm
        _ ≤ _ := Finset.card_le_card hsub
  exact hmain n le_rfl


/-- Exact-rank plane incidence bounds suffice for the full tuple count. -/
theorem renBushTuples_exactPlane_card_lower (S : Finset E) (p₀ : E) (r : ℝ) (n K : ℕ)
    (hn : 0 < n) (hd : n-1 ≤ Module.finrank ℝ E)
    (h : ∀ V : Submodule ℝ E, Module.finrank ℝ V = n-1 →
      letI := Classical.propDecidable
      (S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r)).card + K ≤ S.card) :
    K^n ≤ (renBushTuples S p₀ r n).card := by
  classical
  apply renBushTuples_card_lower S p₀ r n K
  intro V hV
  obtain ⟨W,hVW,hW⟩ := renSpan_extend_rank V (n-1) (by omega) hd
  have he : (S.filter (fun p => ∃ u ∈ V, ‖p-p₀-u‖ < r)).card ≤
      (S.filter (fun p => ∃ u ∈ W, ‖p-p₀-u‖ < r)).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,u,hu,hnear⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,u,hVW hu,hnear⟩
  exact (Nat.add_le_add_right he K).trans (h W hW)

/-- Every counted tuple has the full geometric Gram lower bound,
not merely one witness extracted from its bush. -/
theorem renBushTuple_gram_lower {S : Finset E} {p₀ : E} {r B : ℝ} {n : ℕ}
    (p : Fin n → E) (hp : p ∈ renBushTuples S p₀ r n)
    (hr : 0 < r) (hB : 0 < B) (hsize : ∀ p ∈ S, ‖p-p₀‖ ≤ B) :
    (∀ i, p i ≠ p₀) ∧ Function.Injective p ∧
      (r/B)^(2*n) ≤ (renGram (fun i => renUnit (p i-p₀))).det ∧
      ∀ (w : Fin n → E) (η : ℝ), 0 ≤ η → (∀ i, ‖w i‖ ≤ 1) →
        (∀ i, ‖renUnit (p i-p₀)-w i‖ ≤ η) →
        (n.factorial:ℝ)*(n:ℝ)*(2*η) ≤ (r/B)^(2*n)/2 →
        (r/B)^(2*n)/2 ≤ (renGram w).det := by
  obtain ⟨hp,hav⟩ := (renBushTuples_mem p).mp hp
  obtain ⟨hne,hinj⟩ := renGreedy_distinct p₀ p r hr hav
  refine ⟨hne,hinj,renGram_unit_lower (fun i => p i-p₀) r B hr hB (fun i => hsize _ (hp i)) hav,?_⟩
  intro w η hη hw herr hsmall
  exact renGram_unit_stable_lower (fun i => p i-p₀) w r B η hr hB hη
    (fun i => hsize _ (hp i)) hav hw herr hsmall

theorem renBushTuples_subset_common {S P : Finset E} (h : S ⊆ P) (p₀ : E) (r : ℝ) (n : ℕ) :
    renBushTuples S p₀ r n ⊆ Fintype.piFinset (fun _ : Fin n => P) := by
  intro p hp
  exact Fintype.mem_piFinset.mpr (fun i => h (((renBushTuples_mem p).mp hp).1 i))


end
end Falconer
