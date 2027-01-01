import Falconer.RenBushSelection
import Falconer.RenBushTupleCount
import Falconer.RenFurstExponent
import Falconer.RenBushAxisWitness

/-! Freeze the actual bush tuples from the fixed original incidence
relation. Both the far-neighbor sets and their tube witnesses lie in the
deterministic high-degree cut, so the plate premise is applied to P′. -/
open Set Submodule Finset
open scoped BigOperators
namespace Falconer
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq ι]

def renBushActualNeighbors (P : Finset E) (T : Finset ι) (R : E → ι → Prop)
    [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far] (p : E) : Finset E :=
  renBushFarUnion (renBushPcut P T R) ((renBushTcut P T R).filter (R p)) R (Far p)

theorem renBushActualNeighbors_mem (P : Finset E) (T : Finset ι) (R : E → ι → Prop)
    [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far] (p q : E) :
    q ∈ renBushActualNeighbors P T R Far p ↔
      q ∈ renBushPcut P T R ∧ Far p q ∧ ∃ t ∈ renBushTcut P T R, R p t ∧ R q t := by
  rw [renBushActualNeighbors,renBushFarUnion_mem]
  simp only [Finset.mem_filter]
  aesop

theorem renBushActualNeighbors_subset (P : Finset E) (T : Finset ι)
    (R : E → ι → Prop) [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far] (p : E) :
    renBushActualNeighbors P T R Far p ⊆ renBushPcut P T R := by
  intro q hq
  exact (renBushActualNeighbors_mem P T R Far p q |>.mp hq).1

def renBushActualTuples (P : Finset E) (T : Finset ι) (R : E → ι → Prop)
    [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far] (r : ℝ) (m : ℕ) (p : E) :
    Finset (Fin m → E) :=
  renBushTuples (renBushActualNeighbors P T R Far p) p r m

def renBushFrozenBase (P : Finset E) (T : Finset ι) (R : E → ι → Prop)
    [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far] (r : ℝ) {m : ℕ} (q : Fin m → E) :
    Finset E := by
  classical
  exact (renBushCenters P T R).filter (fun p => q ∈ renBushActualTuples P T R Far r m p)

theorem renBushFrozenBase_mem (P : Finset E) (T : Finset ι) (R : E → ι → Prop)
    [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far] (r : ℝ) {m : ℕ}
    (q : Fin m → E) (p : E) :
    p ∈ renBushFrozenBase P T R Far r q ↔
      p ∈ renBushCenters P T R ∧ q ∈ renBushActualTuples P T R Far r m p := by
  classical
  simp [renBushFrozenBase]

def renBushPlateBand (S : Finset E) (p : E) (r : ℝ) (V : Submodule ℝ E) : Finset E := by
  classical
  exact S.filter (fun q => ∃ u ∈ V, ‖q-p-u‖ < r)

theorem renBushPlateBand_mem (S : Finset E) (p q : E) (r : ℝ) (V : Submodule ℝ E) :
    q ∈ renBushPlateBand S p r V ↔ q ∈ S ∧ ∃ u ∈ V, ‖q-p-u‖ < r := by
  classical
  simp [renBushPlateBand]

/-- No lower-rank or bush-local plate premise is assumed. The
uniform source bound on P′ controls the actual subset S(p₀).
Ceiling the real threshold B/2 gives K remaining points at each
extension exactly, since the count to be bounded is an integer. -/
theorem renBushActualTuples_count (P : Finset E) (T : Finset ι)
    (R : E → ι → Prop) [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far]
    (r B : ℝ) (m : ℕ) (hm : 0 < m) (hd : m-1 ≤ Module.finrank ℝ E)
    (p : E) (hB : B ≤ ((renBushActualNeighbors P T R Far p).card:ℝ))
    (hplate : ∀ V : Submodule ℝ E, Module.finrank ℝ V = m-1 →
      ((renBushPlateBand (renBushPcut P T R) p r V).card:ℝ) ≤ B/2) :
    ⌈B/2⌉₊^m ≤ (renBushActualTuples P T R Far r m p).card := by
  classical
  let S := renBushActualNeighbors P T R Far p
  change ⌈B/2⌉₊^m ≤ (renBushTuples S p r m).card
  apply renBushTuples_exactPlane_card_lower S p r m ⌈B/2⌉₊ hm hd
  intro V hV
  let Bad := S.filter (fun q => ∃ u ∈ V, ‖q-p-u‖ < r)
  change Bad.card+⌈B/2⌉₊ ≤ S.card
  have hBadSub : Bad ⊆ renBushPlateBand (renBushPcut P T R) p r V := by
    intro q hq
    obtain ⟨hqS,hqbad⟩ := Finset.mem_filter.mp hq
    exact (renBushPlateBand_mem _ p q r V).mpr ⟨renBushActualNeighbors_subset P T R Far p hqS,hqbad⟩
  have hBad : (Bad.card:ℝ) ≤ B/2 :=
    (show (Bad.card:ℝ) ≤ ((renBushPlateBand (renBushPcut P T R) p r V).card:ℝ) by exact_mod_cast Finset.card_le_card hBadSub).trans
        (hplate V hV)
  have hle : Bad.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hK : ⌈B/2⌉₊ ≤ S.card-Bad.card := Nat.ceil_le.mpr (by
    rw [Nat.cast_sub hle]; change B ≤ (S.card:ℝ) at hB; linarith)
  omega

/-- Actual freezing theorem, with common universe P^m and exactly the
B/2 threshold. The chosen base set and all secondary incidences refer
to the same selected original graph. -/
theorem renBushActual_freeze (P : Finset E) (T : Finset ι)
    (R : E → ι → Prop) [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far]
    (hP : P.Nonempty) (r B : ℝ) (hB0 : 0 ≤ B) (m : ℕ) (hm : 0 < m)
    (hd : m-1 ≤ Module.finrank ℝ E)
    (hB : ∀ p ∈ renBushCenters P T R, B ≤ ((renBushActualNeighbors P T R Far p).card:ℝ))
    (hplate : ∀ p ∈ renBushCenters P T R, ∀ V : Submodule ℝ E, Module.finrank ℝ V = m-1 →
      ((renBushPlateBand (renBushPcut P T R) p r V).card:ℝ) ≤ B/2) :
    ∃ q : Fin m → E, (∀ i, q i ∈ P) ∧
      ((renBushCenters P T R).card:ℝ)*(B/2)^m ≤
        ((renBushFrozenBase P T R Far r q).card:ℝ)*(P.card:ℝ)^m ∧
      ∀ p ∈ renBushFrozenBase P T R Far r q,
        p ∈ renBushCenters P T R ∧
        (∀ i, q i ∈ renBushPcut P T R ∧ Far p (q i)) ∧
        (∀ i, ∀ u ∈ Submodule.span ℝ ((fun j => q j-p) '' Set.Iio i), r ≤ ‖q i-p-u‖) ∧
        ∃ t : Fin m → ι, ∀ i, t i ∈ T ∧ t i ∈ renBushTcut P T R ∧ R p (t i) ∧ R (q i) (t i) := by
  classical
  let A := renBushCenters P T R
  let U := Fintype.piFinset (fun _ : Fin m => P)
  let F := renBushActualTuples P T R Far r m
  let K := ⌈B/2⌉₊
  have hU : U.Nonempty := by
    obtain ⟨p,hp⟩ := hP
    exact ⟨fun _ => p,Fintype.mem_piFinset.mpr (fun _ => hp)⟩
  have hF : ∀ p∈A, F p ⊆ U := by
    intro p hp
    apply renBushTuples_subset_common
    exact (renBushActualNeighbors_subset P T R Far p).trans (renBushPcut_subset P T R)
  have hK : ∀ p∈A, K^m ≤ (F p).card :=
    fun p hp => renBushActualTuples_count P T R Far r B m hm hd p (hB p hp) (hplate p hp)
  obtain ⟨q,hq,hcount⟩ := renFurst_freeze A U F hU hF (K^m) hK
  have hUcard : U.card = P.card^m := by simp [U,Fintype.card_piFinset]
  have hcount' : (K:ℝ)^m*(A.card:ℝ) ≤ ((A.filter (fun p => q∈F p)).card:ℝ)*(P.card:ℝ)^m := by
    exact_mod_cast (hUcard ▸ hcount)
  refine ⟨q,Fintype.mem_piFinset.mp hq,?_,?_⟩
  · calc
      _ ≤ (A.card:ℝ)*(K:ℝ)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _) (by positivity)
      _ = _ := mul_comm _ _
      _ ≤ _ := hcount'
  · intro p hp
    obtain ⟨hpA,hqF⟩ := (renBushFrozenBase_mem P T R Far r q p).mp hp
    have hqS : q ∈ renBushTuples (renBushActualNeighbors P T R Far p) p r m := hqF
    obtain ⟨hqs,hspan⟩ := (renBushTuples_mem q).mp hqS
    have H := fun i => (renBushActualNeighbors_mem P T R Far p (q i)).mp (hqs i)
    choose t ht hRp hRq using (fun i => (H i).2.2)
    exact ⟨hpA,fun i => ⟨(H i).1,(H i).2.1⟩,hspan,t,
      fun i => ⟨renBushTcut_subset P T R (ht i),ht i,hRp i,hRq i⟩⟩


/-- A single frozen secondary tuple supports physical transversality
at every original valid base. Each axis is the original tube axis;
near-axis parameters are witnesses from the same relation R. -/
theorem renBushActual_freeze_axes (P : Finset E) (T : Finset ι)
    (R : E → ι → Prop) [DecidableRel R] (Far : E → E → Prop) [DecidableRel Far]
    (hP : P.Nonempty) (r B L δ : ℝ) (hB0 : 0 ≤ B)
    (hr : 0 < r) (hL : 0 < L) (hδ : 0 ≤ δ)
    (m : ℕ) (hm : 0 < m) (hd : m-1 ≤ Module.finrank ℝ E)
    (hB : ∀ p ∈ renBushCenters P T R, B ≤ ((renBushActualNeighbors P T R Far p).card:ℝ))
    (hplate : ∀ p ∈ renBushCenters P T R, ∀ V : Submodule ℝ E, Module.finrank ℝ V = m-1 →
      ((renBushPlateBand (renBushPcut P T R) p r V).card:ℝ) ≤ B/2)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖q-p‖ ≤ L)
    (axis origin : ι → E) (hunit : ∀ t ∈ T, ‖axis t‖ = 1)
    (hline : ∀ p ∈ P, ∀ t ∈ T, R p t →
      ∃ a : ℝ, ‖p-(origin t+a • axis t)‖ ≤ δ)
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*(4*δ/r)) ≤ (r/L)^(2*m)/2) :
    ∃ q : Fin m → E, (∀ i, q i ∈ P) ∧
      ((renBushCenters P T R).card:ℝ)*(B/2)^m ≤
        ((renBushFrozenBase P T R Far r q).card:ℝ)*(P.card:ℝ)^m ∧
      ∀ p ∈ renBushFrozenBase P T R Far r q,
        p ∈ P ∧
        ∃ t : Fin m → ι,
          (∀ i, t i ∈ T ∧ t i ∈ renBushTcut P T R ∧ R p (t i) ∧ R (q i) (t i)) ∧
          (((r/L)^m)/2)^2 ≤ (renGram (fun i => axis (t i))).det := by
  obtain ⟨q,hq,hcount,hvalid⟩ := renBushActual_freeze P T R Far hP r B hB0 m hm hd hB hplate
  refine ⟨q,hq,hcount,?_⟩
  intro p hp
  obtain ⟨hpA,hqS,hspan,t,ht⟩ := hvalid p hp
  have hpP : p ∈ P := renBushPcut_subset P T R (renBushCenters_subset P T R hpA)
  choose a₀ ha₀ using (fun i => hline p hpP (t i) (ht i).1 (ht i).2.2.1)
  choose a₁ ha₁ using (fun i => hline (q i) (hq i) (t i) (ht i).1 (ht i).2.2.2)
  have hqF := (renBushFrozenBase_mem P T R Far r q p).mp hp |>.2
  have hqT : q ∈ renBushTuples (renBushActualNeighbors P T R Far p) p r m := hqF
  have hsize : ∀ x ∈ renBushActualNeighbors P T R Far p, ‖x-p‖ ≤ L := by
    intro x hx
    exact hdiam p hpP x (renBushPcut_subset P T R (renBushActualNeighbors_subset P T R Far p hx))
  have hg := renBushTuple_actual_axes q hqT hr hL hδ hsize (fun i => axis (t i)) (fun i => origin (t i))
    a₀ a₁ (fun i => hunit _ (ht i).1) ha₀ ha₁ hsmall
  refine ⟨hpP,t,ht,?_⟩
  apply le_trans _ hg
  rw [Nat.mul_comm 2 m,pow_mul]
  nlinarith [sq_nonneg ((r/L)^m)]


end
end Falconer
