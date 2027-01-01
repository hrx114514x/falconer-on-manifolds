import Falconer.SmoothPatchEikonalVelocity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Set Metric Filter
open scoped ContDiff Topology BigOperators
namespace Falconer
noncomputable section

/-- A finite smooth chart cover of a compact genuine stationary
parameter family has one global Lipschitz constant on the family.
The root is not differentiated across the measurable selection:
near points lie in one active chart by the Lebesgue number, where
their exact local smooth representatives agree. -/
theorem finite_stationary_root_compact_lipschitz
    {P E I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I]
    (K : Set P) (hK : IsCompact K)
    (χ : I → P → ℝ) (hχ : ∀ i, Continuous (χ i))
    (U : I → Set P) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K∩tsupport (χ i) ⊆ U i)
    (f : I → P → E) (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i))
    (w : P → E) (hc : ∀ p∈K, ∃ i, χ i p≠0)
    (he : ∀ i p, p∈K → p∈tsupport (χ i) → f i p=w p)
    (B : ℝ) (hB : 0≤B) (hw : ∀ p∈K, ‖w p‖≤B) :
    ∃ L>0, ∀ p∈K, ∀ p'∈K, dist (w p) (w p')≤L*dist p p' := by
  classical
  let V := fun i => {p : P | χ i p≠0}
  have hV : ∀ i, IsOpen (V i) := fun i => isOpen_ne_fun (hχ i) continuous_const
  have hcover : K⊆⋃ i,V i := by
    intro p hp
    obtain ⟨i,hi⟩ := hc p hp
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨r,hr,Hr⟩ := lebesgue_number_lemma_of_metric hK hV hcover
  choose L hL HL using fun i => smoothPatch_compact_open_lipschitz (K∩tsupport (χ i)) (U i)
    (hK.inter_right isClosed_closure) (hU i) (hKU i) (f i) (hf i)
  let C := 1+∑ i : I, L i+2*B/r
  have hC : 0<C := by
    dsimp [C]
    have hs : 0≤∑ i : I,L i := Finset.sum_nonneg fun i _ => (hL i).le
    positivity
  have hC₁ (i : I) : L i≤C := by
    have H := Finset.single_le_sum (f:=L) (fun i _ => (hL i).le) (Finset.mem_univ i)
    dsimp [C]
    linarith [show 0≤2*B/r by positivity]
  have hC₂ : 2*B/r≤C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hL i).le)]
  refine ⟨C,hC,?_⟩
  intro p hp p' hp'
  by_cases hn : dist p p'<r
  · obtain ⟨i,hi⟩ := Hr p hp
    have hpV : p∈V i := hi (mem_ball_self hr)
    have hp'V : p'∈V i := hi (mem_ball.mpr (by rwa [dist_comm]))
    have hpi : p∈tsupport (χ i) := subset_closure hpV
    have hp'i : p'∈tsupport (χ i) := subset_closure hp'V
    rw [← he i p hp hpi,← he i p' hp' hp'i]
    exact (HL i p ⟨hp,hpi⟩ p' ⟨hp',hp'i⟩).trans
      (mul_le_mul_of_nonneg_right (hC₁ i) dist_nonneg)
  · calc
      _ ≤ ‖w p‖+‖w p'‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2*B := by linarith [hw p hp,hw p' hp']
      _ ≤ (2*B/r)*dist p p' := by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hr).2 (mul_le_mul_of_nonneg_left (le_of_not_gt hn) (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ dist_nonneg
end
end Falconer
