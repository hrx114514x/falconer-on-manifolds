import Falconer.ActualChargedClassShellAssembly
import Falconer.SmoothPatchChargedEndpoint

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

theorem charged_withDensity_finset_sum {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset I) (f : I→X→ℝ≥0∞)
    (hf : ∀ i∈s, Measurable (f i)) :
    μ.withDensity (fun x=>∑ i∈s,f i x)=∑ i∈s,μ.withDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have he : (fun x=>∑ j∈insert i s,f j x) = f i+(fun x=>∑ j∈s,f j x) := by
      funext x
      simp [Finset.sum_insert hi]
    rw [he,withDensity_add_left (hf i (Finset.mem_insert_self ..)),ih,
      Finset.sum_insert hi]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

theorem charged_map_finset_sum {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset I) (μ : I→Measure X) (D : X→Y) (hD : Measurable D) :
    (∑ i∈s,μ i).map D=∑ i∈s,(μ i).map D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Measure.map_add _ _ hD,ih,Finset.sum_insert hi]

/-- The original class-specific mask is pieced together on actual
disjoint original class regions; outside the original classes it is
zero. -/
def chargedClassMask {X I : Type*} (s : Finset I) (C : I→Set X)
    (b : I→X→ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑ i∈s,(C i).indicator (b i) x

theorem chargedClassMask_measurable {X I : Type*} [MeasurableSpace X]
    (s : Finset I) (C : I→Set X) (b : I→X→ℝ≥0∞)
    (hC : ∀ i∈s,MeasurableSet (C i)) (hb : ∀ i∈s,Measurable (b i)) :
    Measurable (chargedClassMask s C b) :=
  Finset.measurable_sum _ (fun i hi => (hb i hi).indicator (hC i hi))

theorem chargedClassMask_le_one {X I : Type*}
    (s : Finset I) (C : I→Set X) (b : I→X→ℝ≥0∞)
    (hdis : ∀ i∈s,∀ j∈s,i≠j→Disjoint (C i) (C j))
    (hb : ∀ i∈s,∀ x,b i x≤1) (x : X) :
    chargedClassMask s C b x≤1 := by
  classical
  unfold chargedClassMask
  by_cases h : ∃ i∈s,x∈C i
  · obtain ⟨i,hi,hx⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hx]; exact hb i hi x
    · intro j hj hji
      apply indicator_of_not_mem
      intro hxj
      exact Set.disjoint_left.mp (hdis j hj i hi hji) hxj hx
    · intro hn; exact (hn hi).elim
  · have H : ∀ i∈s,(C i).indicator (b i) x=0 := by
      intro i hi
      exact indicator_of_not_mem (fun hx=>h ⟨i,hi,hx⟩) _
    rw [Finset.sum_eq_zero H]
    simp

/-- Exact disjoint original rectangle indicator sum. -/
theorem charged_rectangle_indicator_sum {X J : Type*} (s : Finset J) (G : J→Set X)
    (hdis : ∀ i∈s,∀ j∈s,i≠j→Disjoint (G i) (G j))
    (f : X→ℝ≥0∞) (x : X) :
    (⋃ j∈s,G j).indicator f x=∑ j∈s,(G j).indicator f x := by
  classical
  by_cases h : x∈⋃ j∈s,G j
  · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp h
    rw [indicator_of_mem h,Finset.sum_eq_single j,indicator_of_mem hx]
    · intro k hk hkj
      exact indicator_of_not_mem (fun hxk => Set.disjoint_left.mp (hdis k hk j hj hkj) hxk hx) _
    · intro hn; exact (hn hj).elim
  · rw [indicator_of_not_mem h,Finset.sum_eq_zero]
    intro j hj
    exact indicator_of_not_mem (fun hx=>h (mem_iUnion₂.mpr ⟨j,hj,hx⟩)) _

/-- Exact decomposition of the actual original masked distance law
into normalized original class weights and the actual disjoint
rectangle filter. Class laws are assumed only to be the literal
original restricted laws after their positive normalization.
No new pair law or measure independence enters. -/
theorem charged_class_rectangle_law_eq
    {X I J : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : X→ℝ) (hD : Measurable D)
    (s : Finset I) (C : I→Set X) (hC : ∀ i∈s,MeasurableSet (C i))
    (ω : I→ℝ≥0∞) (ν : I→Measure X)
    (hν : ∀ i∈s, μ.restrict (C i)=ω i • ν i)
    (w : X→ℝ≥0∞) (hw : Measurable w)
    (b : I→X→ℝ≥0∞) (hb : ∀i∈s,Measurable (b i))
    (T : Finset J) (G : J→Set X) (hG : ∀ j∈T,MeasurableSet (G j))
    (hdis : ∀ i∈T,∀ j∈T,i≠j→Disjoint (G i) (G j)) :
    let Γ := ⋃ j∈T,G j
    (μ.withDensity (Γ.indicator (fun x=>w x*chargedClassMask s C b x))).map D =
      ∑ i∈s,ω i • ∑ j∈T, ( (ν i).withDensity ((G j).indicator (fun x=>w x*b i x))).map D := by
  classical
  dsimp only
  let Γ := ⋃ j∈T,G j
  have hΓ : MeasurableSet Γ := T.measurableSet_biUnion hG
  have he : Γ.indicator (fun x=>w x*chargedClassMask s C b x) =
      (fun x=>∑ i∈s,(C i).indicator (Γ.indicator (fun x=>w x*b i x)) x) := by
    funext x
    by_cases hx : x∈Γ
    · rw [indicator_of_mem hx,chargedClassMask,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hix : x∈C i <;> simp [hix,hx]
    · rw [indicator_of_not_mem hx,Finset.sum_eq_zero]
      intro i hi
      by_cases hix : x∈C i <;> simp [hix,hx]
  change (μ.withDensity (Γ.indicator (fun x=>w x*chargedClassMask s C b x))).map D = _
  rw [he,charged_withDensity_finset_sum μ s _ (fun i hi =>
    (((hw.mul (hb i hi)).indicator hΓ).indicator (hC i hi))),
    charged_map_finset_sum _ _ D hD]
  apply Finset.sum_congr rfl
  intro i hi
  rw [withDensity_indicator (hC i hi),hν i hi,withDensity_smul_measure,Measure.map_smul]
  congr 1
  rw [show Γ.indicator (fun x=>w x*b i x)=fun x=>∑ j∈T,(G j).indicator (fun x=>w x*b i x) x by
    funext x; exact charged_rectangle_indicator_sum T G hdis _ x]
  rw [charged_withDensity_finset_sum _ _ _ (fun j hj => (hw.mul (hb i hi)).indicator (hG j hj)),
    charged_map_finset_sum _ _ D hD]

end
end Falconer
