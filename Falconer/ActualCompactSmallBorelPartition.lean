import Falconer.ActualIntrinsicCompactCoordinatePair
import Falconer.PlateExpActualDecomposition
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
theorem actual_compact_disjoint_uniform_separation {E : Type*} [MetricSpace E]
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B) (hd : Disjoint A B) :
    UniformlySeparated A B := by
  by_cases h : (A×ˢB).Nonempty
  · obtain ⟨p,hp,hmin⟩ := (hA.prod hB).exists_isMinOn h continuous_dist.continuousOn
    have hpos : 0<dist p.1 p.2 := by
      apply dist_pos.mpr
      intro he
      exact Set.disjoint_left.mp hd hp.1 (he ▸ hp.2)
    exact ⟨_,hpos,fun x hx y hy=>hmin (show (x,y)∈A×ˢB from ⟨hx,hy⟩)⟩
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx y hy
    exact (h ⟨(x,y),hx,hy⟩).elim

/-- Literal disjoint Borel partition of a compact set into finitely many
pieces contained in actual closed compact balls. The compact enclosure
is allowed to overlap other enclosures, but each original piece occurs once. -/
theorem actual_compact_small_borel_partition {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E] (A : Set E) (hA : IsCompact A)
    {ρ:ℝ} (hρ:0<ρ) :
    ∃ (n:ℕ) (C P : ℕ→Set E) (a:ℕ→E),
      (∀ i<n,MeasurableSet (C i) ∧ IsCompact (P i) ∧ C i⊆P i ∧
        P i⊆A ∧ P i⊆closedBall (a i) ρ ∧ a i∈P i) ∧
      (∀ i<n,∀ j<n,i≠j→Disjoint (C i) (C j)) ∧
      (⋃ i∈Finset.range n,C i)=A := by
  classical
  by_cases hAn : A.Nonempty
  · let U := fun x:A=>ball x.1 ρ
    have hcov : A⊆⋃ x:A,U x := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hρ⟩
    obtain ⟨s,hs⟩ := hA.elim_finite_subcover U (fun _=>isOpen_ball) hcov
    let l := s.toList
    let n := l.length
    let a : ℕ→E := fun i=>if hi:i<n then l[i].1 else hAn.choose
    let P : ℕ→Set E := fun i=>if i<n then A∩closedBall (a i) ρ else ∅
    let C := disjointed P
    have hP (i:ℕ) : MeasurableSet (P i) := by
      by_cases hi:i<n
      · simpa [P,hi] using hA.measurableSet.inter (measurableSet_closedBall : MeasurableSet (closedBall (a i) ρ))
      · simp [P,hi]
    have hPu : (⋃ i,P i)=A := by
      apply Subset.antisymm
      · apply iUnion_subset
        intro i
        by_cases hi:i<n
        · simp [P,hi]
        · simp [P,hi]
      · intro x hx
        obtain ⟨z,hzs,hzx⟩ := mem_iUnion₂.mp (hs hx)
        have hz : z∈l := Finset.mem_toList.mpr hzs
        obtain ⟨i,hi,he⟩ := List.getElem_of_mem hz
        have hi' : i<n := hi
        apply mem_iUnion.mpr
        refine ⟨i,?_⟩
        simpa [P,hi',a,he] using And.intro hx (ball_subset_closedBall hzx)
    refine ⟨n,C,P,a,?_,?_,?_⟩
    · intro i hi
      refine ⟨MeasurableSet.disjointed hP i,?_,disjointed_subset P i,?_,?_,?_⟩
      · simpa [P,hi] using hA.inter_right isClosed_closedBall
      · simp [P,hi]
      · simp [P,hi]
      · simp [P,hi,a, mem_closedBall_self hρ.le, (l[i]:A).2]
    · intro i hi j hj hne
      exact disjoint_disjointed P hne
    · rw [←hPu,←(iUnion_disjointed (f:=P))]
      apply Subset.antisymm
      · exact iUnion₂_subset fun i hi=>subset_iUnion C i
      · apply iUnion_subset
        intro i
        by_cases hi:i<n
        · intro x hx
          exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hx⟩
        · have hempty : C i=∅ := subset_empty_iff.mp ((disjointed_subset P i).trans (by simp [P,hi]))
          change C i⊆_
          rw [hempty]
          exact empty_subset _
  · have he : A=∅ := Set.not_nonempty_iff_eq_empty.mp hAn
    exact ⟨0,fun _=>∅,fun _=>∅,fun _=>Classical.choice inferInstance,by simp,by simp,by simp [he]⟩
end
end Falconer
