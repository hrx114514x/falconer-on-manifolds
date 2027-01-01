import Falconer.ActualLiteralTwoOuterClassesCut
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The same actual pair cutoff property packaged for a total family of
depths, in the true normalized profile at each original class. -/
def ActualLiteralOuterPairCutGood {d N:ℕ}
    (P Q:ActualLiteralOuterClasses E d N) (cut:List ℕ→List ℕ→ℕ)
    (β err lam κ:ℝ) : Prop :=
  ∀ i∈P.ids,∀ j∈Q.ids,
    let A := actualDyadicCenteredProfile N d (P.m i)
    let B := actualDyadicCenteredProfile N d (Q.m j)
    let c := cut i j
    0<c ∧ 4*c<N ∧ c≤N ∧ min (A c) (B c)≤β ∧
    (∀ k≤N,c<k→β<A k ∧ β<B k) ∧
    β*(N:ℝ)/(2*(d:ℝ))≤(c:ℝ) ∧
    (∀ k,c≤k→k≤N→β-(d:ℝ)/(N:ℝ)≤A k ∧ β-(d:ℝ)/(N:ℝ)≤B k) ∧
    min (profileIntervalCost A c 0 c) (profileIntervalCost B c 0 c)≤β+(err+lam+κ) ∧
    (∀ l≥(0:ℝ),∀ h:ℕ,
      2*β-2*((d:ℝ)/(N:ℝ)) ≤ intervalPotential A l h c N ∧
      2*β-2*((d:ℝ)/(N:ℝ)) ≤ intervalPotential B l h c N)
def actualLiteralEmptyOuterClasses (E:Type) (d N:ℕ) : ActualLiteralOuterClasses E d N :=
  ⟨∅,fun _=>∅,fun _ _=>0,fun _=>∅⟩
/-- Pay the early levels without inventing original occupied classes.
For all eventual levels retain the exact literal regular class families
and actual pair cutoff; unused/early labels are genuinely empty.
All measurable/disjoint/support and cutoff-upper properties hold for
the total arrays used by the actual weighted mask constructor. -/
theorem actualLiteral_two_outer_classes_total
    {d:ℕ} (hd:0<d) (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμroot:μ (suffixPhysicalCube b o C)=1) (hνroot:ν (suffixPhysicalCube b o C)=1)
    (s err lam κ β:ℝ) (hs:(d:ℝ)/2<s) (herr:0<err) (hlam:0<lam) (hlam1:lam≤1) (hκ:0<κ) (hβ:0<β)
    (hsmall:β+(err+lam+κ)<(s-(d:ℝ)/2)/4)
    (hμ:FrostmanBound μ s) (hν:FrostmanBound ν s) (Nbase:ℕ) :
    ∃ N₀≥Nbase,∃ P Q:∀ N:ℕ,ActualLiteralOuterClasses E d N,
      ∃ cut : ℕ→List ℕ→List ℕ→ℕ,
      (∀ N<N₀,(P N).ids=∅ ∧ (Q N).ids=∅) ∧
      (∀ N≥N₀,0<N ∧ (P N).Good b o C μ s err lam κ ∧ (Q N).Good b o C ν s err lam κ ∧
        ActualLiteralOuterPairCutGood (P N) (Q N) (cut N) β err lam κ) ∧
      (∀ N i,i∈(P N).ids→MeasurableSet ((P N).X i) ∧ (P N).X i⊆suffixPhysicalCube b o C) ∧
      (∀ N j,j∈(Q N).ids→MeasurableSet ((Q N).X j) ∧ (Q N).X j⊆suffixPhysicalCube b o C) ∧
      (∀ N i,i∈(P N).ids→∀ j,j∈(P N).ids→i≠j→Disjoint ((P N).X i) ((P N).X j)) ∧
      (∀ N i,i∈(Q N).ids→∀ j,j∈(Q N).ids→i≠j→Disjoint ((Q N).X i) ((Q N).X j)) ∧
      ∀ N i,i∈(P N).ids→∀ j,j∈(Q N).ids→4*cut N i j≤N := by
  classical
  obtain ⟨N₁,H⟩ := actualLiteral_two_outer_classes_with_cut hd b o C μ ν hμroot hνroot
    s err lam κ β hs herr hlam hlam1 hκ hβ hsmall hμ hν
  let N₀ := max Nbase N₁
  have hchoose : ∀ N≥N₀,∃ P Q:ActualLiteralOuterClasses E d N,∃ cut:List ℕ→List ℕ→ℕ,
      0<N ∧ P.Good b o C μ s err lam κ ∧ Q.Good b o C ν s err lam κ ∧
      ActualLiteralOuterPairCutGood P Q cut β err lam κ := by
    intro N hN
    obtain ⟨hNp,P,Q,hP,hQ,cut,hcut⟩ := H N ((le_max_right _ _).trans hN)
    exact ⟨P,Q,cut,hNp,hP,hQ,hcut⟩
  choose P₀ Q₀ cut₀ hData using hchoose
  let P := fun N:ℕ=>if hN:N₀≤N then P₀ N hN else actualLiteralEmptyOuterClasses E d N
  let Q := fun N:ℕ=>if hN:N₀≤N then Q₀ N hN else actualLiteralEmptyOuterClasses E d N
  let cut := fun N:ℕ=>if hN:N₀≤N then cut₀ N hN else fun _ _=>0
  have hEarly : ∀ N<N₀,(P N).ids=∅ ∧ (Q N).ids=∅ := by
    intro N hN
    simp [P,Q,not_le.mpr hN,actualLiteralEmptyOuterClasses]
  have hGood : ∀ N≥N₀,0<N ∧ (P N).Good b o C μ s err lam κ ∧ (Q N).Good b o C ν s err lam κ ∧
      ActualLiteralOuterPairCutGood (P N) (Q N) (cut N) β err lam κ := by
    intro N hN
    simpa [P,Q,cut,hN] using hData N hN
  refine ⟨N₀,le_max_left _ _,P,Q,cut,hEarly,hGood,?_,?_,?_,?_,?_⟩
  · intro N i hi
    by_cases hN:N₀≤N
    · exact ⟨((hGood N hN).2.1.2.2.2 i hi).1,((hGood N hN).2.1.2.2.2 i hi).2.1⟩
    · rw [(hEarly N (lt_of_not_ge hN)).1] at hi; simp at hi
  · intro N i hi
    by_cases hN:N₀≤N
    · exact ⟨((hGood N hN).2.2.1.2.2.2 i hi).1,((hGood N hN).2.2.1.2.2.2 i hi).2.1⟩
    · rw [(hEarly N (lt_of_not_ge hN)).2] at hi; simp at hi
  · intro N i hi j hj hne
    by_cases hN:N₀≤N
    · exact (hGood N hN).2.1.2.2.1 i hi j hj hne
    · rw [(hEarly N (lt_of_not_ge hN)).1] at hi; simp at hi
  · intro N i hi j hj hne
    by_cases hN:N₀≤N
    · exact (hGood N hN).2.2.1.2.2.1 i hi j hj hne
    · rw [(hEarly N (lt_of_not_ge hN)).2] at hi; simp at hi
  · intro N i hi j hj
    by_cases hN:N₀≤N
    · exact ((hGood N hN).2.2.2 i hi j hj).2.1.le
    · rw [(hEarly N (lt_of_not_ge hN)).1] at hi; simp at hi
end
end Falconer
