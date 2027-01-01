import Falconer.ActualLiteralDirectConversion
import Falconer.ActualLiteralPositiveMass
import Falconer.ActualLiteralCanonicalSupport
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N:ℕ}
/-- Every true positive original parent has a positive occupied
canonical descendant at the selected depth, from the original
class support and the original regular lower mass bound. -/
theorem actualLiteral_positive_canonical_descendant
    (ctx:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (leaves:Finset (FrostmanCube.GridLeaf d N)) (a p:ℕ) (hap:a≤p) (hp:p≤N)
    (P:List (Fin d→Bool)) (hP:P.length=a)
    (hAE:∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
    (hPos:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
    {M:ℝ} (hM:0<M)
    (hLower:∀ j:bCanonicalOccupiedPrefixes leaves p,ENNReal.ofReal M≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube j.val)) :
    ∃ Q:List (Fin d→Bool),Q.length=p ∧ Q.take a=P ∧ 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q) := by
  have hμ : ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≠0 := by
    intro h
    rw [Measure.real_def,h,ENNReal.toReal_zero] at hPos
    exact (lt_irrefl (0:ℝ)) hPos
  obtain ⟨Q,hQ⟩ := literalCanonical_parent_nonempty ctx.measure ctx.basis ctx.origin ctx.cube leaves a p hap hp P hP hAE hμ
  let q : bCanonicalParentPrefixes leaves a p P := ⟨Q,hQ⟩
  refine ⟨Q,bCanonicalParent_length leaves a p hp P q,bCanonicalParent_take leaves a p P q,?_⟩
  rw [Measure.real_def,ENNReal.toReal_pos_iff]
  exact ⟨(ENNReal.ofReal_pos.mpr hM).trans_le (hLower (bCanonicalParentEmbedding leaves a p P q)),measure_lt_top _ _⟩
/-- If a previously selected literal child has nonzero energy, its
two original parent masses are positive. If its energy is zero,
replace only its paths by genuine positive canonical descendants;
the actual cap, word, phase, frame and original state law stay
unchanged, and the selected energy can only increase. -/
theorem actualLiteral_positive_repath
    (ctx:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (leaves:Finset (FrostmanCube.GridLeaf d N)) (a p:ℕ) (hap:a≤p) (hp:p≤N)
    (P Q P₀ Q₀:List (Fin d→Bool)) (hP:P.length=a) (hQ:Q.length=a)
    (hlenP:P₀.length=p) (hlenQ:Q₀.length=p) (hpreP:P₀.take a=P) (hpreQ:Q₀.take a=Q)
    (hAE:∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
    (hPosP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
    (hPosQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
    {M:ℝ} (hM:0<M)
    (hLower:∀ j:bCanonicalOccupiedPrefixes leaves p,ENNReal.ofReal M≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube j.val))
    (f:List (Fin d→Bool)→List (Fin d→Bool)→ActualLiteralFullState E V d)
    (hf:∀ P' Q',(f P' Q').paths=(P',Q')) :
    ∃ P' Q':List (Fin d→Bool),P'.length=p ∧ Q'.length=p ∧ P'.take a=P ∧ Q'.take a=Q ∧
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P') ∧
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q') ∧
      ctx.fullEnergy (f P₀ Q₀)≤ctx.fullEnergy (f P' Q') := by
  by_cases h : 0<ctx.fullEnergy (f P₀ Q₀)
  · have hM := actualLiteralFull_positive_parent_masses ctx (f P₀ Q₀) h
    rw [hf] at hM
    exact ⟨P₀,Q₀,hlenP,hlenQ,hpreP,hpreQ,hM.1,hM.2,le_rfl⟩
  · have hZero : ctx.fullEnergy (f P₀ Q₀)=0 := le_antisymm (le_of_not_gt h) (ctx.fullEnergy_nonneg _)
    obtain ⟨P',hP',hPpre,hPpos⟩ := actualLiteral_positive_canonical_descendant ctx leaves a p hap hp P hP hAE hPosP hM hLower
    obtain ⟨Q',hQ',hQpre,hQpos⟩ := actualLiteral_positive_canonical_descendant ctx leaves a p hap hp Q hQ hAE hPosQ hM hLower
    exact ⟨P',Q',hP',hQ',hPpre,hQpre,hPpos,hQpos,hZero.symm ▸ ctx.fullEnergy_nonneg _⟩
end
end Falconer
