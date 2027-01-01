import Falconer.IntrinsicVariableLocalShellShifted
import Falconer.ActualOddNormalizedRootMaskInput
open Set MeasureTheory Metric
open scoped ENNReal symmDiff
namespace Falconer
namespace FrostmanCube
noncomputable section
theorem actualOddNormalizedRootMaskInput_of_variable
    {d:ℕ} {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (coord:E≃L[ℝ] (Fin d→ℝ)) (μ ν:Measure E) (Log:E×E→E) (rel:Set (E×E))
    (k:ℕ) (r₀ r rectBudget s τ σ:ℝ) (nθ:ℕ) (D:E×E→ℝ) (w:E→E→E)
    (hr:r₀<r)
    (hPair:∀ P Z:Set E,IsCompact P→IsCompact Z→Disjoint P Z→
      P⊆closedBall (0:E) r₀→Z⊆closedBall (0:E) r₀→
      ContinuousOn D (P×ˢZ) ∧ (∀ p∈P×ˢZ,0<D p))
    (H:IntrinsicVariableLocalShellShifted D w r s τ σ rectBudget nθ) :
    ActualOddNormalizedRootMaskInput coord μ ν Log rel k r₀ rectBudget s τ σ nθ (shiftedPhysicalDistance D) w := by
  intro C C' P Z A B hP hZ hcP hcZ hdis hPr hZr hC hC' hA hB hApos hBpos μ' ν' hμp hνp hμP hνZ hμC hνD hFμ hFν hRel
  letI : IsProbabilityMeasure μ' := hμp
  letI : IsProbabilityMeasure ν' := hνp
  intro omega b hω hω1 hb hBudget Fam I X Y hCard hRect hDis hΓ G hG hRate
  obtain ⟨hDc,hDp⟩ := hPair P Z hP hZ hdis hPr hZr
  have hΓsub : ∀ N,Fam.ΓN N⊆P×ˢZ := by
    intro N p hp
    rw [Fam.ΓN_exact N] at hp
    change (coord p.1,coord p.2)∈plateTableSet C C' (Fam.grid (plateCoarseDepth omega N)) at hp
    obtain ⟨a,b,hab,ha,hb'⟩ := (plateTable_mem C C' _ _ _).mp hp
    exact ⟨by simpa using hC _ (C.descend_subset a ha),by simpa using hC' _ (C'.descend_subset b hb')⟩
  obtain ⟨e,he,K,hK,hTail⟩ := hRate
  have h0 : (fun N=>⋃ i∈I N,X N i×ˢY N i)=Fam.ΓN := funext (fun N=>(hΓ N).symm)
  have H' := H μ' ν' P Z hP hZ hdis
    (hPr.trans (closedBall_subset_ball hr)) (hZr.trans (closedBall_subset_ball hr)) hDc hDp hμP hνZ hFμ hFν
    (PlateAddr d) I X Y hCard hRect hDis
  have h0' (N:ℕ) : (⋃ i∈I N,X N i×ˢY N i)=Fam.ΓN N := congrFun h0 N
  have HH := H'
    (fun N=>by
      change (⋃ i∈I N,X N i×ˢY N i)⊆_
      rw [h0']
      exact hΓsub N)
    G (fun N=>by
      change MeasurableSet (G N) ∧ G N⊆(⋃ i∈I N,X N i×ˢY N i) ∧ _
      rw [h0']
      exact ⟨(hG N).1,(hG N).2,(hTail N).2⟩)
    ⟨K,e,hK,he,fun N=>by
      change (μ'.prod ν') ((⋃ i∈I N,X N i×ˢY N i)\G N)≤_
      rw [h0']
      exact (le_add_of_nonneg_left (zero_le _)).trans (hTail N).1⟩
  rw [h0] at HH
  exact HH
end
end FrostmanCube
end Falconer
