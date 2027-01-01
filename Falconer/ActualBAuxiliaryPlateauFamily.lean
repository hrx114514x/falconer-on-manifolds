import Falconer.ActualBPlateauAdapter
import Falconer.ActualRetainedSphereMask
import Falconer.SameLawMaskFamily

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The original full-grid good direction implies an auxiliary
current-grid good direction by restriction of occupied labels.
Choose the auxiliary level i+1 so its plateau is identically one
wherever a propagated derivative symbol is nonzero. The original
full test, candidate set, law and width schedule remain unchanged. -/
theorem exists_actualB_auxiliary_plateau [Nontrivial E]
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w∈sphere (0:E) 1, ∀ x∈S,(e,(w,x))∈U) :
    ∃ M≥(0:ℝ), ∀ e∈I, ∀ {L J X : Type*} [Fintype L] [DecidableEq L]
      (full : Finset J) (ι : L↪J) (hfull : (Finset.univ : Finset L).map ι⊆full)
      (point : J→E) (hpoint : ∀ j∈full, point j∈S)
      (g l n : ℕ) (T₀ : ℝ≥0∞) (B : ℝ) (hB : 0≤B)
      {R σ Jbudget c : ℝ}, 0<R → 0<Jbudget → 0<c →
      4*c*(M*B)*R^(50*σ)≤R^(500*σ)/Jbudget →
      ∀ (w₀ : DirectionSphere E) (cell : L→Set X) (profile : L→E→X→ℂ),
      (∀ i (q : DirectionSphere E),∀ x∈cell i,profile i q x≠0 →
        q∈retainedPhysicalParallelGood full Ψ e point (ι i) (B*(2:ℝ)^(-(g:ℝ)))
          (directionTestWidth R σ Jbudget n (g+l)) T₀) →
      ∃ F : FullAnchorTests L E,
        (∀ i,F.good (n+1) i = retainedPhysicalParallelGood Finset.univ Ψ e (point∘ι) i
          (B*(2:ℝ)^(-(g:ℝ))) (directionTestWidth R σ Jbudget (n+1:ℕ) (g+l)) T₀) ∧
        (∀ i,F.radius i=c/directionTestScale R σ l) ∧
        (∀ i (q : DirectionSphere E),∀ x∈cell i,profile i q x≠0 → q∈F.good n i) ∧
        (∀ i (q : DirectionSphere E) x,
          retainedMaskedSymbol F n w₀ (fun i q x => bCellRestrictedSymbol cell profile i q x) i q x =
            bCellRestrictedSymbol cell profile i q x) := by
  obtain ⟨M,hM,H⟩ := actualRetained_fullParallelTests hU hΨ hI hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro e he L J X instL instLD full ι hfull point hpoint g l n T₀ B hB R σ Jbudget c hR hJ hc hsmall w₀ cell profile hsupp
  have hpts (i : L) : (point∘ι) i∈S :=
    hpoint _ (hfull (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  obtain ⟨F,hFG,hFR⟩ := H e he (Finset.univ : Finset L) (point∘ι) (fun i:L=>i)
    (fun _=>g) (fun _=>l) (fun _=>T₀) (fun i _ => hpts i) hpts B hB hR hJ hc hsmall
  have hgood (i : L) (q : DirectionSphere E) (x : X) (hx : x∈cell i) (hn : profile i q x≠0) :
      q∈F.good n i := by
    rw [hFG]
    have Hmono : retainedPhysicalParallelGood full Ψ e point (ι i) (B*(2:ℝ)^(-(g:ℝ)))
        (directionTestWidth R σ Jbudget n (g+l)) T₀ ⊆ retainedPhysicalParallelGood
          (Finset.univ : Finset L) Ψ e (point∘ι) i (B*(2:ℝ)^(-(g:ℝ)))
            (directionTestWidth R σ Jbudget n (g+l)) T₀ :=
      retainedPhysicalParallelGood_mono_embedding Finset.univ full ι hfull Ψ e point i
        (B*(2:ℝ)^(-(g:ℝ))) (directionTestWidth R σ Jbudget n (g+l)) T₀
    exact Hmono (hsupp i q x hx hn)
  exact ⟨F,fun i => hFG _ _,fun i => hFR _,hgood,bCellRestrictedSymbol_retained_identity F n w₀ cell profile hgood⟩

end
end Falconer
