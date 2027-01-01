import Falconer.ActualRetainedSphereMask
import Falconer.SameLawMaskFamily

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Restricting the occupied centre set to the current parent can
only lower the original full-anchor parallel test. Centres, width,
radius and parameter are held unchanged. -/
theorem retainedPhysicalParallelCount_mono_embedding {L J : Type*}
    (s : Finset L) (t : Finset J) (ι : L↪J) (hsub : s.map ι⊆t)
    (Ψ : ℝ×(E×E)→ℝ) (a₀ : ℝ) (point : J→E) (a : L) (r W : ℝ)
    (q : DirectionSphere E) :
    retainedPhysicalParallelCount s Ψ a₀ (point∘ι) a r W q ≤
      retainedPhysicalParallelCount t Ψ a₀ point (ι a) r W q := by
  classical
  rw [retainedPhysicalParallelCount_eq,retainedPhysicalParallelCount_eq]
  let A := @Finset.filter L (fun b => dist (a₀ • point (ι b)) (a₀ • point (ι a))≤r ∧
    ‖retainedPhysicalB Ψ a₀ (point∘ι) q b-retainedPhysicalB Ψ a₀ (point∘ι) q a‖≤W) (Classical.decPred _) s
  let B := @Finset.filter J (fun b => dist (a₀ • point b) (a₀ • point (ι a))≤r ∧
    ‖retainedPhysicalB Ψ a₀ point q b-retainedPhysicalB Ψ a₀ point q (ι a)‖≤W) (Classical.decPred _) t
  change (A.card:ℝ≥0∞)≤B.card
  have hAB : A.map ι⊆B := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
    simp only [A,Finset.mem_filter] at hl
    simp only [B,Finset.mem_filter]
    exact ⟨hsub (Finset.mem_map.mpr ⟨l,hl.1,rfl⟩),hl.2⟩
  exact_mod_cast (show A.card≤B.card by simpa using Finset.card_le_card hAB)

theorem retainedPhysicalParallelGood_mono_embedding {L J : Type*}
    (s : Finset L) (t : Finset J) (ι : L↪J) (hsub : s.map ι⊆t)
    (Ψ : ℝ×(E×E)→ℝ) (a₀ : ℝ) (point : J→E) (a : L) (r W : ℝ) (K : ℝ≥0∞) :
    retainedPhysicalParallelGood t Ψ a₀ point (ι a) r W K ⊆
      retainedPhysicalParallelGood s Ψ a₀ (point∘ι) a r W K := by
  intro q hq
  exact ⟨(retainedPhysicalParallelCount_mono_embedding s t ι hsub Ψ a₀ point a r W q).trans hq.1,
    (retainedPhysicalParallelCount_mono_embedding s t ι hsub Ψ a₀ point a r W (-q)).trans hq.2⟩

/-- The graph uses an identity extension of the old symbol outside
the actual child support, via a spatial indicator only. This does
not enter any angular derivative. -/
def bCellRestrictedSymbol {L X : Type*} (cell : L→Set X) (b : L→E→X→ℂ)
    (i : L) (q : E) (x : X) : ℂ :=
  (cell i).indicator (b i q) x

open scoped Classical in
theorem bCellRestrictedSymbol_angular_eq {L X : Type*}
    (cell : L→Set X) (b : L→E→X→ℂ) (i : L) (x : X) :
    (fun q => bCellRestrictedSymbol cell b i q x) =
      if x∈cell i then (fun q => b i q x) else (fun _ => 0) := by
  classical
  funext q
  by_cases h : x∈cell i <;> simp [bCellRestrictedSymbol,h]

theorem bCellRestrictedSymbol_smooth {L X : Type*} (cell : L→Set X) (b : L→E→X→ℂ)
    (hb : ∀ i x, ContDiff ℝ ∞ (fun q => b i q x)) (i : L) (x : X) :
    ContDiff ℝ ∞ (fun q => bCellRestrictedSymbol cell b i q x) := by
  classical
  rw [bCellRestrictedSymbol_angular_eq]
  split_ifs
  · exact hb i x
  · exact contDiff_const

theorem bCellRestrictedSymbol_jet_bound {L X : Type*} (cell : L→Set X) (b : L→E→X→ℂ)
    (i : L) (x : X) (q : E) (n : ℕ) {B : ℝ}
    (hB : 0≤B) (hb : ‖iteratedFDeriv ℝ n (fun q => b i q x) q‖≤B) :
    ‖iteratedFDeriv ℝ n (fun q => bCellRestrictedSymbol cell b i q x) q‖≤B := by
  classical
  rw [bCellRestrictedSymbol_angular_eq]
  split_ifs
  · exact hb
  · simp [hB]

theorem bCellRestrictedSymbol_measurable {L X : Type*} [MeasurableSpace X]
    (cell : L→Set X) (b : L→E→X→ℂ)
    (hc : ∀ i, MeasurableSet (cell i))
    (hb : ∀ i, Measurable (fun z : E×X => b i z.1 z.2)) (i : L) :
    Measurable (fun z : E×X => bCellRestrictedSymbol cell b i z.1 z.2) := by
  have hEq : (fun z : E×X => bCellRestrictedSymbol cell b i z.1 z.2) =
      (Prod.snd ⁻¹' cell i).indicator (fun z : E×X => b i z.1 z.2) := by
    funext z
    classical
    by_cases hz : z.2∈cell i <;> simp [bCellRestrictedSymbol,hz]
  rw [hEq]
  exact (hb i).indicator ((hc i).preimage measurable_snd)

/-- The auxiliary graph mask is exactly one at every nonzero old
profile value, including previously differentiated masks. Thus
the graph's explicit masked-symbol premise is satisfied without
dividing by a mask or altering the old source law. -/
theorem bCellRestrictedSymbol_retained_identity [Nontrivial E] {L X : Type*} [DecidableEq L]
    (F : FullAnchorTests L E) (n : ℕ) (w₀ : DirectionSphere E)
    (cell : L→Set X) (b : L→E→X→ℂ)
    (hgood : ∀ i (q : DirectionSphere E), ∀ x∈cell i, b i q x≠0 → q∈F.good n i) :
    ∀ i (q : DirectionSphere E) x,
      retainedMaskedSymbol F n w₀ (fun i q x => bCellRestrictedSymbol cell b i q x) i q x =
        bCellRestrictedSymbol cell b i q x := by
  intro i q x
  by_cases hx : x∈cell i
  · by_cases hz : b i q x=0
    · simp [retainedMaskedSymbol,bCellRestrictedSymbol,hx,hz]
    · rw [retainedMaskedSymbol,F.mask_plateau n i w₀ q (hgood i q x hx hz),Complex.ofReal_one,one_mul]
  · simp [retainedMaskedSymbol,bCellRestrictedSymbol,hx]

end
end Falconer
