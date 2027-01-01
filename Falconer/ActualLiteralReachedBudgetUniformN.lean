import Falconer.ActualLiteralNamedFullCoeff
import Falconer.ActualBCanonicalReachedBudget

open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Actual normalized-word reached coefficient budget for the fixed
literal context, uniformly in original child paths and all splits.
The same inherited Wnorm pays the smaller active mask family. -/
theorem actualLiteralLifted_reached_uniform_budgetN (dim J : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] :
    ∃ Cmask≥(1:ℝ), ∃ Cword≥(0:ℝ), ∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N)
      (a₀ t₀ a b i : ℕ) (u : ActualLiteralLiftedEndpoint E V)
      (he : ‖u.pole‖=1) (ho : ∀ z,⟪u.pole,u.tangent z⟫_ℝ=0)
      (Wbase : ℝ) (hWbase : 1≤Wbase) (hW : 1≤u.scale)
      (hr : ∀ D∈actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a,
        ∀ k : List (Fin d→Bool), ctx.tests.radius (D,k)≤1/2 ∧ (ctx.tests.radius (D,k))⁻¹≤Wbase)
      (hp : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card:ℝ)*Cmask*Wbase≤u.scale)
      (hw : u.word.length≤J),
      ∀ (P : List (Fin d→Bool)) (j : Fin (endpointWordSplits u.word).length) (w : DirectionSphere E),
      ‖u.reachedCoeff ctx a₀ t₀ a b i P j w‖ₑ≤ENNReal.ofReal Cword := by
  obtain ⟨Cmask,hCmask,Cword,hCword,H⟩ :=
    bCanonicalReachedCoeff_word_budget (E:=E) (V:=V) (d:=d) dim J
  refine ⟨Cmask,hCmask,Cword,hCword,?_⟩
  intro N ctx a₀ t₀ a b i u he ho Wbase hWbase hW hr hp hw P j w
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let r := s.filter (fun D=>D.1≤b)
  have hsub : r⊆s := Finset.filter_subset _ _
  have hcard : (r.card:ℝ)≤s.card := by exact_mod_cast Finset.card_le_card hsub
  have hrp : max 1 (r.card:ℝ)*Cmask*Wbase≤u.scale := by
    refine le_trans ?_ hp
    gcongr
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (H ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube
    (suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P)) u.pole u.tangent he ho
    hWbase hW (fun D hD=>hr D (hsub hD)) hrp u.word hw j (shellAxialInverse u.axial w))

end
end Falconer
