import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Fixed joint inverse collars yield uniform finite-order fiber-jet bounds
by restricting joint derivatives to the fixed fiber inclusion. -/
open Set
open scoped ContDiff

namespace Falconer

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem morseCollar_fiber_jet_continuous {f : P × E → F} {U : Set (P × E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ContinuousOn (fun p : P × E => iteratedFDeriv ℝ k (fun v => f (p.1,v)) p.2) U := by
  let J := ContinuousLinearMap.inr ℝ P E
  let D : (ContinuousMultilinearMap ℝ (fun _ : Fin k => P × E) F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => J)
  have hk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hd : ContinuousOn (fun p => D (iteratedFDeriv ℝ k f p)) U := by
    apply D.continuous.comp_continuousOn
    refine (hf.continuousOn_iteratedFDerivWithin hk hU.uniqueDiffOn).congr ?_
    intro p hp
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf.of_le hk).contDiffAt (hU.mem_nhds hp)) hp).symm
  refine hd.congr ?_
  rintro ⟨p,x⟩ hp
  let A : P × E → P × E := fun z => (p,0) + z
  let S := A ⁻¹' U
  have hA : ContDiff ℝ k A := contDiff_const.add contDiff_id
  have hS : IsOpen S := hU.preimage hA.continuous
  have hJ : J x ∈ S := by simpa [S,A,J] using hp
  have hG : ContDiffOn ℝ k (f ∘ A) S :=
    (hf.of_le hk).comp hA.contDiffOn (fun _ h => h)
  have hSJ := hS.preimage J.continuous
  have h1 := J.iteratedFDerivWithin_comp_right hG hS.uniqueDiffOn hSJ.uniqueDiffOn hJ le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hSJ.uniqueDiffOn
      ((hG.comp J.contDiff.contDiffOn (fun _ h => h)).contDiffAt (hSJ.mem_nhds hJ)) hJ,
    iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
      (hG.contDiffAt (hS.mem_nhds hJ)) hJ] at h1
  have h2 : (f ∘ A) ∘ J = fun y => f (p,y) := by
    funext y; simp [Function.comp_def,A,J]
  rw [h2] at h1
  change iteratedFDeriv ℝ k (fun y => f (p,y)) x = D (iteratedFDeriv ℝ k f (p,x))
  rw [h1]
  dsimp only [Function.comp_def,A,D,ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  rw [iteratedFDeriv_comp_add_left]
  simp [J]

theorem exists_morseCollar_fiber_jet_bound {f : P × E → F}
    {U K : Set (P × E)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (N : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ k ≤ N, ∀ p : P × E, p ∈ K →
      ‖iteratedFDeriv ℝ k (fun v => f (p.1,v)) p.2‖ ≤ M := by
  classical
  have hb (k : ℕ) : ∃ B ≥ (0 : ℝ), ∀ p : P × E, p ∈ K →
      ‖iteratedFDeriv ℝ k (fun v => f (p.1,v)) p.2‖ ≤ B := by
    by_cases he : K.Nonempty
    · obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn he
        (((morseCollar_fiber_jet_continuous hU hf k).mono hKU).norm)
      exact ⟨_, norm_nonneg _, fun q hq => hmax hq⟩
    · exact ⟨0, le_rfl, fun p hp => (he ⟨p,hp⟩).elim⟩
  choose B hB hb using hb
  let M := 1 + ∑ k ∈ Finset.range (N+1), B k
  refine ⟨M, le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hB i)), ?_⟩
  intro k hk p hp
  refine (hb k p hp).trans ?_
  have ht := Finset.single_le_sum (f := B) (fun i _ => hB i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  dsimp [M]
  linarith

end Falconer
