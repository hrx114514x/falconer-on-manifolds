import Falconer.LocalOperatorSquare
import Falconer.MorseFiberInverse

/-! Composition of the smooth local operator square root with the fiber inverse. -/

open Set Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace Falconer

theorem exists_definite_morse_radius
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] :
    ∃ ε > (0 : ℝ),
      ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      (B : P × A → A →L[ℝ] A) (h : P × A → ℝ) (p : P) (c : ℝ),
      ContDiffAt ℝ ∞ B (p,0) →
      ‖B (p,0) - 1‖ < ε →
      (∀ᶠ z in 𝓝 (p,(0 : A)), (B z).adjoint = B z) →
      (∀ᶠ z in 𝓝 (p,(0 : A)), h z = h (z.1,0) + c * ⟪B z z.2,z.2⟫) →
      ∃ e : PartialHomeomorph (P × A) (P × A),
        (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧
        ContDiffAt ℝ ∞ e (p,0) ∧ ContDiffAt ℝ ∞ e.symm (p,0) ∧
        (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
        (∀ᶠ y in 𝓝 (p,(0 : A)), h (e.symm y) = h (y.1,0) + c * ‖y.2‖ ^ 2) := by
  obtain ⟨U, hU, h1, S, hS, _, hroot⟩ := exists_local_selfAdjoint_squareRoot A
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (1 : A →L[ℝ] A) h1
  refine ⟨ε, hε, ?_⟩
  intro P _ _ _ B h p c hB hclose hsym hphase
  have hb : B (p,0) ∈ U := hball (by rwa [mem_ball, dist_eq_norm])
  have hSC := ((hS _ hb).contDiffAt (hU.mem_nhds hb)).comp (p,0) hB
  have hev := hB.continuousAt.eventually_mem (hU.mem_nhds hb)
  have hsq : ∀ᶠ z in 𝓝 (p,(0 : A)), S (B z) * S (B z) = B z :=
    hev.mono fun z hz => (hroot _ hz).1
  have hsa : ∀ᶠ z in 𝓝 (p,(0 : A)), (S (B z)).adjoint = S (B z) := by
    filter_upwards [hev, hsym] with z hz hz'
    exact (hroot _ hz).2.1 hz'
  obtain ⟨e, he, ht, hf, hi, hp, hquad⟩ := exists_local_morse_chart_of_square
    (fun z => S (B z)) B h p c hSC (hroot _ hb).2.2 hphase hsq hsa
  refine ⟨e, he, ht, ?_, hi, hp, hquad⟩
  rw [hf]
  exact contDiffAt_fst.prodMk (hSC.clm_apply contDiffAt_snd)

end Falconer
