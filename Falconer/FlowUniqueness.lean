import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter
open scoped Topology
namespace Falconer

theorem eqOn_of_coordinate_ODE_solutions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {U : Set E} (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {f g : ℝ → E}
    (hf : ∀ t ∈ I, f t ∈ U ∧ HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ I, g t ∈ U ∧ HasDerivAt g (v (g t)) t) (heq : f t₀ = g t₀) : EqOn f g I := by
  have hl (t : ℝ) (ht : t ∈ I) (he : f t = g t) : f =ᶠ[𝓝 t] g := by
    obtain ⟨K,s,hs,hKs⟩ := (hv.contDiffAt (hU.mem_nhds (hf t ht).1)).exists_lipschitzOnWith
    have hIf : ∀ᶠ y in 𝓝 t, HasDerivAt f (v (f y)) y :=
      Filter.Eventually.mono (hI.mem_nhds ht) fun y hy => (hf y hy).2
    have hIg : ∀ᶠ y in 𝓝 t, HasDerivAt g (v (g y)) y :=
      Filter.Eventually.mono (hI.mem_nhds ht) fun y hy => (hg y hy).2
    have hsf : ∀ᶠ y in 𝓝 t, f y ∈ s := (hf t ht).2.continuousAt.preimage_mem_nhds hs
    have hsg : ∀ᶠ y in 𝓝 t, g y ∈ s :=
      (hg t ht).2.continuousAt.preimage_mem_nhds (he ▸ hs)
    exact ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => s)
      (Eventually.of_forall fun _ => hKs) (hIf.and hsf) (hIg.and hsg) he
  let A : Set ℝ := {t | f =ᶠ[𝓝 t] g}
  have hA : IsOpen A := isOpen_setOf_eventually_nhds
  have hsub : I ⊆ A := hc.subset_of_closure_inter_subset hA
    ⟨t₀,ht₀,hl t₀ ht₀ heq⟩ (by
      rintro t ⟨htA,htI⟩
      haveI : NeBot (𝓝[A] t) := mem_closure_iff_nhdsWithin_neBot.mp htA
      have hpair := (((hf t htI).2.continuousAt.prodMk (hg t htI).2.continuousAt).continuousWithinAt :
        ContinuousWithinAt (fun x => (f x,g x)) A t)
      have he : (f t,g t) ∈ {z : E × E | z.1 = z.2} :=
        (isClosed_eq continuous_fst continuous_snd).mem_of_tendsto hpair <|
          Filter.Eventually.mono self_mem_nhdsWithin (fun _ (hy : _ ∈ A) => hy.eq_of_nhds)
      exact hl t htI he)
  exact fun _ ht => (hsub ht).eq_of_nhds

end Falconer
