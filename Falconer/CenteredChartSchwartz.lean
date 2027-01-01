import Falconer.AngularChart
import Falconer.MorseTargetAmplitude
import Falconer.GnomonicJets

/-! A fixed bump in the centered *original* angular coordinate keeps the
input Schwartz symbol identical on a neighbourhood of the entire selected
cap. It is independent of the selector and of the oscillatory frequency. -/
open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace SchwartzMap
namespace Falconer
noncomputable section

variable {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A common compactly supported Schwartz extension of each fiber of a
smooth sphere-valued chart, with a plateau covering an arbitrary finite
radius. Neither compact cutoff nor the jet constants depend on the input
symbol or the angular scale. -/
theorem exists_centered_schwartz_uniform
    {U : Set P} (hU : IsOpen U) {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    (q : P × E → V) (hq : ContDiffOn ℝ ∞ q (U ×ˢ univ))
    (hunit : ∀ p ∈ K, ∀ z : E, ‖q (p,z)‖ = 1)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ∃ β : ContDiffBump (0:E), β.rIn = R+1 ∧ β.rOut = R+2 ∧
      ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ a : V → ℂ, ContDiff ℝ ∞ a →
        ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
        (∀ w : V, ‖w‖ = 1 → ∀ j ≤ N, ‖iteratedFDeriv ℝ j a w‖ ≤ B*S^j) →
        ∃ f : SchwartzMap E ℂ,
          tsupport (fun v => f v) ⊆ closedBall (0:E) (R+2) ∧
          (∀ v, f v = β v • a (q (p,v))) ∧
          (∀ v ∈ closedBall (0:E) R, ∀ᶠ y in 𝓝 v, f y = a (q (p,y))) ∧
          (∀ j ≤ N, ∀ v : E, ‖iteratedFDeriv ℝ j (fun u => f u) v‖ ≤ C*B*S^j) := by
  let β : ContDiffBump (0:E) := ⟨R+1,R+2,by linarith,by linarith⟩
  obtain ⟨C,hC,H⟩ := exists_morseTarget_amplitude_with_uniform_jets
    (G := ℂ) hU isOpen_univ isOpen_univ hK hKU β
    (fun _ _ => mem_univ _) q (fun _ => 1) hq contDiffOn_const
    (fun z hz => mem_univ _) N
  refine ⟨β,rfl,rfl,C,hC,?_⟩
  intro p hp a ha S B hS hB hj
  obtain ⟨g,hg,hgs,he,hjet⟩ := H p hp a ha.contDiffOn hS hB
    (fun x hx j hjN => by
      rw [iteratedFDerivWithin_univ]
      exact hj _ (hunit p hp x) j hjN)
  have hgc : HasCompactSupport g := (isCompact_closedBall (0:E) β.rOut).of_isClosed_subset isClosed_closure hgs
  let f := schwartzOfContDiffHasCompactSupport g hg hgc
  have hfe : ∀ v, f v = β v • a (q (p,v)) := by
    intro v
    change g v = _
    simpa using he (mem_univ v)
  refine ⟨f,hgs,hfe,?_,?_⟩
  · intro v hv
    have hv' : v ∈ ball (0:E) β.rIn :=
      closedBall_subset_ball (show R < R+1 by linarith) hv
    filter_upwards [isOpen_ball.mem_nhds hv'] with y hy
    rw [hfe y, β.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  · intro j hjN v
    exact hjet j hjN v

/-- Actual centered gnomonic charts, allowing the center to move and not
assumed to vanish, instantiate the preceding family theorem. -/
theorem actual_centered_schwartz_uniform
    {U : Set P} (hU : IsOpen U) {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ y, ⟪e,T y⟫_ℝ = 0)
    (Q : V →ₗᵢ[ℝ] V) (c : P → E) (hc : ContDiffOn ℝ ∞ c U)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ∃ β : ContDiffBump (0:E), β.rIn = R+1 ∧ β.rOut = R+2 ∧
      ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ a : V → ℂ, ContDiff ℝ ∞ a →
        ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
        (∀ w : V, ‖w‖ = 1 → ∀ j ≤ N, ‖iteratedFDeriv ℝ j a w‖ ≤ B*S^j) →
        ∃ f : SchwartzMap E ℂ,
          tsupport (fun v => f v) ⊆ closedBall (0:E) (R+2) ∧
          (∀ v, f v = β v • a (Q (gnomonicChart e T (c p+v)))) ∧
          (∀ v ∈ closedBall (0:E) R, ∀ᶠ y in 𝓝 v, f y = a (Q (gnomonicChart e T (c p+y)))) ∧
          (∀ j ≤ N, ∀ v : E, ‖iteratedFDeriv ℝ j (fun u => f u) v‖ ≤ C*B*S^j) := by
  let q : P × E → V := fun z => Q (gnomonicChart e T (c z.1 + z.2))
  have h : ContDiffOn ℝ ∞ (fun z : P × E => c z.1 + z.2) (U ×ˢ univ) :=
    (hc.comp contDiffOn_fst (fun z hz => hz.1)).add contDiffOn_snd
  have hq : ContDiffOn ℝ ∞ q (U ×ˢ univ) :=
    (Q.toContinuousLinearMap.contDiff.comp (gnomonicChart_contDiff e T)).comp_contDiffOn h
  have hu (p : P) (hp : p ∈ K) (v : E) : ‖q (p,v)‖ = 1 := by
    simpa [q,Q.norm_map] using norm_gnomonicChart e T he ho (c p + v)
  exact exists_centered_schwartz_uniform hU hK hKU q hq hu hR N

/-- Compact pullback of the positive cap has a common finite radius in
centered original coordinates, regardless of the moving center. -/
theorem exists_centered_cap_radius
    {K : Set P} (hK : IsCompact K)
    (m : PartialHomeomorph (P × E) (P × E)) {r : ℝ}
    (hm : ContinuousOn m.symm (K ×ˢ closedBall (0:E) r)) :
    ∃ R > (0:ℝ), ∀ p ∈ K, ∀ v ∈ closedBall (0:E) r,
      (m.symm (p,v)).2 ∈ closedBall (0:E) R := by
  obtain ⟨R,hR⟩ := (hK.prod (isCompact_closedBall (0:E) r)).exists_bound_of_continuousOn hm.snd
  refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro p hp v hv
  rw [mem_closedBall,dist_zero_right]
  exact (hR (p,v) ⟨hp,hv⟩).trans (le_max_left _ _)

/-- The equality on the larger bump plateau is an equality of every finite
derivative, with no loss stemming from the cap cutoff. -/
theorem centered_plateau_jet_eq {f g : E → ℂ} {x : E}
    (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  have h' : f =ᶠ[𝓝[univ] x] g := by simpa using h
  simpa only [iteratedFDerivWithin_univ] using
    h'.iteratedFDerivWithin_eq (𝕜 := ℝ) h.self_of_nhds j

end
end Falconer
