import Falconer.ExponentialZoom

open Set Metric
namespace Falconer

/-- For a compact family of base and velocity vectors, the whole scaled radial
segment stays in the local exponential's input ball and its physical output
stays in any prescribed ball. The extension need only be continuous and fix
the zero input. -/
theorem compact_uniform_physical_exp_ray
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V × V → V} (hE : Continuous E) (hE0 : E (0, 0) = 0)
    {K : Set (V × V)} (hK : IsCompact K) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ p ∈ K, ∀ θ ∈ Icc (0 : ℝ) 1,
      (e • p.1, (θ * e) • p.2) ∈ ball (0 : V × V) r ∧
        E (e • p.1, (θ * e) • p.2) ∈ ball (0 : V) s := by
  let F : ℝ × ((V × V) × ℝ) → V × V := fun x =>
    (x.1 • x.2.1.1, (x.2.2 * x.1) • x.2.1.2)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hFC : Continuous (E ∘ F) := hE.comp hF
  have hKS : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
  obtain ⟨a, ha, ha'⟩ := compact_uniform_parameter_zero hF hKS hr
  obtain ⟨b, hb, hb'⟩ := compact_uniform_parameter_zero hFC hKS hs
  refine ⟨min a b, lt_min ha hb, fun e he p hp θ hθ => ?_⟩
  have hk : (p, θ) ∈ K ×ˢ Icc (0 : ℝ) 1 := ⟨hp, hθ⟩
  have hE0' : E 0 = 0 := hE0
  constructor
  · simpa [F, mem_ball] using ha' e (he.trans_le (min_le_left a b)) (p, θ) hk
  · simpa [F, mem_ball, Function.comp_def, hE0'] using
      hb' e (he.trans_le (min_le_right a b)) (p, θ) hk

end Falconer
