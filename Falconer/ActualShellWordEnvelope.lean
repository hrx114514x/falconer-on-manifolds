import Falconer.ActualShellGeometryWord
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! All finite inverse words and all ordered Leibniz splits carry one
bounded geometric Fourier envelope. Angular differentiation of a
jointly Borel endpoint family preserves Borel measurability even
when its spatial/pin parameter is merely measurable. -/
open Set Filter MeasureTheory
open scoped ContDiff BigOperators FourierTransform Topology
namespace Falconer
noncomputable section

abbrev ShellWordTag {I : Type*} {N : ℕ}
    (S : Fin N → ℕ → Finset (FreeMonoid I)) (J : ℕ) :=
  Σ i : Fin N, Σ t : Fin J, Σ w : S i t, Fin (endpointWordSplits w.1.toList).length

theorem shellWordTag_split_mem {I : Type*} {N J : ℕ}
    (S : Fin N → ℕ → Finset (FreeMonoid I)) (z : ShellWordTag S J) :
    (endpointWordSplits z.2.2.1.1.toList)[z.2.2.2] ∈
      endpointWordSplits z.2.2.1.1.toList := List.get_mem _ _

theorem shellWordTag_card {I : Type*} {N J : ℕ}
    (S : Fin N → ℕ → Finset (FreeMonoid I)) :
    Fintype.card (ShellWordTag S J) =
      ∑ i : Fin N, ∑ t : Fin J, ∑ w : S i t, 2^w.1.toList.length := by
  simp [ShellWordTag,Fintype.card_sigma,endpointWordSplits_length]

theorem actualShell_global_fourier_envelope {P W : Type} {ι : Type*} [Fintype ι]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    (F : ι → P → W → ℂ) (hF : ∀ i, ContDiff ℝ ∞ (Function.uncurry (F i)))
    (hFc : ∀ i, ∃ K : Set (P×W), IsCompact K ∧ ∀ p∉K, F i p.1 p.2=0) :
    ∃ C≥(0:ℝ), ∀ i p ξ, ‖separatedCoefficient (F i p) ξ‖≤C := by
  classical
  choose K hK hzero using hFc
  have hbound (i : ι) : ∃ C≥(0:ℝ), ∀ p ξ, ‖separatedCoefficient (F i p) ξ‖≤C := by
    let L := Prod.snd '' K i
    let A := Prod.fst '' K i
    have hL : IsCompact L := (hK i).image continuous_snd
    have hA : IsCompact A := (hK i).image continuous_fst
    have hs : ∀ p x, x∉L → F i p x=0 := fun p x hx =>
      hzero i (p,x) (fun h => hx ⟨(p,x),h,rfl⟩)
    obtain ⟨_,C,hC,hbound⟩ := shellCompactCoefficient_uniform_normalized (f:=F i) hL hA (hF i) hs
    refine ⟨C,hC,?_⟩
    intro p ξ
    by_cases hp : p∈A
    · exact hbound p hp ξ
    · have hz : F i p = 0 := by
        funext x
        exact hzero i (p,x) (fun h => hp ⟨(p,x),h,rfl⟩)
      rw [hz]
      simp [separatedCoefficient,Real.fourierIntegral,Fourier.fourierIntegral,VectorFourier.fourierIntegral,hC]
  choose C hC hbound using hbound
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro i p ξ
  exact (hbound i p ξ).trans (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i))

section Borel
variable {P V : Type*} [MeasurableSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- Directional derivative along a fixed axis is the pointwise limit
of a single countable family of measurable difference quotients. -/
theorem measurable_fiber_directional (f : P×V → ℂ)
    (hf : Measurable f) (hd : ∀ p, Differentiable ℝ (fun v => f (p,v)))
    (a : V) :
    Measurable (fun q : P×V => fderiv ℝ (fun v => f (q.1,v)) q.2 a) := by
  let t : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa [t,Nat.cast_add,Nat.cast_one,Function.comp_def] using
      tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨ht0,Eventually.of_forall (fun n => by simp only [mem_Ioi,t]; positivity)⟩
  let qn : ℕ → P×V → ℂ := fun n q =>
    (t n)⁻¹ • (f (q.1,q.2+t n • a)-f q)
  have hqn (n : ℕ) : Measurable (qn n) :=
    measurable_const.smul ((hf.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf)
  apply measurable_of_tendsto_metrizable' atTop hqn
  rw [tendsto_pi_nhds]
  intro q
  exact ((hd q.1 q.2).hasFDerivAt.hasLineDerivAt a).tendsto_slope_zero_right.comp ht

theorem measurable_fiber_directionalWord {I : Type*} (axis : I → V)
    (f : P×V → ℂ) (hf : Measurable f)
    (hs : ∀ p, ContDiff ℝ ∞ (fun v => f (p,v))) (w : List I) :
    Measurable (fun q : P×V => directionalWord (fun i _ => axis i) w (fun v => f (q.1,v)) q.2) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    let F := fun q : P×V => directionalWord (fun i _ => axis i) w (fun v => f (q.1,v)) q.2
    have hF : Measurable F := ih
    have hd : ∀ p, Differentiable ℝ (fun v => F (p,v)) := by
      intro p
      exact (contDiff_directionalWord _ (fun _ => contDiff_const) _ _ (hs p)).differentiable (by simp)
    exact measurable_fiber_directional F hF hd (axis i)

theorem measurable_fiber_normalizedWord {I : Type*} (axis : I → V)
    (f : P×V → ℂ) (hf : Measurable f)
    (hs : ∀ p, ContDiff ℝ ∞ (fun v => f (p,v))) (w : List I) (W : ℝ) :
    Measurable (fun q : P×V => normalizedEndpointWord axis w (fun v => f (q.1,v)) W q.2) := by
  unfold normalizedEndpointWord
  exact (measurable_fiber_directionalWord axis f hf hs w).div_const _

end Borel
end
end Falconer
