import Falconer.ActualInverseWordExtension
import Falconer.JointDistanceInverse
import Falconer.ActualDistanceInverseGaussian

/-! Uniform finite inverse-word estimates, using the very same
frozen algebra coefficients in the exact cancellation. -/
open Set Metric
open scoped ContDiff BigOperators PowerSeries SchwartzMap InnerProductSpace
namespace Falconer
noncomputable section
variable {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {I : Type}

/-- Finite-order uniform inverse-word bounds for actual compact
parameter extensions, on the full angular space. -/
theorem frozenWordFamily_uniform_jets
    (axis : I → V) {K : Set P} (hK : IsCompact K)
    (L : ℕ → P → FrozenWord I) (J N : ℕ)
    (hfamily : ∀ j < J, ∃ S : Finset (FreeMonoid I),
      (∀ w ∈ S, w.length ≤ 2*j) ∧
      ∃ g : FreeMonoid I → P → ℂ, (∀ w, ContinuousOn (g w) K) ∧
        (∀ w ∉ S, g w = 0) ∧ (∀ p ∈ K, ∀ w, g w p = L j p w)) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ (a : SchwartzMap V ℂ) {A W : ℝ}, 0 ≤ A → 1 ≤ W →
      (∀ k ≤ 2*J+N, ∀ x : V, ‖iteratedFDeriv ℝ k a x‖ ≤ A*W^k) →
      ∀ j < J, ∀ i ≤ N, ∀ x : V,
        ‖iteratedFDeriv ℝ i (frozenWordEval (frozenSchwartzAxis axis) (L j p) a : V → ℂ) x‖ ≤
          C*A*W^(2*j+i) := by
  classical
  have hbound (j i : ℕ) : ∃ C ≥ (0:ℝ), j < J →
      ∀ p ∈ K, ∀ (a : SchwartzMap V ℂ) {A W : ℝ}, 0 ≤ A → 1 ≤ W →
      (∀ k ≤ 2*j+i, ∀ x : V, ‖iteratedFDeriv ℝ k a x‖ ≤ A*W^k) →
      ∀ x : V, ‖iteratedFDeriv ℝ i (frozenWordEval (frozenSchwartzAxis axis) (L j p) a : V → ℂ) x‖ ≤
        C*A*W^(2*j+i) := by
    by_cases hj : j < J
    · obtain ⟨S,hS,g,hg,hout,he⟩ := hfamily j hj
      obtain ⟨C,hC,HC⟩ := ambientWordApply_frozen_uniform_jet_bound axis S g hK hg (2*j) i hS
      refine ⟨C,hC,fun _ p hp a A W hA hW ha x => ?_⟩
      have hS' : (L j p).support ⊆ S := by
        intro w hw
        by_contra hn
        have hne := Finsupp.mem_support_iff.mp hw
        apply hne
        rw [← he p hp w,hout w hn]
        rfl
      have hEq : ambientWordApply axis S (fun w _ => g w p) a =
          (frozenWordEval (frozenSchwartzAxis axis) (L j p) a : V → ℂ) := by
        funext y
        have hh : (fun w (_ : V) => g w p) = fun w (_ : V) => L j p w := by
          funext w z
          exact he p hp w
        rw [hh,ambientWordApply_eq_frozenSchwartz axis S (L j p) hS' a y]
      rw [← hEq]
      exact HC p hp a (a.smooth ⊤) A W hA hW x (fun k hk => ha k hk x)
    · exact ⟨0,le_rfl,fun h => (hj h).elim⟩
  choose C hC HC using hbound
  let D := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (N+1), C j i
  refine ⟨D,Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => hC j i)),?_⟩
  intro p hp a A W hA hW ha j hj i hi x
  have hjC : C j i ≤ ∑ l ∈ Finset.range (N+1), C j l :=
    Finset.single_le_sum (fun l _ => hC j l) (Finset.mem_range.mpr (by omega))
  have hDC : C j i ≤ D := hjC.trans (Finset.single_le_sum
    (fun t _ => Finset.sum_nonneg (fun l _ => hC t l)) (Finset.mem_range.mpr hj))
  refine (HC j i hj p hp a hA hW (fun k hk y => ha k (by omega) y) x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hA) (by positivity)

/-- Apply the finite bound to the actual jointly smooth distance inverse
series on the whole compact active parameter set. -/
theorem actualJointDistanceInverse_uniform_jets
    {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (x : P) {r : ℝ} (hr : 0 < r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    {h : P → ℝ} (hh : ContDiffOn ℝ ∞ h (ball x r))
    (hpos : ∀ p ∈ ball x r, 0 < h p)
    {K : Set P} (hK : IsCompact K) (hKA : K ⊆ ball x r)
    {χ : P → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ ball x r) (hplateau : ∀ p ∈ K, χ p = 1) (J N : ℕ) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun p v => (m.symm (p,v)).2
    let F := fun p u => (m (p,u)).2
    let k := fun p v => actualMorseChartDensity d
      (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let a := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
    let L := fun p => actualDistanceFrozenSeries basis (a p) (k p ∘ F p) (Q p 0) (h p)
    let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
    let B := fun j p => PowerSeries.coeff (FrozenWord (Fin n)) j
      (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ (a : SchwartzMap V ℂ) {A S : ℝ}, 0 ≤ A → 1 ≤ S →
      (∀ l ≤ 2*J+N, ∀ z : V, ‖iteratedFDeriv ℝ l a z‖ ≤ A*S^l) →
      ∀ j < J, ∀ i ≤ N, ∀ z : V,
        ‖iteratedFDeriv ℝ i (frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B j p) a : V → ℂ) z‖ ≤
          C*A*S^(2*j+i) := by
  dsimp only
  apply frozenWordFamily_uniform_jets _ hK _ J N
  intro j hj
  obtain ⟨T,hT,g,hg,hgsub,hgzero,hgA,hgK⟩ :=
     actualJointDistanceInverse_compact_extension d m b x hr hb hD hm hpres hW hmW hforward
       hh hpos hKA hχ hχc hsub hplateau j
  exact ⟨T,hT,g,fun w => (hg w).continuous.continuousOn,hgzero,hgK⟩

end
end Falconer
