import Falconer.UniformDistanceInverseWords

/-! The genuine centered chart inverse, its actual compact Gaussian
fiber, the exact scalar leading unit and uniform inverse budget. -/
open Set Metric MeasureTheory Classical
open scoped ContDiff BigOperators PowerSeries SchwartzMap InnerProductSpace
namespace Falconer
noncomputable section
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem actualCentered_inverse_error
    (d j : ℕ) (m : PartialHomeomorph (P × V) (P × V))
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
    (hsub : tsupport χ ⊆ ball x r) (hplateau : ∀ p ∈ K, χ p = 1)
    (A : P × V → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*r))))
    (ψ : P → ℝ)
    (hplat : ∀ p ∈ K, ∀ v ∈ closedBall (0:V) r, A (p,b p+(m.symm (p,v)).2) = ψ p)
    {H : ℝ} (hH : 0 < H) (hhH : ∀ p ∈ K, h p ≤ H) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun p v => (m.symm (p,v)).2
    let F := fun p u => (m (p,u)).2
    let k := fun p v => actualMorseChartDensity d
      (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let c := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
    let L := fun p => actualDistanceFrozenSeries basis (c p) (k p ∘ F p) (Q p 0) (h p)
    let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
    let B := fun j p => PowerSeries.coeff (FrozenWord (Fin n)) j
      (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
    let Fw := fun p (a : SchwartzMap V ℂ) (v : V) => if v ∈ ball (0:V) (3*r) then
      k p v • (A (p,b p+Q p v) • a (Q p v)) else 0
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ (a : SchwartzMap V ℂ) {amp S freq : ℝ},
      0 ≤ amp → 1 ≤ S → 0 < freq → S^2/(freq*h p) ≤ 1 →
      (∀ i ≤ 4*(j+1)+(n+1), ∀ v : V, ‖iteratedFDeriv ℝ i a v‖ ≤ amp*S^i) →
      let aB := fun t => frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B t p) a
      let lam := freq*h p
      let G := realPhaseExp lam 1 * ((lam^(-(n:ℝ)/2):ℝ):ℂ)
      ‖(∑ t ∈ Finset.range (j+1), ((lam⁻¹:ℝ):ℂ)^t *
        ((realPhaseExp freq (h p) * ∫ v : V, Fw p (aB t) v *
          gaussianWeight (((freq/2:ℝ):ℂ)*Complex.I) v)/G)) - ψ p • a (Q p 0)‖ ≤
        C*amp*(S^2/lam)^(j+1)*S^(n+2) := by
  dsimp only
  let n := Module.finrank ℝ V
  let N := 2*(j+1)+(n+1)
  let basis := stdOrthonormalBasis ℝ V
  let Q := fun p v => (m.symm (p,v)).2
  let F := fun p u => (m (p,u)).2
  let k := fun p v => actualMorseChartDensity d
    (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
  let c := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
  let L := fun p => actualDistanceFrozenSeries basis (c p) (k p ∘ F p) (Q p 0) (h p)
  let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
  let B := fun t p => PowerSeries.coeff (FrozenWord (Fin n)) t
    (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
  let Fw := fun p (a : SchwartzMap V ℂ) (v : V) => if v ∈ ball (0:V) (3*r) then
    k p v • (A (p,b p+Q p v) • a (Q p v)) else 0
  obtain ⟨C₁,hC₁,HC₁⟩ := actualJointDistanceInverse_uniform_jets d m b x hr hb hD hm hpres hW hmW hforward
    hh hpos hK hKA hχ hχc hsub hplateau (j+1) N
  obtain ⟨C₂,hC₂,HC₂⟩ := actualCentered_fiber_budget d m b x hr hK hKA hb hD hm hpres hW hmW hforward A hAs hA N
  obtain ⟨C₃,hC₃,HC₃⟩ := actualDistance_inverse_gaussian_error (closedBall (0:V) (2*r))
    (isCompact_closedBall _ _) (mem_closedBall_self (by positivity)) j hH
  refine ⟨C₃*C₂*C₁,by positivity,?_⟩
  intro p hp a amp S freq hamp hS hf hq hjet
  have hpk := hKA hp
  have hhp := hpos p hpk
  have hFQ : F p (Q p 0) = 0 :=
    (actualMorse_centered_fiber_pair m x p hr hpk hD hm hpres hW hmW hforward).2.2.2.2.2.1 0
      (mem_ball_self (by positivity))
  have hk : 0 < k p 0 := (actual_fiber_frozen_trace d m b x p hr hpk hb hD hm hpres hW hmW hforward a 0).1
  have hne := mul_ne_zero (actualDistanceFrozenScalar_zero_ne n hhp) (Complex.ofReal_ne_zero.mpr hk.ne')
  have hu : PowerSeries.constantCoeff _ (L p) =
      (↑(frozenWordScalarUnit (Fin n) (u p)) : FrozenWord _) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold L actualDistanceFrozenSeries
    rw [PowerSeries.coeff_mk,frozenMorseTrace_zero,← map_mul]
    change algebraMap ℂ _ (actualDistanceFrozenScalar n 0 (h p) * (k p (F p (Q p 0)) : ℂ)) = _
    rw [hFQ]
    have hu0 : (↑(u p) : ℂ) = actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ) := by
      dsimp only [u,actualDistanceLeadingUnit]
      rw [dif_pos hne]
      rfl
    change algebraMap ℂ _ _ = algebraMap ℂ _ (↑(u p) : ℂ)
    rw [hu0]
  obtain ⟨u',hu',hord,hI,heval,hcancel⟩ := actual_fiber_weighted_distance_words d m b x p hr hpk hb hD hm
    hpres hW hmW hforward hhp A (ψ p) (hplat p hp)
  have hFjet : ∀ t < j+1,
      ContDiff ℝ ∞ (Fw p (frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B t p) a)) ∧
      tsupport (Fw p (frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B t p) a)) ⊆ closedBall (0:V) (2*r) ∧
      ∀ i ≤ N, ∀ v ∈ closedBall (0:V) (2*r),
        ‖iteratedFDeriv ℝ i (Fw p (frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B t p) a)) v‖ ≤
          ((C₂*C₁*amp)*S^(2*t))*S^i := by
    intro t ht
    let ab := frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B t p) a
    have Hj (v : V) (hv : v ∈ closedBall (0:V) (2*r)) (i : ℕ) (hi : i ≤ N) :
        ‖iteratedFDeriv ℝ i ab (Q p v)‖ ≤ (C₁*amp*S^(2*t))*S^i := by
      have hJ := HC₁ p hp a hamp hS (fun l hl z => hjet l (by dsimp [N] at hl; omega) z) t ht i hi (Q p v)
      simpa only [pow_add,mul_assoc] using hJ
    obtain ⟨hs,hsu,hjb⟩ := HC₂ p hp ab (ab.smooth ⊤) hS
      (show 0 ≤ C₁*amp*S^(2*t) by positivity) Hj
    refine ⟨hs,hsu,fun i hi v hv => (hjb i hi v).trans_eq ?_⟩
    ring
  have H' := HC₃ (L p) (u p) hu (Q p 0) (ψ p) a (Fw p)
    hhp (hhH p hp) hf (show 0 ≤ C₂*C₁*amp by positivity) hS hq heval hFjet
  refine H'.trans_eq ?_
  ring

end
end Falconer
