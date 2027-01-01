import Falconer.ActualRemoteUniformDecay
import Falconer.OffCapOrder
import Falconer.MorseCapSplit

/-! The finite parameter partition gives an exact split of the actual
oscillatory sphere integral into two near-cap terms and one summable
remote error. The derivative order matches the stationary phase remainder. -/
open Set MeasureTheory Metric
open scoped BigOperators ContDiff InnerProductSpace
namespace Falconer
noncomputable section

/-- For a weighted finite partition, the exact identity needs no
nonvanishing weights or disjoint support assumptions. -/
theorem weighted_morse_partition_integral {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (f : X → ℂ) (χ : ι → ℝ)
    (plus minus : ι → X → ℝ) (hχ : ∑ i ∈ s, χ i = 1)
    (hp : ∀ i ∈ s, Integrable (fun x => (plus i x : ℂ) * f x) μ)
    (hm : ∀ i ∈ s, Integrable (fun x => (minus i x : ℂ) * f x) μ)
    (hr : ∀ i ∈ s, Integrable (fun x => ((χ i - plus i x - minus i x : ℝ) : ℂ) * f x) μ) :
    (∫ x, f x ∂μ) =
      (∑ i ∈ s, ((∫ x, (plus i x : ℂ) * f x ∂μ) +
        (∫ x, (minus i x : ℂ) * f x ∂μ))) +
      ∑ i ∈ s, ∫ x, ((χ i - plus i x - minus i x : ℝ) : ℂ) * f x ∂μ := by
  classical
  let P := fun i x => (plus i x : ℂ) * f x
  let Q := fun i x => (minus i x : ℂ) * f x
  let R := fun i x => ((χ i - plus i x - minus i x : ℝ) : ℂ) * f x
  have hP : ∀ i ∈ s, Integrable (P i) μ := hp
  have hQ : ∀ i ∈ s, Integrable (Q i) μ := hm
  have hR : ∀ i ∈ s, Integrable (R i) μ := hr
  have he : f = fun x => ∑ i ∈ s, (P i x + Q i x + R i x) := by
    funext x
    have hi (i : ι) : P i x + Q i x + R i x = (χ i : ℂ) * f x := by
      simp only [P,Q,R,Complex.ofReal_sub]
      ring
    simp_rw [hi,← Finset.sum_mul,← Complex.ofReal_sum,hχ]
    simp
  calc
    (∫ x, f x ∂μ) = ∫ x, ∑ i ∈ s, (P i x + Q i x + R i x) ∂μ := by rw [← he]
    _ = ∑ i ∈ s, ∫ x, (P i x + Q i x + R i x) ∂μ := by
      exact integral_finset_sum s (fun i hi => ((hP i hi).add (hQ i hi)).add (hR i hi))
    _ = (∑ i ∈ s, (((∫ x, P i x ∂μ) + (∫ x, Q i x ∂μ)) +
        ∫ x, R i x ∂μ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        (∫ x, P i x + Q i x + R i x ∂μ) =
            (∫ x, P i x + Q i x ∂μ) + ∫ x, R i x ∂μ :=
          integral_add ((hP i hi).add (hQ i hi)) (hR i hi)
        _ = _ := by rw [integral_add (hP i hi) (hQ i hi)]
    _ = _ := Finset.sum_add_distrib

/-- Convert the collision-safe remote budget to the same absolute error
as stationary phase for high positive frequency. -/
theorem offCap_uniform_to_stationary_error (n J : ℕ) {freq W : ℝ} (hfreq : 1 ≤ freq) (hW : 1 ≤ W) :
    (W / (W+freq)) ^ offCapIntegrationOrder n J ≤
      freq ^ (-((n : ℝ)/2) - (J : ℝ)) * W ^ (2*J+n+3) := by
  have hfreq' : 0 < freq := zero_lt_one.trans_le hfreq
  have hW' : 0 ≤ W := zero_le_one.trans hW
  have hm : (W / (W+freq)) ^ offCapIntegrationOrder n J ≤ (W/freq)^offCapIntegrationOrder n J :=
    pow_le_pow_left₀ (div_nonneg hW' (by positivity))
      (div_le_div_of_nonneg_left hW' hfreq' (by linarith)) _
  apply hm.trans
  rw [div_pow,div_eq_mul_inv,← Real.rpow_natCast freq,← Real.rpow_neg hfreq'.le,mul_comm]
  have H := normalized_offCap_decay n J hfreq hW
  have hp : 0 < freq ^ ((n:ℝ)/2) := Real.rpow_pos_of_pos hfreq' _
  apply (le_of_mul_le_mul_left ?_ hp)
  have hcancel : (n:ℝ)/2 + (-((n:ℝ)/2) - (J:ℝ)) = -(J:ℝ) := by ring
  calc
    _ ≤ freq ^ (-(J:ℝ)) * W ^ (2*J+n+3) := H
    _ = _ := by rw [← mul_assoc,← Real.rpow_add hfreq',hcancel]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  [HasContDiffBump (ZoomRemoteParameter E)] [MeasurableSpace E] [BorelSpace E]

/-- The actual integral's cutoffs are integrable without assumptions on
the symbol off the sphere other than smoothness. -/
theorem actual_zoom_sphere_weighted_integrable
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (p : ZoomRemoteParameter E)
    (hp : p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1+p.2.2.1 • p.2.2.2 ∈ R)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) (b : E → ℝ) (hb : Continuous b) (freq : ℝ) :
    Integrable (fun w : sphere (0:E) 1 => (b w : ℂ) *
      (realPhaseExp freq (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w) * a w))
      (volume : Measure E).toSphere := by
  obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  let g := fun w : sphere (0:E) 1 => (p.1,(((w:E),p.2.1),(p.2.2.1,p.2.2.2)))
  have hg : Continuous g := continuous_const.prodMk
    ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
  have hphase : Continuous (fun w : sphere (0:E) 1 =>
      zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:E)) :=
    hZ.continuousOn.comp_continuous hg
      (fun w => ⟨hp.1,hSphere _ (by simpa using w.2),hp.2.1,hp.2.2⟩)
  have hp' : Continuous (fun w : sphere (0:E) 1 =>
      realPhaseExp freq (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:E))) := by
    unfold realPhaseExp
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul hphase)).mul continuous_const)
  letI : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ((Complex.continuous_ofReal.comp (hb.comp continuous_subtype_val)).mul
    (hp'.mul (ha.continuous.comp continuous_subtype_val))).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

/-- The actual full sphere integral minus the sum of its genuine near
cap integrals has the common stationary phase error order. Uniformity
holds on the compact parameter set; the cutoff weights can vanish. -/
theorem actual_zoom_stationary_partition_error
    (n : ℕ) [Fact (Module.finrank ℝ E = n+2)]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {C : Set (ZoomRemoteParameter E)} (hC : IsCompact C)
    (hends : ∀ p ∈ C, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1+p.2.2.1 • p.2.2.2 ∈ R)
    (hinv : ∀ p ∈ C, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (p.1,(q₁,x)) = Ψ (p.1,(q₂,x)))
    (N : ℕ) (χ : Fin N → ZoomRemoteParameter E → ℝ)
    (plus minus : Fin N → ZoomRemoteParameter E × E → ℝ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hplus : ∀ i, ContDiff ℝ ∞ (plus i))
    (hminus : ∀ i, ContDiff ℝ ∞ (minus i))
    (hχsum : ∀ p ∈ C, ∑ i : Fin N, χ i p = 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hfloor : ∀ i, ∀ z ∈ closure ((C ×ˢ sphere (0:E) 1) ∩
      {z | χ i z.1 - plus i z - minus i z ≠ 0}), γ ≤ ‖zoomRemoteGradient Ψ z‖)
    (J : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ p ∈ C, ∀ a : E → ℂ, ContDiff ℝ ∞ a →
      ∀ freq W : ℝ, 1 ≤ freq → 1 ≤ W →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ offCapIntegrationOrder (n+1) J,
        ‖iteratedFDeriv ℝ i a w‖ ≤ W^i) →
      let f := fun w : sphere (0:E) 1 =>
        realPhaseExp freq (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:E)) * a w
      ‖(∫ w, f w ∂(volume : Measure E).toSphere) -
        ∑ i : Fin N, ((∫ w, (plus i (p,(w:E)) : ℂ) * f w ∂(volume : Measure E).toSphere) +
          (∫ w, (minus i (p,(w:E)) : ℂ) * f w ∂(volume : Measure E).toSphere))‖ ≤
        B * (freq ^ (-((n+1:ℝ)/2) - (J:ℝ)) * W^(2*J+(n+1)+3)) := by
  classical
  let m := offCapIntegrationOrder (n+1) J
  choose B hB H using fun i : Fin N => actual_zoom_remote_uniform_decay n
    hδ hO hR hcR hΨ hflat hSphere hC hends hinv (χ i) (plus i) (minus i)
    (hχ i) (hplus i) (hminus i) hγ (hfloor i) m
  refine ⟨∑ i : Fin N, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro p hp a ha freq W hfreq hW hj f
  have hi (b : E → ℝ) (hb : Continuous b) : Integrable (fun w : sphere (0:E) 1 =>
      (b w : ℂ) * f w) (volume : Measure E).toSphere :=
    actual_zoom_sphere_weighted_integrable hδ hO hR hcR hΨ hflat hSphere p (hends p hp) a ha b hb freq
  have hpI (i : Fin N) (_ : i ∈ Finset.univ) : Integrable
      (fun w : sphere (0:E) 1 => (plus i (p,(w:E)) : ℂ) * f w) (volume : Measure E).toSphere :=
    hi _ ((hplus i).continuous.comp (continuous_const.prodMk continuous_id))
  have hmI (i : Fin N) (_ : i ∈ Finset.univ) : Integrable
      (fun w : sphere (0:E) 1 => (minus i (p,(w:E)) : ℂ) * f w) (volume : Measure E).toSphere :=
    hi _ ((hminus i).continuous.comp (continuous_const.prodMk continuous_id))
  have hrI (i : Fin N) (_ : i ∈ Finset.univ) : Integrable
      (fun w : sphere (0:E) 1 => ((χ i p - plus i (p,(w:E)) - minus i (p,(w:E)) : ℝ) : ℂ) * f w)
      (volume : Measure E).toSphere :=
    hi _ ((continuous_const.sub ((hplus i).continuous.comp (continuous_const.prodMk continuous_id))).sub
      ((hminus i).continuous.comp (continuous_const.prodMk continuous_id)))
  rw [weighted_morse_partition_integral _ Finset.univ f (fun i => χ i p)
    (fun i w => plus i (p,(w:E))) (fun i w => minus i (p,(w:E))) (hχsum p hp) hpI hmI hrI,
    add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hh := H i p hp a ha freq 1 W hW hj
  simp only [mul_one,abs_of_nonneg (show 0 ≤ freq by linarith),abs_one] at hh
  have hpower := offCap_uniform_to_stationary_error (n+1) J hfreq hW
  exact hh.trans (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add,Nat.cast_one] using hpower) (hB i))

end
end Falconer
