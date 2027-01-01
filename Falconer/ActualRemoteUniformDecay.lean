import Falconer.ActualRemoteSphereDecay

/-! Uniform actual remote sphere integral over the finite parameter- and
angle-localized cover. In particular the constant is chosen before the
symbol, its derivative scale or the signed oscillation frequency. -/
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section

theorem actual_zoom_remote_uniform_decay {M : Type}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [FiniteDimensional ℝ M] [HasContDiffBump M] [HasContDiffBump (ZoomRemoteParameter M)]
    [MeasurableSpace M] [BorelSpace M]
    (n : ℕ) [Fact (Module.finrank ℝ M = n+2)]
    {Ψ : ℝ × (M × M) → ℝ} {O R : Set M} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : M, ‖w‖ = 1 → w ∈ O)
    {C : Set (ZoomRemoteParameter M)} (hC : IsCompact C)
    (hends : ∀ p ∈ C, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1 + p.2.2.1 • p.2.2.2 ∈ R)
    (hinv : ∀ p ∈ C, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (p.1,(q₁,x)) = Ψ (p.1,(q₂,x)))
    (χ : ZoomRemoteParameter M → ℝ) (plus minus : ZoomRemoteParameter M × M → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hplus : ContDiff ℝ ∞ plus) (hminus : ContDiff ℝ ∞ minus)
    {γ : ℝ} (hγ : 0 < γ)
    (hfloor : ∀ z ∈ closure ((C ×ˢ sphere (0:M) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0}),
      γ ≤ ‖zoomRemoteGradient Ψ z‖) (J : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ p ∈ C, ∀ a : M → ℂ, ContDiff ℝ ∞ a →
      ∀ r d W : ℝ, 1 ≤ W →
      (∀ w : M, ‖w‖ = 1 → ∀ i ≤ J, ‖iteratedFDeriv ℝ i a w‖ ≤ W^i) →
      let f := fun w : sphere (0:M) 1 =>
        ((χ p - plus (p,(w:M)) - minus (p,(w:M)) : ℝ) : ℂ) *
          (realPhaseExp (r*d) (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:M)) * a w)
      ‖∫ w : sphere (0:M) 1, f w ∂(volume : Measure M).toSphere‖ ≤
        B * (W/(W+|r| * |d|))^J := by
  classical
  letI : Fact (Module.finrank ℝ M = (n+1)+1) := ⟨Fact.out (p := Module.finrank ℝ M = n+2)⟩
  obtain ⟨N,center,T,u,ρ,β,hβ,hβB,hcover,H⟩ := exists_actual_remote_finite_partition (n+1)
    hδ hO hR hcR hΨ hflat hSphere hC hends hinv χ plus minus hγ hfloor
  let x := fun j : Fin N => (center j).1.1
  let e := fun j : Fin N => (center j).1.2
  have he (j : Fin N) : ‖e j‖ = 1 := (H j).2.2.1
  have ho (j : Fin N) (v : RemoteAxisSpace n) : ⟪e j,T j v⟫_ℝ = 0 := (H j).2.2.2.1 v
  let b (j : Fin N) (z : ZoomRemoteParameter M × M) :=
    offCapPartitionWeight β j z * (χ z.1 - plus z - minus z)
  have hb (j : Fin N) : ContDiff ℝ ∞ (b j) :=
    (contDiff_offCapPartitionWeight β j ∞ hβ).mul ((hχ.comp contDiff_fst).sub hplus |>.sub hminus)
  have hsupport (j : Fin N) (p : ZoomRemoteParameter M) (v : RemoteAxisSpace n)
      (hn : b j (p,gnomonicChart (e j) (T j) v) ≠ 0) :
      p ∈ ball (x j) (ρ j) ∧ ‖v‖ ≤ ρ j/3 := by
    have hw : offCapPartitionWeight β j (p,gnomonicChart (e j) (T j) v) ≠ 0 := by
      intro h; exact hn (by simp [b,h])
    obtain ⟨hp,v',hv',heq⟩ := (H j).2.2.2.2.2.2 _ (subset_closure hw)
      (norm_gnomonicChart (e j) (T j) (he j) (ho j) v)
    have heq' := gnomonicChart_injective (e j) (T j) (he j) (ho j) heq
    refine ⟨hp,?_⟩
    rw [← heq']
    have hvn : ‖v'‖ < ρ j/3 := by simpa using hv'
    exact hvn.le
  choose B hB hframe using fun j : Fin N =>
    actualRemote_gnomonic_frame_decay n hδ hO hR hcR hΨ hflat hSphere
      (e j) (T j) (he j) (ho j) (u j) (H j).2.1 (x j) (H j).1 (half_pos hγ)
      (H j).2.2.2.2.1 (H j).2.2.2.2.2.1 (b j) (hb j)
      (fun p _ v hn => (hsupport j p v hn).2) J
  refine ⟨∑ j : Fin N, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro p hp a ha r d W hW haj f
  let a' := fun w : sphere (0:M) 1 =>
    realPhaseExp (r*d) (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:M)) * a w
  have hphase : Continuous (fun w : sphere (0:M) 1 =>
      zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:M)) := by
    obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
    let g := fun w : sphere (0:M) 1 => (p.1,(((w:M),p.2.1),(p.2.2.1,p.2.2.2)))
    have hg : Continuous g := continuous_const.prodMk
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    exact hZ.continuousOn.comp_continuous hg
      (fun w => ⟨(hends p hp).1,hSphere _ (by simpa using w.2),
        (hends p hp).2.1,(hends p hp).2.2⟩)
  have hap : Continuous a' := by
    change Continuous (fun w : sphere (0:M) 1 =>
      realPhaseExp (r*d) (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:M)) * a w)
    unfold realPhaseExp
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul hphase)).mul continuous_const)).mul
      (ha.continuous.comp continuous_subtype_val)
  have hfc : Continuous f := by
    change Continuous (fun w : sphere (0:M) 1 =>
      ((χ p - plus (p,(w:M)) - minus (p,(w:M)) : ℝ) : ℂ) * a' w)
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub (hplus.continuous.comp (continuous_const.prodMk continuous_subtype_val))).sub
        (hminus.continuous.comp (continuous_const.prodMk continuous_subtype_val)))).mul hap
  letI : CompactSpace (sphere (0:M) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hf : Integrable f (volume : Measure M).toSphere :=
    hfc.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  have hd : Module.finrank ℝ M = Module.finrank ℝ (RemoteAxisSpace n) + 1 := by
    simp [RemoteAxisSpace,Fact.out (p := Module.finrank ℝ M = n+2)]
  have heq := actualRemoteSphere_sum_integral hp χ plus minus a' N β
    (fun j => (hβ j).continuous.measurable.comp
      (measurable_const.prodMk measurable_subtype_coe))
    hβB hcover ρ x e T he ho hd (fun j => (H j).2.2.2.2.2.2) hf
  dsimp only at heq
  change ‖∫ w : sphere (0:M) 1,
    ((χ p - plus (p,(w:M)) - minus (p,(w:M)) : ℝ) : ℂ) * a' w
      ∂(volume : Measure M).toSphere‖ ≤ _
  rw [heq]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  let P := fun v : RemoteAxisSpace n => fixedFrameZoomScalar Ψ (e j) (T j) (p.1,p.2,v)
  let F := fun v : RemoteAxisSpace n =>
    realPhaseExp (r*d) (P v) *
      (((b j (p,gnomonicChart (e j) (T j) v) * remoteDensity (Module.finrank ℝ M) v : ℝ) : ℂ) *
        a (gnomonicChart (e j) (T j) v))
  have heqI : ∀ v : RemoteAxisSpace n,
      remoteDensity (Module.finrank ℝ M) v •
        ((offCapPartitionWeight β j (p,(gnomonicSphereChart (e j) (T j) (he j) (ho j) v : M)) : ℂ) *
          (((χ p - plus (p, (gnomonicSphereChart (e j) (T j) (he j) (ho j) v : M)) -
            minus (p, (gnomonicSphereChart (e j) (T j) (he j) (ho j) v : M)) : ℝ) : ℂ) *
            a' (gnomonicSphereChart (e j) (T j) (he j) (ho j) v))) = F v := by
    intro v
    unfold F P a' b fixedFrameZoomScalar
    simp only [gnomonicSphereChart,Complex.real_smul,Complex.ofReal_mul]
    ring
  simp_rw [heqI]
  by_cases hh : p ∈ closedBall (x j) (ρ j)
  · exact hframe j p hh a ha r d W hW
      (fun v _ i hi => haj _ (norm_gnomonicChart (e j) (T j) (he j) (ho j) v) i hi)
  · have hz (v : RemoteAxisSpace n) : b j (p,gnomonicChart (e j) (T j) v) = 0 := by
      by_cases h : b j (p,gnomonicChart (e j) (T j) v) = 0
      · exact h
      · exact False.elim (hh (ball_subset_closedBall (hsupport j p v h).1))
    have hf0 : F = 0 := by funext v; simp [F,hz]
    rw [hf0]
    simp only [Pi.zero_apply,integral_zero,norm_zero]
    exact mul_nonneg (hB j) (pow_nonneg (div_nonneg (by linarith) (by positivity)) _)

end
end Falconer
