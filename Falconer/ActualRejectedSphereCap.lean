import Falconer.ActualGraphCapRejection
import Falconer.ActualRemoteSphereIntegral

open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Interval ComplexConjugate Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- Exact angular sphere-to-box transport of the weighted phase, including
the original gnomonic density.  The transverse direction is fixed by the
selected axis. -/
theorem actualRejected_cap_sphere_box
    (q : E) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E) (hq : ‖q‖ = 1)
    (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
    (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
    (D : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
    (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
    (hD : ∀ v, ⟪u,D v⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + D y)
    {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (P : E → ℝ) (β a b : E → ℂ)
    (hs : ∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
      gnomonicChart q T v = w) :
    (∫ w : sphere (0:E) 1,
      Complex.exp (((r:ℂ)*Complex.I)*(P w:ℂ))*β w*a w*conj (b w)
      ∂(volume : Measure E).toSphere) =
      ∫ p in closedBall (0:RemoteAxisTail n) (δ/2) ×ˢ Ioc (-(δ/2)) (δ/2),
        Complex.exp (((r:ℂ)*Complex.I)*(P (gnomonicChart q T (L (p.2,p.1))):ℂ)) *
          (β (gnomonicChart q T (L (p.2,p.1))) * a (gnomonicChart q T (L (p.2,p.1))) *
          conj (b (gnomonicChart q T (L (p.2,p.1)))) *
          graphCapDensity (Module.finrank ℝ E) (L (p.2,p.1))) := by
  let g (w : sphere (0:E) 1) :=
    Complex.exp (((r:ℂ)*Complex.I)*(P w:ℂ))*β w*a w*conj (b w)
  let F (v : RemoteAxisSpace n) :=
    Complex.exp (((r:ℂ)*Complex.I)*(P (gnomonicChart q T v):ℂ)) *
      (β (gnomonicChart q T v)*a (gnomonicChart q T v)*conj (b (gnomonicChart q T v)) *
        graphCapDensity (Module.finrank ℝ E) v)
  have hns : ∀ w : sphere (0:E) 1, g w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
      gnomonicChart q T v = w := by
    intro w hw
    apply hs w
    intro hb
    exact hw (by simp [g,hb])
  have hF : Function.support F ⊆ closedBall (0:RemoteAxisSpace n) (δ/3) := by
    intro v hv
    have hβ : β (gnomonicChart q T v) ≠ 0 := by
      intro h
      exact hv (by simp [F,h])
    let w := gnomonicSphereChart q T hq hT v
    obtain ⟨z,hz,hzv⟩ := hs w hβ
    have heq : z = v := gnomonicChart_injective q T hq hT hzv
    exact ball_subset_closedBall (heq ▸ hz)
  change (∫ w, g w ∂(volume : Measure E).toSphere) = _
  rw [actualRemoteSphere_piece_integral q T hq hT hd g hns]
  have hE : (fun v : RemoteAxisSpace n => remoteDensity (Module.finrank ℝ E) v •
    g (gnomonicSphereChart q T hq hT v)) = F := by
    funext v
    simp only [g,F,remoteDensity,graphCapDensity,Complex.real_smul]
    change ((remoteDensity (Module.finrank ℝ E) v : ℝ):ℂ) *
      (Complex.exp (((r:ℂ)*Complex.I)*(P (gnomonicChart q T v):ℂ))*β (gnomonicChart q T v)*a (gnomonicChart q T v)*conj (b (gnomonicChart q T v))) = F v
    simp only [F,remoteDensity,graphCapDensity]
    ring
  rw [hE, remoteAxis_restricted_integral hu hD hL hδ F hF]

/-- True full angular cap integration, with the actual cap area retained.
The assumed positive normalized slice slope is the quantity supplied by
the fixed-axis drift and derivative-jet estimates. The resulting constant
is independent of cap radius, frequency, and threshold. -/
theorem actualRejected_cap_sphere_decay
    (q : E) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E) (hq : ‖q‖ = 1)
    (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
    (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
    (D : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
    (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
    (hD : ∀ v, ⟪u,D v⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + D y)
    {c : ℝ} (hc : 0 < c) (Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {δ r τ W : ℝ}, 0 < δ → δ ≤ 1 → r ≠ 0 → 0 < τ → 1 ≤ W →
    ∀ (P : E → ℝ) (β a b : E → ℂ) (g : RemoteAxisTail n → ℝ → ℝ),
    Continuous (fun v : RemoteAxisSpace n => P (gnomonicChart q T v)) → ContDiff ℝ ∞ β → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    (∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
      gnomonicChart q T v = w) →
    (∀ y ∈ closedBall (0:RemoteAxisTail n) (δ/2),
      ContDiff ℝ ∞ (g y) ∧
      (∀ t ∈ Ioo (-(δ/2)) (δ/2), HasDerivAt (fun t => P (gnomonicChart q T (L (t,y)))) (τ*g y t) t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), c ≤ g y t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i, 0 < i → i ≤ J →
        ‖iteratedFDeriv ℝ i (g y) t‖ ≤ Q i*W^i) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i β (gnomonicChart q T (L (t,y)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i a (gnomonicChart q T (L (t,y)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i b (gnomonicChart q T (L (t,y)))‖ ≤ W^i)) →
    ‖∫ w : sphere (0:E) 1,
      Complex.exp (((r:ℂ)*Complex.I)*(P w:ℂ))*β w*a w*conj (b w)
      ∂(volume : Measure E).toSphere‖ ≤
      (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
        (δ*C*(W/(|r| *τ))^J) := by
  obtain ⟨A,hA,HA⟩ := actualGraphCap_amplitude_jets q T (Module.finrank ℝ E) (R := 1) zero_le_one
  obtain ⟨C,hC,HC⟩ := rejectedAngularSlice_decay hc A Q hA hQ J
  refine ⟨C,hC,?_⟩
  intro δ r τ W hδ hδ1 hr hτ hW P β a b g hP hβ ha hb hs hAll
  rw [actualRejected_cap_sphere_box q T hq hT hd u hu D L hD hL hδ r P β a b hs]
  have hβS : ∀ v : RemoteAxisSpace n, δ/3 < ‖v‖ → β (gnomonicChart q T v) = 0 := by
    intro v hv
    by_contra hn
    obtain ⟨z,hz,hzv⟩ := hs (gnomonicSphereChart q T hq hT v) hn
    have heq := gnomonicChart_injective q T hq hT hzv
    exact (not_lt_of_ge hv.le) (by simpa [heq,mem_ball,dist_zero_right] using hz)
  let F (v : RemoteAxisSpace n) :=
    Complex.exp (((r:ℂ)*Complex.I)*(P (gnomonicChart q T v):ℂ)) *
      (β (gnomonicChart q T v)*a (gnomonicChart q T v)*conj (b (gnomonicChart q T v)) *
        graphCapDensity (Module.finrank ℝ E) v)
  have hcont : Continuous F := by
    apply Continuous.mul
    · exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hP))
    · exact ((((hβ.continuous.comp (gnomonicChart_contDiff q T).continuous).mul
        (ha.continuous.comp (gnomonicChart_contDiff q T).continuous)).mul
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp (hb.continuous.comp
          (gnomonicChart_contDiff q T).continuous))).mul
        (contDiff_graphCapDensity (Module.finrank ℝ E)).continuous)
  have hF : Function.support F ⊆ closedBall (0:RemoteAxisSpace n) (δ/3) := by
    intro v hv
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    exact hv (by simp [F,hβS v h])
  have hi : Integrable F volume :=
    hcont.integrable_of_hasCompactSupport ((isCompact_closedBall (0:RemoteAxisSpace n) (δ/3)).of_isClosed_subset
      isClosed_closure (closure_minimal hF isClosed_closedBall))
  change ‖∫ p in closedBall (0:RemoteAxisTail n) (δ/2) ×ˢ Ioc (-(δ/2)) (δ/2),
    F (L (p.2,p.1))‖ ≤ _
  apply norm_setIntegral_prod_le_of_uniform_section_bound
    (isCompact_closedBall _ _).measure_lt_top
    (remoteAxis_integrableOn hu hD hL F hi _)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  obtain ⟨hg,hder,hpos,hgj,hj⟩ := hAll y hy
  let f (t : ℝ) := β (gnomonicChart q T (L (t,y))) *
      a (gnomonicChart q T (L (t,y))) * conj (b (gnomonicChart q T (L (t,y)))) *
      graphCapDensity (Module.finrank ℝ E) (L (t,y))
  have hline : ContDiff ℝ ∞ (fun t : ℝ => L (t,y)) :=
    L.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hG := (gnomonicChart_contDiff q T).comp hline
  have hf : ContDiff ℝ ∞ f := (((hβ.comp hG).mul (ha.comp hG)).mul
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hb.comp hG))).mul
    ((contDiff_graphCapDensity (Module.finrank ℝ E)).comp hline)
  have he : f =ᶠ[𝓝 (-(δ/2))] (0:ℝ→ℂ) ∧ f =ᶠ[𝓝 (δ/2)] (0:ℝ→ℂ) := by
    rw [show -(δ/2) = -δ/2 by ring]
    apply remote_slice_small_ball_strips (fun t => L (t,y)) hδ (remoteAxis_abs_le_norm hu hD hL y)
    intro t ht
    by_contra! hh
    exact ht (by simp [f,hβS _ hh])
  have hab : -(δ/2) ≤ δ/2 := by linarith
  have hdiff : |δ/2 - -(δ/2)| = δ := by rw [show δ/2 - -(δ/2)=δ by ring,abs_of_pos hδ]
  rw [← intervalIntegral.integral_of_le hab]
  have h := HC (a := -(δ/2)) (b := δ/2) hr hτ (zero_le_one.trans hW)
    (P := fun t => P (gnomonicChart q T (L (t,y)))) (q := g y) (f := f)
    (hP.comp hline.continuous).continuousOn hg hf
    (by simpa only [min_eq_left hab,max_eq_right hab] using hder)
    (by simpa only [uIcc_of_le hab] using hpos) he.1 he.2 ?_
    (by simpa only [uIcc_of_le hab] using hgj)
  · rw [hdiff] at h
    exact h
  · intro t ht i hiJ
    rw [uIcc_of_le hab] at ht
    have hnorm : ‖L (t,y)‖ ≤ 1 := (remoteAxis_large_box hu hD hL hδ y t
      (by simpa only [mem_closedBall,dist_zero_right] using hy) (abs_le.mpr ht)).le.trans hδ1
    have h := HA β a b hβ ha hb hW (D y) u t hu.le
      (by simpa only [hL,add_comm] using hnorm) i
      (fun k hk => by simpa only [hL,add_comm] using (hj t ht k (hk.trans hiJ)).1)
      (fun k hk => by simpa only [hL,add_comm] using (hj t ht k (hk.trans hiJ)).2.1)
      (fun k hk => by simpa only [hL,add_comm] using (hj t ht k (hk.trans hiJ)).2.2)
    simpa only [f,hL,add_comm] using h
end
end Falconer
