import Falconer.ActualGraphCapRejection
import Falconer.ActualGraphUniformCapAmplitude
import Falconer.ActualRejectedSphereCap
import Falconer.ActualRemoteSphereIntegral
import Falconer.ActualRejectedNormalizedSlope
import Falconer.ActualGraphFourAngleFubini
import Falconer.ActualRejectedAmbientGnomonic
import Falconer.ActualRejectedUniformFramePhase
import Falconer.ActualGraphFourAngleOuter

open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Interval ComplexConjugate Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

theorem actualRejected_cap_sphere_decay_uniform
    {c : ℝ} (hc : 0 < c) (Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (q : E) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E) (hq : ‖q‖ = 1)
      (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
      (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
      (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
      (D : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
      (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
      (hD : ∀ v, ⟪u,D v⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + D y),
      ∀ {δ r τ W : ℝ}, 0 < δ → δ ≤ 1 → r ≠ 0 → 0 < τ → 1 ≤ W →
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
  obtain ⟨A,hA,HA⟩ := actualGraph_uniform_cap_amplitude_jets (E:=E) (V:=RemoteAxisSpace n) (R:=1) zero_le_one (Module.finrank ℝ E)
  obtain ⟨C,hC,HC⟩ := rejectedAngularSlice_decay hc A Q hA hQ J
  refine ⟨C,hC,?_⟩
  intro q T hq hT hd u hu D L hD hL δ r τ W hδ hδ1 hr hτ hW P β a b g hP hβ ha hb hs hAll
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
    have h := HA q hq T hT β a b hβ ha hb hW (D y) u t hu.le
      (by simpa only [hL,add_comm] using hnorm) i
      (fun k hk => by simpa only [hL,add_comm] using (hj t ht k (hk.trans hiJ)).1)
      (fun k hk => by simpa only [hL,add_comm] using (hj t ht k (hk.trans hiJ)).2.1)
      (fun k hk => by simpa only [hL,add_comm] using (hj t ht k (hk.trans hiJ)).2.2)
    simpa only [f,hL,add_comm] using h
end
end Falconer


open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Interval ComplexConjugate Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- The actual physical scalar phase now decays on the entire angular cap,
without an externally supplied smooth slope function, independent phase,
or integrability premise. The fixed-axis physical floor and genuine
slope jets are the outputs required of the center failure argument. -/
theorem actualRejected_physical_sphere_cap_uniform
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {c : ℝ} (hc : 0 < c) (Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (q : E) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E) (hq : ‖q‖ = 1)
      (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
      (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
      (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
      (D : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
      (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
      (hD : ∀ v, ⟪u,D v⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + D y),
      ∀ {δ r τ W sign : ℝ}, 0 < δ → δ ≤ 1 → r ≠ 0 → 0 < τ → 1 ≤ W →
    (sign = 1 ∨ sign = -1) →
    ∀ (e : ℝ) (x y : E) (β a b : E → ℂ),
    (∀ w : E, ‖w‖=1 → (e,(w,x)) ∈ U ∧ (e,(w,y)) ∈ U) →
    ContDiff ℝ ∞ β → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    (∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
      gnomonicChart q T v = w) →
    (∀ z ∈ closedBall (0:RemoteAxisTail n) (δ/2),
      (∀ t ∈ Icc (-(δ/2)) (δ/2),
        c*τ ≤ sign*((rejectedChartSlope ψ (gnomonicChart q T) e x (L (t,z)) -
          rejectedChartSlope ψ (gnomonicChart q T) e y (L (t,z))) u)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j (deriv (fun t =>
          e*(ψ (e,(gnomonicChart q T (L (t,z)),x))-
             ψ (e,(gnomonicChart q T (L (t,z)),y))))) t‖ ≤ τ*(Q j*W^j)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i β (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i a (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i b (gnomonicChart q T (L (t,z)))‖ ≤ W^i)) →
    ‖∫ w : sphere (0:E) 1,
      Complex.exp (((r:ℂ)*Complex.I)*((e*(ψ (e,((w:E),x))-ψ (e,((w:E),y))):ℝ):ℂ))*
        β w*a w*conj (b w) ∂(volume : Measure E).toSphere‖ ≤
      (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
        (δ*C*(W/(|r| * τ))^J) := by
  obtain ⟨C,hC,HC⟩ := actualRejected_cap_sphere_decay_uniform (E:=E) (n:=n) hc Q hQ J
  refine ⟨C,hC,?_⟩
  intro q T hq hT hd u hu D L hD hL δ r τ W sign hδ hδ1 hr hτ hW hs e x y β a b hdom hβ ha hb hS hAll
  let P (w : E) := sign*(e*(ψ (e,(w,x))-ψ (e,(w,y))))
  have hMap (p : E) : Continuous (fun v : RemoteAxisSpace n => (e,(gnomonicChart q T v,p))) :=
    continuous_const.prodMk ((gnomonicChart_contDiff q T).continuous.prodMk continuous_const)
  have hP : Continuous (fun v : RemoteAxisSpace n => P (gnomonicChart q T v)) := by
    exact continuous_const.mul (continuous_const.mul
      ((hψ.continuousOn.comp_continuous (hMap x)
          (fun v => (hdom _ (norm_gnomonicChart q T hq hT v)).1)).sub
        (hψ.continuousOn.comp_continuous (hMap y)
          (fun v => (hdom _ (norm_gnomonicChart q T hq hT v)).2))))
  have hex (z : RemoteAxisTail n) (hz : z ∈ closedBall (0:RemoteAxisTail n) (δ/2)) :
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), HasDerivAt (fun t => P (gnomonicChart q T (L (t,z)))) (τ*g t) t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), c ≤ g t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j g t‖ ≤ Q j*W^j) := by
    obtain ⟨hF,hJ,hA⟩ := hAll z hz
    obtain ⟨g,hg,hder,hpos,hjet⟩ := actualRejected_normalized_slice_extension hU hψ
      (gnomonicChart q T) (gnomonicChart_contDiff q T) e x y (D z) u
      hδ hτ (W := W) hs
      (fun t _ => hdom _ (norm_gnomonicChart q T hq hT _)) Q J
      (by simpa only [hL,add_comm] using hF) (by simpa only [hL,add_comm] using hJ)
    exact ⟨g,hg,fun t ht => by simpa only [P,hL,add_comm] using hder t ht,hpos,hjet⟩
  classical
  let g (z : RemoteAxisTail n) : ℝ → ℝ :=
    if hz : z ∈ closedBall (0:RemoteAxisTail n) (δ/2) then Classical.choose (hex z hz) else 0
  have hG (z : RemoteAxisTail n) (hz : z ∈ closedBall (0:RemoteAxisTail n) (δ/2)) :=
    Classical.choose_spec (hex z hz)
  have hsn : sign ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h := HC q T hq hT hd u hu D L hD hL hδ hδ1 (mul_ne_zero hsn hr) hτ hW P β a b g hP hβ ha hb hS (by
    intro z hz
    have H := hG z hz
    simp only [g,dif_pos hz]
    exact ⟨H.1,fun t ht => H.2.1 t ⟨ht.1.le,ht.2.le⟩,H.2.2.1,H.2.2.2,(hAll z hz).2.2⟩)
  have hsignabs : |sign*r| = |r| := by rcases hs with rfl | rfl <;> simp
  rw [hsignabs] at h
  have hE (w : sphere (0:E) 1) :
    Complex.exp ((((sign*r:ℝ):ℂ)*Complex.I)*(P w:ℂ)) =
    Complex.exp (((r:ℂ)*Complex.I)*((e*(ψ (e,((w:E),x))-ψ (e,((w:E),y))):ℝ):ℂ)) := by
    congr 1
    exact remote_signed_phase_mul r _ sign hs
  simpa only [hE] using h
end
end Falconer

open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- Actual full angular cap estimate with the original shell radial
frequency, uniformly on the entire actual window (not just [1/2,2]).
The 4 is the literal support endpoint 1/4. -/
theorem actualGraphAngularPair_shell_decay_uniform {S : Set E}
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {c : ℝ} (hc : 0 < c) (Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (q : E) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E) (hq : ‖q‖ = 1)
      (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
      (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
      (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
      (D : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
      (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
      (hD : ∀ v, ⟪u,D v⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + D y),
      ∀ {δ R τ W sign : ℝ}, 0 < δ → δ ≤ 1 → 0 < R → 0 < τ → 1 ≤ W →
    (sign = 1 ∨ sign = -1) →
    ∀ (e : ℝ) (x y : S) (β : E → ℂ) (b₁ c₁ : E → S → ℂ),
    (∀ w : E, ‖w‖=1 → (e,(w,(x:E))) ∈ U ∧ (e,(w,(y:E))) ∈ U) →
    ContDiff ℝ ∞ β → ContDiff ℝ ∞ (fun a => b₁ a x) → ContDiff ℝ ∞ (fun a => c₁ a y) →
    (∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
      gnomonicChart q T v = w) →
    (∀ z ∈ closedBall (0:RemoteAxisTail n) (δ/2),
      (∀ t ∈ Icc (-(δ/2)) (δ/2),
        c*τ ≤ sign*((rejectedChartSlope ψ (gnomonicChart q T) e x (L (t,z)) -
          rejectedChartSlope ψ (gnomonicChart q T) e y (L (t,z))) u)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j (deriv (fun t =>
          e*(ψ (e,(gnomonicChart q T (L (t,z)),(x:E)))-
             ψ (e,(gnomonicChart q T (L (t,z)),(y:E)))))) t‖ ≤ τ*(Q j*W^j)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i β (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => b₁ a x) (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => c₁ a y) (gnomonicChart q T (L (t,z)))‖ ≤ W^i)) →
    ∀ t ∈ Ioc (1/4:ℝ) 4,
      ‖∫ w, actualGraphAngularPair ψ e R t (fun a => β a)
        (fun a => b₁ a) (fun a => c₁ a) x y w ∂(volume : Measure E).toSphere‖ ≤
      (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
        (δ*C*(4*W/(R*τ))^J) := by
  obtain ⟨C,hC,HC⟩ := actualRejected_physical_sphere_cap_uniform (n:=n) hU hψ hc Q hQ J
  refine ⟨C,hC,?_⟩
  intro q T hq hT hd u hu D L hD hL δ R τ W sign hδ hδ1 hR hτ hW hs e x y β b₁ c₁ hdom hβ hb hc₁ hS hAll t ht
  have ht0 : 0 < t := (by norm_num : (0:ℝ)<1/4).trans ht.1
  have hr : 0 < R*t := mul_pos hR ht0
  have h := HC q T hq hT hd u hu D L hD hL hδ hδ1 hr.ne' hτ hW hs e (x:E) (y:E) β (fun a => b₁ a x) (fun a => c₁ a y)
    hdom hβ hb hc₁ hS hAll
  have hEq (a : DirectionSphere E) :
      actualGraphAngularPair ψ e R t (fun a => β a) (fun a => b₁ a) (fun a => c₁ a) x y a =
        Complex.exp ((((R*t:ℝ):ℂ)*Complex.I)*((e*(ψ (e,((a:E),(x:E)))-ψ (e,((a:E),(y:E)))):ℝ):ℂ))*
        β a*b₁ a x*conj (c₁ a y) := by
    unfold actualGraphAngularPair actualGraphPhysicalScalar
    congr 3
    push_cast
    ring
  simp_rw [hEq]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (measureReal_nonneg)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hδ.le hC)
  rw [abs_of_pos hr]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw : 0 ≤ W*R*τ := by positivity
  nlinarith [mul_nonneg hw (show 0 ≤ 4*t-1 by linarith [ht.1])]
end
end Falconer


open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- For the genuine normalized physical phase, the same fixed axis
works at all nearby actual spatial pairs and transverse line coordinates.
The slope jet list is selected before the scale and center test. -/
theorem actualRejected_ambient_axis_and_jets_uniform {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (b : OrthonormalBasis ι ℝ A)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ w : E, ‖w‖=1 → ∀ x ∈ S, (e,(w,x)) ∈ U)
    (hinv : ∀ e p w z, (e,(p,z)) ∈ U → (e,(w,z)) ∈ U →
      radialNormalize p = radialNormalize w → ψ (e,(p,z)) = ψ (e,(w,z))) :
    ∃ C ≥ (0:ℝ), ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧
      ∀ (q : E) (hq : ‖q‖ = 1) (T : A →ₗᵢ[ℝ] E)
      (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
      (hTr : ∀ v : E, ⟪v,q⟫_ℝ = 0 → ∃ a : A, T a = v),
      ∀ e ∈ I, ∀ x₀ ∈ S, ∀ y₀ ∈ S, ∀ τ > (0:ℝ),
      τ < ‖e • retainedAngular ψ (e,(q,x₀)) - e • retainedAngular ψ (e,(q,y₀))‖ →
      ∀ s R δ W : ℝ, 0 ≤ s → 0 ≤ R → 0 < δ → δ ≤ 1 → 1 ≤ W →
      ‖e • x₀-e • y₀‖ ≤ R → C*(2*s+R*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∃ i sign : _, (sign=(1:ℝ) ∨ sign = -1) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        ‖e • x-e • x₀‖ ≤ s → ‖e • y-e • y₀‖ ≤ s →
        ‖e • x-e • y‖/τ ≤ W →
        ∀ z : A, ‖z‖ ≤ δ/2 → ∀ t ∈ Icc (-(δ/2)) (δ/2),
          τ/(2*((Fintype.card ι:ℝ)+1)) ≤ sign*
            ((rejectedChartSlope ψ (gnomonicChart q T) e x (z+t • b i) -
             rejectedChartSlope ψ (gnomonicChart q T) e y (z+t • b i)) (b i)) ∧
          (∀ j > 0, ‖iteratedFDeriv ℝ j (deriv (fun t =>
            e*(ψ (e,(gnomonicChart q T (z+t • b i),x))-
               ψ (e,(gnomonicChart q T (z+t • b i),y))))) t‖ ≤ τ*(Q j*W^j)) := by
  obtain ⟨C,hC,HC⟩ := actualRejectedChartSlope_drift_uniform_frame (V:=A) hU hψ hI hS hcS hdom
  obtain ⟨Q,hQ,HQ⟩ := actualRejected_scalar_IBP_jet_uniform_frame (V:=A) hU hψ hI hS hcS hdom
  refine ⟨C,hC,Q,hQ,?_⟩
  intro q hq T hT hTr e he x₀ hx₀ y₀ hy₀ τ hτ hfail s R δ W hs hR hδ hδ1 hW hdiam hbudget
  have hxM := hdom e he q hq x₀ hx₀
  have hyM := hdom e he q hq y₀ hy₀
  have hxD := (hψ.contDiffAt (hU.mem_nhds hxM)).differentiableAt (by simp)
  have hyD := (hψ.contDiffAt (hU.mem_nhds hyM)).differentiableAt (by simp)
  have hf := actualRejected_ambient_to_gnomonic_floor hU e q x₀ y₀ hq T hxM hyM hxD hyD
    (fun p z h₁ h₂ heq => hinv e p q z h₁ h₂ heq) hTr hfail
  obtain ⟨i,sign,hsign,H⟩ := rejected_axis_uniform_floor b
    (rejectedChartSlope ψ (gnomonicChart q T) e x₀ 0-rejectedChartSlope ψ (gnomonicChart q T) e y₀ 0) τ hτ hf
  refine ⟨i,sign,hsign,?_⟩
  intro x hx y hy hxs hys hxy z hz t ht
  have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hta := abs_le.mpr ht
  have hnorm : ‖z+t • b i‖ ≤ δ := (norm_add_le _ _).trans (by
    rw [norm_smul,Real.norm_eq_abs,hb,mul_one]; linarith)
  constructor
  · apply H
    refine (HC q hq T hT e he (z+t • b i)
      (by simpa [mem_closedBall,dist_zero_right] using hnorm.trans hδ1)
      0 (mem_closedBall_self zero_le_one) x hx y hy x₀ hx₀ y₀ hy₀).trans ?_
    exact (mul_le_mul_of_nonneg_left (by
      simp only [sub_zero]
      have h := mul_le_mul hdiam hnorm (norm_nonneg _) hR
      linarith [h]) hC).trans hbudget
  · intro j hj
    exact HQ q hq T hT e he x hx y hy z (hz.trans (by linarith)) (b i) hb t
      ⟨by linarith [ht.1],by linarith [ht.2]⟩ τ hτ W hW hxy j hj

end Falconer


open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- True ambient angular rejection of the actual phase, not a supplied
axis test. The axis and sign are chosen once at the fixed cell centers.
A finite orthonormal basis absorbs all possible fixed-axis constants
before the scales and cells are chosen. -/
theorem actualGraphAngularPair_center_failure_uniform {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (B : OrthonormalBasis ι ℝ (RemoteAxisSpace n))
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w : E, ‖w‖=1 → ∀ x∈S, (e,(w,x))∈U)
    (hinv : ∀ e p w z, (e,(p,z))∈U → (e,(w,z))∈U →
      radialNormalize p=radialNormalize w → ψ (e,(p,z))=ψ (e,(w,z)))
    (J : ℕ) :
    ∃ M ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (q : E) (hq : ‖q‖ = 1) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E)
      (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
      (hTr : ∀ v : E, ⟪v,q⟫_ℝ = 0 → ∃ a : RemoteAxisSpace n, T a = v)
      (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1),
      ∀ e∈I, ∀ x₀ y₀ : S, ∀ {τ s d δ W R : ℝ},
      0 < τ → 0 ≤ s → 0 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ W → 0 < R →
      τ < ‖e • retainedAngular ψ (e,(q,(x₀:E))) - e • retainedAngular ψ (e,(q,(y₀:E)))‖ →
      ‖e • (x₀:E)-e • (y₀:E)‖ ≤ d →
      M*(2*s+d*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∀ (β : E → ℂ) (b c : E → S → ℂ),
      ContDiff ℝ ∞ β →
      (∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
        gnomonicChart q T v = w) →
      ∀ x y : S, ‖e • (x:E)-e • (x₀:E)‖≤s → ‖e • (y:E)-e • (y₀:E)‖≤s →
      ‖e • (x:E)-e • (y:E)‖/τ ≤ W →
      ContDiff ℝ ∞ (fun a => b a x) → ContDiff ℝ ∞ (fun a => c a y) →
      (∀ v : RemoteAxisSpace n, ‖v‖ ≤ δ → ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i β (gnomonicChart q T v)‖≤W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => b a x) (gnomonicChart q T v)‖≤W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => c a y) (gnomonicChart q T v)‖≤W^i) →
      ∀ t ∈ Ioc (1/4:ℝ) 4,
      ‖∫ w, actualGraphAngularPair ψ e R t (fun a => β a)
        (fun a => b a) (fun a => c a) x y w ∂(volume : Measure E).toSphere‖ ≤
        (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
          (δ*C*(4*W/(R*τ))^J) := by
  classical
  obtain ⟨M,hM,Q,hQ,HM⟩ := actualRejected_ambient_axis_and_jets_uniform hU hψ B hI hS hcI hcS hdom hinv
  have hu (i : ι) : ‖B i‖=1 := B.orthonormal.norm_eq_one i
  choose D L hD hL using fun i : ι => exists_remoteAxis_coordinates (B i) (hu i)
  let c : ℝ := (2*((Fintype.card ι:ℝ)+1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C,hC,HC⟩ := actualGraphAngularPair_shell_decay_uniform (S:=S) (n:=n) hU hψ hc Q hQ J
  refine ⟨M,hM,C,hC,?_⟩
  intro q hq T hT hTr hd e he x₀ y₀ τ s d δ W R hτ hs hd0 hδ hδ1 hW hR hfail hdiam hbudget
  obtain ⟨i,sign,hsign,H⟩ := HM q hq T hT hTr e he x₀ x₀.property y₀ y₀.property τ hτ hfail
    s d δ W hs hd0 hδ hδ1 hW hdiam hbudget
  intro β b a hβ hβS x y hx hy hxy hb ha hj t ht
  have Hxy := H x x.property y y.property hx hy hxy
  have HAll : ∀ z ∈ closedBall (0:RemoteAxisTail n) (δ/2),
      (∀ t ∈ Icc (-(δ/2)) (δ/2),
        c*τ ≤ sign*((rejectedChartSlope ψ (gnomonicChart q T) e x ((L i) (t,z)) -
          rejectedChartSlope ψ (gnomonicChart q T) e y ((L i) (t,z))) (B i))) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j (deriv (fun t =>
          e*(ψ (e,(gnomonicChart q T ((L i) (t,z)),(x:E)))-
             ψ (e,(gnomonicChart q T ((L i) (t,z)),(y:E)))))) t‖ ≤ τ*(Q j*W^j)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j β (gnomonicChart q T ((L i) (t,z)))‖ ≤ W^j ∧
        ‖iteratedFDeriv ℝ j (fun v => b v x) (gnomonicChart q T ((L i) (t,z)))‖ ≤ W^j ∧
        ‖iteratedFDeriv ℝ j (fun v => a v y) (gnomonicChart q T ((L i) (t,z)))‖ ≤ W^j) := by
    intro z hz
    have hz' : ‖D i z‖ ≤ δ/2 := by
      rw [(D i).norm_map]
      simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨?_,?_,?_⟩
    · intro t ht
      simpa only [hL i,add_comm,mul_comm c τ,c,div_eq_mul_inv] using (Hxy (D i z) hz' t ht).1
    · intro t ht j hj hjJ
      simpa only [hL i,add_comm] using (Hxy (D i z) hz' t ht).2 j hj
    · intro t ht j hjJ
      exact hj ((L i) (t,z)) ((remoteAxis_large_box (hu i) (hD i) (hL i) hδ z t
        (by simpa only [mem_closedBall,dist_zero_right] using hz) (abs_le.mpr ht)).le) j hjJ
  exact HC q T hq hT hd (B i) (hu i) (D i) (L i) (hD i) (hL i) hδ hδ1 hR hτ hW hsign e x y β b a
      (fun w hw => ⟨hdom e he w hw x x.property,hdom e he w hw y y.property⟩) hβ hb ha hβS HAll t ht
end
end Falconer


open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- Full original four-transform angular-first rejected edge. The
ambient center failure, actual physical perturbation budget, actual
cap support and local symbol jets suffice; there is no assumed
oscillatory integral estimate, signed axis, or phase derivative. -/
theorem actualGraphFourTransforms_angular_first_center_uniform {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (B : OrthonormalBasis ι ℝ (RemoteAxisSpace n))
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w : E, ‖w‖=1 → ∀ x∈S, (e,(w,x))∈U)
    (hinv : ∀ e p w z, (e,(p,z))∈U → (e,(w,z))∈U →
      radialNormalize p=radialNormalize w → ψ (e,(p,z))=ψ (e,(w,z)))
    (J : ℕ) :
    ∃ M ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (q : E) (hq : ‖q‖ = 1) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E)
      (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
      (hTr : ∀ v : E, ⟪v,q⟫_ℝ = 0 → ∃ a : RemoteAxisSpace n, T a = v)
      (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1),
      ∀ e∈I, ∀ x₀ y₀ : S, ∀ {τ s d δ W R : ℝ},
      0 < τ → 0 ≤ s → 0 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ W → 0 < R →
      τ < ‖e • retainedAngular ψ (e,(q,(x₀:E))) - e • retainedAngular ψ (e,(q,(y₀:E)))‖ →
      ‖e • (x₀:E)-e • (y₀:E)‖ ≤ d →
      M*(2*s+d*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∀ (α₂ : Measure (DirectionSphere E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
      [IsFiniteMeasure ((volume : Measure E).toSphere)] [IsFiniteMeasure α₂]
      [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∀ (β₁ : E → ℂ) (β₂ : DirectionSphere E → ℂ) (b₁ c₁ : E → S → ℂ)
      (b₂ c₂ : DirectionSphere E → S → ℂ),
      ContDiff ℝ ∞ β₁ → Measurable β₂ →
      Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2) →
      (∀ q : DirectionSphere E, ‖β₁ q‖ ≤ 1) → (∀ q, ‖β₂ q‖ ≤ 1) →
      (∀ q : DirectionSphere E, ∀ x, ‖b₁ q x‖ ≤ 1) → (∀ q : DirectionSphere E, ∀ x, ‖c₁ q x‖ ≤ 1) →
      (∀ q x, ‖b₂ q x‖ ≤ 1) → (∀ q x, ‖c₂ q x‖ ≤ 1) →
      (∀ w : sphere (0:E) 1, β₁ w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
        gnomonicChart q T v = w) →
      (∀ᵐ x ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂),
        ‖e • (x.1.1:E)-e • (x₀:E)‖≤s ∧ ‖e • (x.2.1:E)-e • (y₀:E)‖≤s ∧
        ‖e • (x.1.1:E)-e • (x.2.1:E)‖/τ ≤ W ∧
        ContDiff ℝ ∞ (fun a => b₁ a x.1.1) ∧ ContDiff ℝ ∞ (fun a => c₁ a x.2.1) ∧
        (∀ v : RemoteAxisSpace n, ‖v‖ ≤ δ → ∀ i ≤ J,
          ‖iteratedFDeriv ℝ i β₁ (gnomonicChart q T v)‖≤W^i ∧
          ‖iteratedFDeriv ℝ i (fun a => b₁ a x.1.1) (gnomonicChart q T v)‖≤W^i ∧
          ‖iteratedFDeriv ℝ i (fun a => c₁ a x.2.1) (gnomonicChart q T v)‖≤W^i)) →
      ‖actualGraphFourTransforms ψ e R ((volume : Measure E).toSphere.prod α₂) μ₁ μ₂ ν₁ ν₂
        (fun q => β₁ q.1*β₂ q.2) (fun q => b₁ q) b₂ (fun q => c₁ q) c₂‖ ≤
      ((volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
        (δ*C*(4*W/(R*τ))^J)) * α₂.real univ *
        ((((μ₁.prod μ₂).prod (ν₁.prod ν₂)).prod
          (volume.restrict (Ioc (1/4:ℝ) 4))).real univ) := by
  obtain ⟨M,hM,C,hC,HC⟩ := actualGraphAngularPair_center_failure_uniform hU hψ B hI hS hcI hcS hdom hinv J
  refine ⟨M,hM,C,hC,?_⟩
  intro q hq T hT hTr hd e he x₀ y₀ τ s d δ W R hτ hs hd' hδ hδ1 hW hR hfail hdiam hbudget
    α₂ μ₁ μ₂ ν₁ ν₂ iα iα₂ iμ₁ iμ₂ iν₁ iν₂ β₁ β₂ b₁ c₁ b₂ c₂ hβ₁ hβ₂ hb₁ hc₁ hb₂ hc₂
    hβ₁B hβ₂B hb₁B hc₁B hb₂B hc₂B hS' hAll
  apply actualGraphFourTransforms_angular_first_of_pair_decay hU hψ e R
    (fun a ha x hx => hdom e he a (by simpa [mem_sphere,dist_zero_right] using ha) x hx)
    ((volume : Measure E).toSphere) α₂ μ₁ μ₂ ν₁ ν₂
    (fun q => β₁ q) β₂ (fun q => b₁ q) b₂ (fun q => c₁ q) c₂
    (hβ₁.continuous.measurable.comp measurable_subtype_coe) hβ₂ hb₁ hb₂ hc₁ hc₂
    hβ₁B hβ₂B hb₁B hb₂B hc₁B hc₂B (by positivity)
  filter_upwards [hAll] with x hx
  exact HC q hq T hT hTr hd e he x₀ y₀ hτ hs hd' hδ hδ1 hW hR hfail hdiam hbudget β₁ b₁ c₁ hβ₁ hS'
    x.1.1 x.2.1 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2

end
end Falconer


open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- Full original four-transform angular-second rejected edge. The
ambient center failure, actual physical perturbation budget, actual
cap support and local symbol jets suffice; there is no assumed
oscillatory integral estimate, signed axis, or phase derivative. -/
theorem actualGraphFourTransforms_angular_second_center_uniform {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (B : OrthonormalBasis ι ℝ (RemoteAxisSpace n))
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w : E, ‖w‖=1 → ∀ x∈S, (e,(w,x))∈U)
    (hinv : ∀ e p w z, (e,(p,z))∈U → (e,(w,z))∈U →
      radialNormalize p=radialNormalize w → ψ (e,(p,z))=ψ (e,(w,z)))
    (J : ℕ) :
    ∃ M ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (q : E) (hq : ‖q‖ = 1) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E)
      (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
      (hTr : ∀ v : E, ⟪v,q⟫_ℝ = 0 → ∃ a : RemoteAxisSpace n, T a = v)
      (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1),
      ∀ e∈I, ∀ x₀ y₀ : S, ∀ {τ s d δ W R : ℝ},
      0 < τ → 0 ≤ s → 0 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ W → 0 < R →
      τ < ‖e • retainedAngular ψ (e,(q,(x₀:E))) - e • retainedAngular ψ (e,(q,(y₀:E)))‖ →
      ‖e • (x₀:E)-e • (y₀:E)‖ ≤ d →
      M*(2*s+d*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∀ (α₁ : Measure (DirectionSphere E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
      [IsFiniteMeasure ((volume : Measure E).toSphere)] [IsFiniteMeasure α₁]
      [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∀ (β₂ : E → ℂ) (β₁ : DirectionSphere E → ℂ) (b₂ c₂ : E → S → ℂ)
      (b₁ c₁ : DirectionSphere E → S → ℂ),
      ContDiff ℝ ∞ β₂ → Measurable β₁ →
      Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2) →
      Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2) →
      (∀ q : DirectionSphere E, ‖β₂ q‖ ≤ 1) → (∀ q, ‖β₁ q‖ ≤ 1) →
      (∀ q : DirectionSphere E, ∀ x, ‖b₂ q x‖ ≤ 1) → (∀ q : DirectionSphere E, ∀ x, ‖c₂ q x‖ ≤ 1) →
      (∀ q x, ‖b₁ q x‖ ≤ 1) → (∀ q x, ‖c₁ q x‖ ≤ 1) →
      (∀ w : sphere (0:E) 1, β₂ w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
        gnomonicChart q T v = w) →
      (∀ᵐ x ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂),
        ‖e • (x.1.2:E)-e • (x₀:E)‖≤s ∧ ‖e • (x.2.2:E)-e • (y₀:E)‖≤s ∧
        ‖e • (x.1.2:E)-e • (x.2.2:E)‖/τ ≤ W ∧
        ContDiff ℝ ∞ (fun a => b₂ a x.1.2) ∧ ContDiff ℝ ∞ (fun a => c₂ a x.2.2) ∧
        (∀ v : RemoteAxisSpace n, ‖v‖ ≤ δ → ∀ i ≤ J,
          ‖iteratedFDeriv ℝ i β₂ (gnomonicChart q T v)‖≤W^i ∧
          ‖iteratedFDeriv ℝ i (fun a => b₂ a x.1.2) (gnomonicChart q T v)‖≤W^i ∧
          ‖iteratedFDeriv ℝ i (fun a => c₂ a x.2.2) (gnomonicChart q T v)‖≤W^i)) →
      ‖actualGraphFourTransforms ψ e R (α₁.prod ((volume : Measure E).toSphere)) μ₁ μ₂ ν₁ ν₂
        (fun q => β₁ q.1*β₂ q.2) b₁ (fun q => b₂ q) c₁ (fun q => c₂ q)‖ ≤
      ((volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
        (δ*C*(4*W/(R*τ))^J)) * α₁.real univ *
        ((((μ₁.prod μ₂).prod (ν₁.prod ν₂)).prod
          (volume.restrict (Ioc (1/4:ℝ) 4))).real univ) := by
  obtain ⟨M,hM,C,hC,HC⟩ := actualGraphAngularPair_center_failure_uniform hU hψ B hI hS hcI hcS hdom hinv J
  refine ⟨M,hM,C,hC,?_⟩
  intro q hq T hT hTr hd e he x₀ y₀ τ s d δ W R hτ hs hd' hδ hδ1 hW hR hfail hdiam hbudget
    α₁ μ₁ μ₂ ν₁ ν₂ iα iα₁ iμ₁ iμ₂ iν₁ iν₂ β₂ β₁ b₂ c₂ b₁ c₁ hβ₂ hβ₁ hb₂ hc₂ hb₁ hc₁
    hβ₂B hβ₁B hb₂B hc₂B hb₁B hc₁B hS' hAll
  apply actualGraphFourTransforms_angular_second_of_pair_decay hU hψ e R
    (fun a ha x hx => hdom e he a (by simpa [mem_sphere,dist_zero_right] using ha) x hx)
    α₁ ((volume : Measure E).toSphere) μ₁ μ₂ ν₁ ν₂
    β₁ (fun q => β₂ q) b₁ (fun q => b₂ q) c₁ (fun q => c₂ q)
    hβ₁ (hβ₂.continuous.measurable.comp measurable_subtype_coe) hb₁ hb₂ hc₁ hc₂
    hβ₁B hβ₂B hb₁B hb₂B hc₁B hc₂B (by positivity)
  filter_upwards [hAll] with x hx
  exact HC q hq T hT hTr hd e he x₀ y₀ hτ hs hd' hδ hδ1 hW hR hfail hdiam hbudget β₂ b₂ c₂ hβ₂ hS'
    x.1.2 x.2.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2

end
end Falconer
