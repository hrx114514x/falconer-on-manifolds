import Falconer.ActualCenteredInverseError
import Falconer.CenteredChartSchwartz

/-! Positive frame insertion on the sphere, with the actual fixed centered
Schwartz extension and exact cap transport. -/
open Set Metric MeasureTheory Classical Filter
open scoped ContDiff BigOperators PowerSeries SchwartzMap InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [HasContDiffBump V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem actualPositive_frameSphere_inverse_error
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (rotate : E →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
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
    (plus : P × E → ℝ)
    (hplus0 : ∀ p ∈ K, ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hplus : ∀ p ∈ K, ∀ z, plus (p,gnomonicChart e T z) = A (p,z))
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*r))))
    (ψ : P → ℝ)
    (hplat : ∀ p ∈ K, ∀ v ∈ closedBall (0:V) r, A (p,b p+(m.symm (p,v)).2) = ψ p)
    {H : ℝ} (hH : 0 < H) (hhH : ∀ p ∈ K, h p ≤ H) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun p v => (m.symm (p,v)).2
    let F := fun p u => (m (p,u)).2
    let k := fun p v => actualMorseChartDensity (Module.finrank ℝ E)
      (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let c := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
    let L := fun p => actualDistanceFrozenSeries basis (c p) (k p ∘ F p) (Q p 0) (h p)
    let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
    let B := fun j p => PowerSeries.coeff (FrozenWord (Fin n)) j
      (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ (a : E → ℂ), ContDiff ℝ ∞ a →
      ∀ {amp S freq : ℝ},
      0 ≤ amp → 1 ≤ S → 0 < freq → S^2/(freq*h p) ≤ 1 →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 4*(j+1)+(n+1),
        ‖iteratedFDeriv ℝ i a w‖ ≤ amp*S^i) →
      ∀ (phase : sphere (0:E) 1 → ℝ), (∀ w, phase (morseAntipode w) = -phase w) →
      (∀ v ∈ ball (0:V) (3*r),
        phase (gnomonicSphereChart e T he ho (b p+Q p v)) = h p-(1/2)*‖v‖^2) →
      ∃ f : SchwartzMap V ℂ,
      (∀ v ∈ closedBall (0:V) (2*r), ∀ᶠ y in 𝓝 (Q p v),
        f y = a (rotate (gnomonicChart e T (b p+y)))) ∧
      let aB := fun t => frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B t p) f
      ∃ rep : ℕ → sphere (0:E) 1 → ℂ,
      (∀ t z, rep t (gnomonicSphereChart e T he ho z) = aB t (z-b p)) ∧
      let lam := freq*h p
      let G := realPhaseExp lam 1 * ((lam^(-(n:ℝ)/2):ℝ):ℂ)
      ‖(∑ t ∈ Finset.range (j+1), ((lam⁻¹:ℝ):ℂ)^t *
        ((∫ w : sphere (0:E) 1, (plus (p,w) • rep t w)*realPhaseExp freq (phase w)
            ∂(volume : Measure E).toSphere)/G)) -
          ψ p • a (rotate (gnomonicChart e T (b p+Q p 0)))‖ ≤
        C*amp*(S^2/lam)^(j+1)*S^(n+2) := by
  dsimp only
  let n := Module.finrank ℝ V
  let N := 4*(j+1)+(n+1)
  let basis := stdOrthonormalBasis ℝ V
  let Q := fun p v => (m.symm (p,v)).2
  let F := fun p u => (m (p,u)).2
  let k := fun p v => actualMorseChartDensity (Module.finrank ℝ E)
    (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
  let c := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
  let L := fun p => actualDistanceFrozenSeries basis (c p) (k p ∘ F p) (Q p 0) (h p)
  let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
  let B := fun t p => PowerSeries.coeff (FrozenWord (Fin n)) t
    (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
  let Fw := fun p (a : SchwartzMap V ℂ) (v : V) => if v ∈ ball (0:V) (3*r) then
    k p v • (A (p,b p+Q p v) • a (Q p v)) else 0
  have hm' : ContinuousOn m.symm (K ×ˢ closedBall (0:V) (2*r)) :=
    hm.continuousOn.mono (Set.prod_mono hKA (closedBall_subset_ball (by linarith)))
  obtain ⟨R,hR,hcap⟩ := exists_centered_cap_radius hK m hm'
  obtain ⟨β,hβi,hβo,C₁,hC₁,HC₁⟩ := actual_centered_schwartz_uniform
    isOpen_ball hK hKA e T he ho rotate b hb hR N
  obtain ⟨C₂,hC₂,HC₂⟩ := actualCentered_inverse_error (Module.finrank ℝ E) j m b x hr hb hD hm hpres
    hW hmW hforward hh hpos hK hKA hχ hχc hsub hplateau A hAs hA ψ hplat hH hhH
  refine ⟨C₂*C₁,by positivity,?_⟩
  intro p hp a ha amp S freq hamp hS hf hq hjet phase hodd hphase
  obtain ⟨f,hfs,hfe,hfg,hfj⟩ := HC₁ p hp a ha hS hamp hjet
  have hlocal : ∀ v ∈ closedBall (0:V) (2*r), ∀ᶠ y in 𝓝 (Q p v),
      f y = a (rotate (gnomonicChart e T (b p+y))) := fun v hv => hfg _ (hcap p hp v hv)
  refine ⟨f,hlocal,?_⟩
  dsimp only
  let aB := fun t => frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (B t p) f
  have hex (t : ℕ) := exists_centeredSphere_representative e T he ho (b p) (aB t)
  choose rep hrep using hex
  refine ⟨rep,hrep,?_⟩
  have hval : f (Q p 0) = a (rotate (gnomonicChart e T (b p+Q p 0))) :=
    by
      have heq : (fun y : V => f y) =ᶠ[𝓝 (Q p 0)]
          (fun y => a (rotate (gnomonicChart e T (b p+y)))) :=
        hlocal 0 (mem_closedBall_self (by positivity))
      exact heq.eq_of_nhds
  have hintegral (t : ℕ) :
      (∫ w : sphere (0:E) 1, (plus (p,w) • rep t w)*realPhaseExp freq (phase w)
        ∂(volume : Measure E).toSphere) =
      realPhaseExp freq (h p) * ∫ v : V, Fw p (aB t) v *
          gaussianWeight (((freq/2:ℝ):ℂ)*Complex.I) v :=
    actualCentered_positive_integral e T he ho hd m b x p hr (hKA hp) hKA hD hm hpres
      A plus hA (hplus0 p hp) (hplus p hp) phase hodd (aB t) (rep t) (hrep t)
      (h p) freq hphase
  have H := HC₂ p hp f (show 0 ≤ C₁*amp by positivity) hS hf hq hfj
  dsimp only at H
  simp_rw [hintegral]
  rw [← hval]
  simpa only [mul_assoc] using H

/-- Inactive frame selectors integrate to zero on the whole sphere, without
a division by the parameter weight or by the radial normalization. -/
theorem inactive_frameSphere_integral
    (plus : P × E → ℝ) (p : P) (hzero : ∀ w, plus (p,w) = 0)
    (rep : ℕ → sphere (0:E) 1 → ℂ) (phase : sphere (0:E) 1 → ℝ)
    (freq : ℝ) :
    ∀ t, (∫ w : sphere (0:E) 1, (plus (p,w) • rep t w)*realPhaseExp freq (phase w)
            ∂(volume : Measure E).toSphere) = 0 := by
  intro t
  simp [hzero]

/-- Finite positive frame recombination at a common physical stationary
direction. Individual weights need not be nonzero; only their sum is one.
The normalized errors are summed before any subsequent square. -/
theorem frameSphere_inverse_sum {ι : Type} (S : Finset ι)
    (ψ : ι → ℝ) (hψ : ∑ i ∈ S, ψ i = 1) (a : ℂ)
    (I : ι → ℂ) (err : ι → ℝ)
    (hI : ∀ i ∈ S, ‖I i-ψ i • a‖ ≤ err i) :
    ‖(∑ i ∈ S, I i)-a‖ ≤ ∑ i ∈ S, err i := by
  have htarget : (∑ i ∈ S, ψ i • a) = a := by
    rw [← Finset.sum_smul,hψ,one_smul]
  rw [← htarget,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hI)

/-- On the complete pullback of the selected cap, the representative of
each frozen inverse word is the corresponding differentiated original
angular symbol. The Schwartz plateau is not another angular selector. -/
theorem centeredSphere_rep_frozenWord_original
    {I : Type} (axis : I → V) (L : FrozenWord I)
    (f : SchwartzMap V ℂ) (a : V → ℂ) (z : V)
    (heq : (fun y => f y) =ᶠ[𝓝 z] a)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ y, ⟪e,T y⟫_ℝ = 0) (center : V)
    (rep : sphere (0:E) 1 → ℂ)
    (hrep : ∀ v, rep (gnomonicSphereChart e T he ho v) =
      (frozenWordEval (frozenSchwartzAxis axis) L f) (v-center)) :
    rep (gnomonicSphereChart e T he ho (center+z)) =
      ambientWordApply axis L.support (fun w _ => L w) a z := by
  obtain ⟨D,heD,hD,hz⟩ := _root_.eventually_nhds_iff.mp heq
  rw [hrep,add_sub_cancel_left,← ambientWordApply_eq_frozenSchwartz axis L.support L (fun _ hw => hw) f z]
  exact ambientWordApply_eqOn axis L.support hD (fun _ _ _ _ => rfl) heD hz

/-- Equality of the actual selected integrands on the entire sphere:
outside the true support both vanish, and inside it the independent
Schwartz plateau leaves the original finite angular word unchanged. -/
theorem centeredSphere_selected_word_eq
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x p : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : K ⊆ ball x r)
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    (A : P × V → ℝ) (plus : P × E → ℝ)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*r))))
    (hplus0 : ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hplus : ∀ z, plus (p,gnomonicChart e T z) = A (p,z))
    {I : Type} (axis : I → V) (B : FrozenWord I)
    (f : SchwartzMap V ℂ) (a : V → ℂ)
    (hlocal : ∀ v ∈ closedBall (0:V) (2*r), (fun y => f y) =ᶠ[𝓝 ((m.symm (p,v)).2)] a)
    (rep orig : sphere (0:E) 1 → ℂ)
    (hrep : ∀ z, rep (gnomonicSphereChart e T he ho z) =
      (frozenWordEval (frozenSchwartzAxis axis) B f) (z-b p))
    (horig : ∀ z, orig (gnomonicSphereChart e T he ho z) =
      ambientWordApply axis B.support (fun w _ => B w) a (z-b p)) :
    ∀ w : sphere (0:E) 1, plus (p,w) • rep w = plus (p,w) • orig w := by
  obtain ⟨L,hL⟩ := exists_axialCoordinates e T he ho hd
  let g := fun v : V => b p+(m.symm (p,v)).2
  have hs (z : V) (hz : A (p,z) ≠ 0) : z ∈ g '' closedBall (0:V) (2*r) :=
    actualNear_fiber_support m b x p hr hK hD hpres A hA hz
  intro w
  by_cases hw : w ∈ gnomonicSphereChart e T he ho '' (g '' closedBall (0:V) (2*r))
  · obtain ⟨z,⟨v,hv,rfl⟩,rfl⟩ := hw
    have h := centeredSphere_rep_frozenWord_original axis B f a ((m.symm (p,v)).2)
      (hlocal v hv) e T he ho (b p) rep hrep
    change plus (p,(gnomonicSphereChart e T he ho (g v) : E)) •
        rep (gnomonicSphereChart e T he ho (g v)) = _
    rw [horig]
    dsimp only [g] at *
    rw [add_sub_cancel_left,h]
  · rw [actualNear_plus_support e T he ho L hL (fun w => plus (p,w)) (fun z => A (p,z))
      g hplus0 hplus hs w hw]
    simp

/-- All active frames have a common phase and physical stationary symbol.
The radial weight and amplitude scale are therefore common to the frame
sum; inactive frames do not consume a separate error. -/
theorem frameSphere_inverse_sum_active {ι : Type} (S : Finset ι)
    (K : Set ι) (ψ : ι → ℝ) (hψ : ∑ i ∈ S, ψ i = 1)
    (a : ℂ) (I : ι → ℂ) (C : ι → ℝ) (err : ℝ)
    (hC : ∀ i ∈ S, 0 ≤ C i) (he : 0 ≤ err)
    (hactive : ∀ i ∈ S, i ∈ K → ‖I i-ψ i • a‖ ≤ C i*err)
    (hinactive : ∀ i ∈ S, i ∉ K → I i = 0 ∧ ψ i = 0) :
    ‖(∑ i ∈ S, I i)-a‖ ≤ (∑ i ∈ S, C i)*err := by
  rw [Finset.sum_mul]
  apply frameSphere_inverse_sum S ψ hψ a I
  intro i hi
  by_cases hik : i ∈ K
  · exact hactive i hi hik
  · obtain ⟨hI,hp⟩ := hinactive i hi hik
    rw [hI,hp,zero_smul,sub_zero,norm_zero]
    exact mul_nonneg (hC i hi) he

/-- The quantitative estimate for the true original angular word, independent
    of the auxiliary compact extension. -/
theorem actualPositive_frameSphere_original_inverse_error
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (rotate : E →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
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
    (plus : P × E → ℝ)
    (hplus0 : ∀ p ∈ K, ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hplus : ∀ p ∈ K, ∀ z, plus (p,gnomonicChart e T z) = A (p,z))
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*r))))
    (ψ : P → ℝ)
    (hplat : ∀ p ∈ K, ∀ v ∈ closedBall (0:V) r, A (p,b p+(m.symm (p,v)).2) = ψ p)
    {H : ℝ} (hH : 0 < H) (hhH : ∀ p ∈ K, h p ≤ H) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun p v => (m.symm (p,v)).2
    let F := fun p u => (m (p,u)).2
    let k := fun p v => actualMorseChartDensity (Module.finrank ℝ E)
      (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let c := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
    let L := fun p => actualDistanceFrozenSeries basis (c p) (k p ∘ F p) (Q p 0) (h p)
    let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
    let B := fun j p => PowerSeries.coeff (FrozenWord (Fin n)) j
      (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ (a : E → ℂ), ContDiff ℝ ∞ a →
      ∀ {amp S freq : ℝ},
      0 ≤ amp → 1 ≤ S → 0 < freq → S^2/(freq*h p) ≤ 1 →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 4*(j+1)+(n+1),
        ‖iteratedFDeriv ℝ i a w‖ ≤ amp*S^i) →
      ∀ (phase : sphere (0:E) 1 → ℝ), (∀ w, phase (morseAntipode w) = -phase w) →
      (∀ v ∈ ball (0:V) (3*r),
        phase (gnomonicSphereChart e T he ho (b p+Q p v)) = h p-(1/2)*‖v‖^2) →
      ∀ orig : ℕ → sphere (0:E) 1 → ℂ,
      (∀ t z, orig t (gnomonicSphereChart e T he ho z) =
        ambientWordApply (fun i => basis i) (B t p).support (fun w _ => B t p w)
          (fun y => a (rotate (gnomonicChart e T (b p+y)))) (z-b p)) →
      let lam := freq*h p
      let G := realPhaseExp lam 1 * ((lam^(-(n:ℝ)/2):ℝ):ℂ)
      ‖(∑ t ∈ Finset.range (j+1), ((lam⁻¹:ℝ):ℂ)^t *
        ((∫ w : sphere (0:E) 1, (plus (p,w) • orig t w)*realPhaseExp freq (phase w)
            ∂(volume : Measure E).toSphere)/G)) -
          ψ p • a (rotate (gnomonicChart e T (b p+Q p 0)))‖ ≤
        C*amp*(S^2/lam)^(j+1)*S^(n+2) := by
  dsimp only
  let n := Module.finrank ℝ V
  let basis := stdOrthonormalBasis ℝ V
  let Q := fun p v => (m.symm (p,v)).2
  let F := fun p u => (m (p,u)).2
  let k := fun p v => actualMorseChartDensity (Module.finrank ℝ E)
    (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
  let c := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
  let L := fun p => actualDistanceFrozenSeries basis (c p) (k p ∘ F p) (Q p 0) (h p)
  let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
  let B := fun t p => PowerSeries.coeff (FrozenWord (Fin n)) t
    (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
  obtain ⟨C,hC,HC⟩ := actualPositive_frameSphere_inverse_error j e T he ho hd rotate m b x hr hb hD hm
    hpres hW hmW hforward hh hpos hK hKA hχ hχc hsub hplateau A hAs plus hplus0 hplus hA ψ hplat hH hhH
  refine ⟨C,hC,?_⟩
  intro p hp a ha amp S freq hamp hS hf hq hjet phase hodd hphase orig horig
  obtain ⟨f,hlocal,rep,hrep,H⟩ := HC p hp a ha hamp hS hf hq hjet phase hodd hphase
  have heq (t : ℕ) : (∫ w : sphere (0:E) 1, (plus (p,w) • orig t w)*realPhaseExp freq (phase w)
            ∂(volume : Measure E).toSphere) =
        (∫ w : sphere (0:E) 1, (plus (p,w) • rep t w)*realPhaseExp freq (phase w)
            ∂(volume : Measure E).toSphere) := by
    apply integral_congr_ae
    filter_upwards [] with w
    rw [centeredSphere_selected_word_eq e T he ho hd m b x p hr hKA hD hpres A plus hA
      (hplus0 p hp) (hplus p hp) (fun i => basis i) (B t p) f
      (fun y => a (rotate (gnomonicChart e T (b p+y)))) hlocal (rep t) (orig t)
      (hrep t) (horig t) w]
  simp_rw [heq]
  exact H

end
end Falconer
