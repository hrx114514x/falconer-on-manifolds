import Falconer.UniformMorseAngularSplit
import Falconer.GnomonicCapExpansion
import Falconer.ReflectedMorseCap
import Falconer.ActualMorseCoefficient

/-! Use the support of the actual near cutoffs to replace their full sphere
integrals by integrals over one genuine inverse-Morse fiber. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Topology FourierTransform SchwartzMap Nat
noncomputable section
namespace Falconer
open Classical

variable {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem actualNear_fiber_support
    (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x p : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : K ⊆ ball x r)
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    (A : P × E → ℝ)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r))))
    {u : E} (hu : A (p,u) ≠ 0) :
    ∃ v ∈ closedBall (0:E) (2*r), b p + (m.symm (p,v)).2 = u := by
  obtain ⟨z,⟨w,hw,rfl⟩,heq⟩ := hA (subset_closure hu)
  have hwD : w ∈ ball x r ×ˢ ball (0:E) (3*r) :=
    ⟨hK hw.1, closedBall_subset_ball (by linarith) hw.2⟩
  have hp : w.1 = p := (hpres w hwD).symm.trans (congrArg Prod.fst heq)
  refine ⟨w.2,hw.2,?_⟩
  have he : (p,w.2) = w := Prod.ext hp.symm rfl
  rw [he,← hp]
  rw [← hpres w hwD]
  exact congrArg Prod.snd heq

theorem actualNear_fiber_inverse_injOn
    (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x p : P) (r : ℝ) (hp : p ∈ ball x r)
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1) :
    InjOn (fun v : E => b p + (m.symm (p,v)).2) (ball 0 (3*r)) := by
  intro u hu v hv he
  have h : m.symm (p,u) = m.symm (p,v) := Prod.ext
    ((hpres (p,u) ⟨hp,hu⟩).trans (hpres (p,v) ⟨hp,hv⟩).symm) (add_left_cancel he)
  have h' := congrArg m h
  rw [m.right_inv (hD ⟨hp,hu⟩),m.right_inv (hD ⟨hp,hv⟩)] at h'
  exact congrArg Prod.snd h'

theorem actualNear_plus_support
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (C : V → ℝ) (A : E → ℝ) (g : E → E) {U : Set E}
    (hC0 : ∀ w, ⟪e,w⟫_ℝ ≤ 0 → C w = 0)
    (hC : ∀ u, C (gnomonicChart e T u) = A u)
    (hA : ∀ u, A u ≠ 0 → u ∈ g '' U)
    (w : sphere (0:V) 1)
    (hw : w ∉ gnomonicSphereChart e T he ho '' (g '' U)) :
    C w = 0 := by
  by_contra hn
  have hpos : 0 < ⟪e,(w:V)⟫_ℝ := lt_of_not_ge (fun h => hn (hC0 w h))
  obtain ⟨u,rfl⟩ : w ∈ range (gnomonicSphereChart e T he ho) := by
    rw [range_gnomonicSphereChart e T he ho L hL]
    exact hpos
  have hu : A u ≠ 0 := by
    intro hz
    exact hn ((hC u).trans hz)
  exact hw ⟨u,hA u hu,rfl⟩

/-- Both actual whole-sphere cap integrals are given by Gaussian integrals,
with the same translated inverse, opposite signs, and no conjugation. The
amplitude is the exact density times the respective actual cutoffs. -/
theorem actualNear_fiber_integrals
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (hd : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x p : P) {r : ℝ} (hr : 0 < r) (hp : p ∈ ball x r)
    {K : Set P} (hK : K ⊆ ball x r)
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:E) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    (A : P × E → ℝ) (plus minus : P × V → ℝ)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r))))
    (hplus0 : ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hminus0 : ∀ w, 0 ≤ ⟪e,w⟫_ℝ → minus (p,w) = 0)
    (hplus : ∀ u, plus (p,gnomonicChart e T u) = A (p,u))
    (hminus : ∀ u, minus (p,-gnomonicChart e T u) = A (p,u))
    (phase : sphere (0:V) 1 → ℝ)
    (hodd : ∀ w, phase (morseAntipode w) = -phase w)
    (a : sphere (0:V) 1 → ℂ) (c freq : ℝ)
    (hphase : ∀ v ∈ ball (0:E) (3*r),
      phase (gnomonicSphereChart e T he ho (b p + (m.symm (p,v)).2)) =
        c - (1/2) * ‖v‖^2) :
    let g := fun v : E => b p + (m.symm (p,v)).2
    let Fp := fun v : E => if v ∈ ball (0:E) (3*r) then
      gnomonicMorseDensity (Module.finrank ℝ V) g (fderiv ℝ g) v •
        (plus (p,gnomonicChart e T (g v)) • a (gnomonicSphereChart e T he ho (g v)))
      else 0
    let Fm := fun v : E => if v ∈ ball (0:E) (3*r) then
      gnomonicMorseDensity (Module.finrank ℝ V) g (fderiv ℝ g) v •
        (minus (p,-gnomonicChart e T (g v)) • a (morseAntipode (gnomonicSphereChart e T he ho (g v))))
      else 0
    (∫ w : sphere (0:V) 1, (plus (p,w) • a w) * realPhaseExp freq (phase w)
        ∂(volume : Measure V).toSphere) =
      realPhaseExp freq c * ∫ v : E, Fp v * gaussianWeight (((freq / 2 : ℝ) : ℂ) * Complex.I) v ∧
    (∫ w : sphere (0:V) 1, (minus (p,w) • a w) * realPhaseExp freq (phase w)
        ∂(volume : Measure V).toSphere) =
      realPhaseExp freq (-c) * ∫ v : E, Fm v * gaussianWeight (((-freq / 2 : ℝ) : ℂ) * Complex.I) v := by
  classical
  dsimp only
  let g := fun v : E => b p + (m.symm (p,v)).2
  let U := ball (0:E) (3*r)
  let Fp := fun v : E => if v ∈ U then
      gnomonicMorseDensity (Module.finrank ℝ V) g (fderiv ℝ g) v •
        (plus (p,gnomonicChart e T (g v)) • a (gnomonicSphereChart e T he ho (g v))) else 0
  let Fm := fun v : E => if v ∈ U then
      gnomonicMorseDensity (Module.finrank ℝ V) g (fderiv ℝ g) v •
        (minus (p,-gnomonicChart e T (g v)) • a (morseAntipode (gnomonicSphereChart e T he ho (g v)))) else 0
  obtain ⟨L,hL⟩ := exists_axialCoordinates e T he ho hd
  let L' := L.trans (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V)
  have hL' (t : ℝ) (z : E) : L' (t,z) = t • (-e) + reflectedMorseFrame T z := by
    change -(L (t,z)) = _
    rw [hL,smul_neg,reflectedMorseFrame_apply]
    abel
  have hg : InjOn g U := actualNear_fiber_inverse_injOn m b x p r hp hD hpres
  have hsmooth : ContDiffOn ℝ ∞ g U := by
    apply contDiffOn_const.add
    exact (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => ⟨hp,hv⟩)).snd
  have hder (v : E) (hv : v ∈ U) : HasFDerivWithinAt g (fderiv ℝ g v) U v :=
    ((hsmooth.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hsupp (u : E) (hu : A (p,u) ≠ 0) : u ∈ g '' U := by
    obtain ⟨v,hv,heq⟩ := actualNear_fiber_support m b x p hr hK hD hpres A hA hu
    exact ⟨v,closedBall_subset_ball (by linarith) hv,heq⟩
  have hpPhase (v : E) (hv : v ∈ U) :
      phase (gnomonicSphereChart e T he ho (g v)) = c + (-1) * ‖v‖^2 / 2 := by
    rw [hphase v hv]; ring
  have hpEq := gnomonic_morse_integral_eq e T he ho L hL g (fderiv ℝ g)
    (isOpen_ball.measurableSet : MeasurableSet U) hg hder phase
    (fun w => plus (p,w) • a w) Fp c (-1) freq hpPhase
    (fun v hv => if_pos hv) (fun v hv => if_neg hv)
  have hmEq := reflectedMorse_cap_integral_eq e T he ho L hL g (fderiv ℝ g)
    (isOpen_ball.measurableSet : MeasurableSet U) hg hder phase hodd
    (fun w => minus (p,w) • a w) Fm c (-1) freq hpPhase
    (fun v hv => if_pos hv) (fun v hv => if_neg hv)
  have hpZero (w : sphere (0:V) 1)
      (hw : w ∉ gnomonicSphereChart e T he ho '' (g '' U)) :
      (plus (p,w) • a w) * realPhaseExp freq (phase w) = 0 := by
    rw [actualNear_plus_support e T he ho L hL (fun w => plus (p,w)) (fun u => A (p,u))
      g hplus0 hplus hsupp w hw,zero_smul,zero_mul]
  have hmChart (u : E) : minus (p,gnomonicChart (-e) (reflectedMorseFrame T) u) = A (p,u) := by
    have h := congrArg Subtype.val (gnomonicSphereChart_reflected e T he ho u)
    change gnomonicChart (-e) (reflectedMorseFrame T) u = -gnomonicChart e T u at h
    rw [h,hminus]
  have hmZero (w : sphere (0:V) 1)
      (hw : w ∉ gnomonicSphereChart (-e) (reflectedMorseFrame T) (by simpa using he)
        (reflectedMorseFrame_orth e T ho) '' (g '' U)) :
      (minus (p,w) • a w) * realPhaseExp freq (phase w) = 0 := by
    have hzero : ∀ w, ⟪-e,w⟫_ℝ ≤ 0 → minus (p,w) = 0 := by
      intro w hw
      apply hminus0
      rw [inner_neg_left] at hw
      linarith
    rw [actualNear_plus_support (-e) (reflectedMorseFrame T) (by simpa using he)
      (reflectedMorseFrame_orth e T ho) L' hL' (fun w => minus (p,w)) (fun u => A (p,u))
      g hzero hmChart hsupp w hw,zero_smul,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hpZero] at hpEq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hmZero] at hmEq
  constructor
  · simpa only [mul_neg, mul_one, neg_neg] using hpEq
  · simpa only [mul_neg, mul_one] using hmEq

/-- The exact localized symbol, multiplied by the inverse density, has a
smooth zero extension with a *fixed* closed target ball. This requires a
smooth nonsingular inverse on the larger ball, and a smooth source symbol. -/
theorem actualNear_fiber_amplitude_smooth
    (d : ℕ) (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x p : P) {r : ℝ} (hr : 0 < r) (hp : p ∈ ball x r)
    {K : Set P} (hK : K ⊆ ball x r)
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:E) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × E)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:E) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × E → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r))))
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) :
    let g := fun v : E => b p + (m.symm (p,v)).2
    let F := fun v : E => if v ∈ ball (0:E) (3*r) then
      gnomonicMorseDensity d g (fderiv ℝ g) v • (A (p,g v) • a (g v)) else 0
    ContDiff ℝ ∞ F ∧ tsupport F ⊆ closedBall (0:E) (2*r) := by
  classical
  dsimp only
  let U := ball (0:E) (3*r)
  let Q := closedBall (0:E) (2*r)
  let g := fun v : E => b p + (m.symm (p,v)).2
  let f := fun v : E => gnomonicMorseDensity d g (fderiv ℝ g) v • (A (p,g v) • a (g v))
  have hQU : Q ⊆ U := closedBall_subset_ball (by linarith)
  have hg : InjOn g U := actualNear_fiber_inverse_injOn m b x p r hp hD hpres
  have hsmooth : ContDiffOn ℝ ∞ g U := by
    apply contDiffOn_const.add
    exact (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => ⟨hp,hv⟩)).snd
  have hdet (v : E) (hv : v ∈ U) : (fderiv ℝ g v).det ≠ 0 := by
    change (fderiv ℝ (fun v : E => b p + (m.symm (p,v)).2) v).det ≠ 0
    rw [fderiv_const_add]
    exact actualMorse_inverseFiber_det_ne_zero m (isOpen_ball.prod isOpen_ball) hW hD hm hmW hforward hpres (p,v) ⟨hp,hv⟩
  have hden : ContDiffOn ℝ ∞ (gnomonicMorseDensity d g (fderiv ℝ g)) U :=
    contDiffOn_morse_chart_density d hsmooth (hsmooth.fderiv_of_isOpen isOpen_ball (by simp)) hdet
  have hf : ContDiffOn ℝ ∞ f U :=
    hden.smul ((hAs.comp_contDiffOn (contDiffOn_const.prodMk hsmooth)).smul (ha.comp_contDiffOn hsmooth))
  have hf0 (v : E) (hv : v ∈ U \ Q) : f v = 0 := by
    have hAz : A (p,g v) = 0 := by
      by_contra hn
      obtain ⟨w,hw,heq⟩ := actualNear_fiber_support m b x p hr hK hD hpres A hA hn
      exact hv.2 (hg (hQU hw) hv.1 heq ▸ hw)
    simp [f,hAz]
  obtain ⟨F,hFs,_,hFU,hF0⟩ := smooth_zero_extension_inside_compact
    (isOpen_ball : IsOpen U) (isCompact_closedBall _ _ : IsCompact Q) hQU f hf hf0
  have heq : F = fun v : E => if v ∈ U then f v else 0 := by
    funext v
    by_cases hv : v ∈ U
    · simpa only [if_pos hv] using hFU v hv
    · simpa only [if_neg hv] using hF0 v hv
  rw [← heq]
  refine ⟨hFs,closure_minimal ?_ isClosed_closedBall⟩
  intro v hv
  by_contra hn
  by_cases hu : v ∈ U
  · exact hv ((hFU v hu).trans (hf0 v ⟨hu,hn⟩))
  · exact hv (hF0 v hu)

/-- The normalized physical segment supplies exactly the sphere phase used
in the preceding fiber integrals, including zero displacement. No
division by the segment length is used in the antipodal identity. -/
theorem actualNear_zoom_fiber_phase
    {Ψ : ℝ × (V × V) → ℝ} {O R : Set V} {δ a s : ℝ} {y θ : V}
    (hO : IsOpen O) (hR : IsOpen R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (ha : a ∈ Ioo (-δ) δ)
    (hSphere : ∀ w : V, ‖w‖ = 1 → w ∈ O)
    (hodd : ∀ q ∈ O, -q ∈ O → ∀ x ∈ R, Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    (hseg : ∀ t ∈ Icc (0:ℝ) 1, y + (t*s) • θ ∈ R)
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (g : E → E) (U : Set E) (c : ℝ)
    (hphase : ∀ v ∈ U,
      fixedFrameZoomScalar Ψ e T (a,(y,s,θ),g v) = c - (1/2)*‖v‖^2) :
    let phase := fun w : sphere (0:V) 1 => zoomSegmentAngular Ψ a y s θ w
    (∀ w, phase (morseAntipode w) = -phase w) ∧
    (∀ v ∈ U, phase (gnomonicSphereChart e T he ho (g v)) = c - (1/2)*‖v‖^2) := by
  dsimp only
  refine ⟨?_,hphase⟩
  intro w
  have hw : ‖(w:V)‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp w.property
  have hpos := hSphere (w:V) hw
  have hneg := hSphere (-(w:V)) (by simpa only [norm_neg] using hw)
  exact zoomSegmentPhase_neg_pole hO hR hΨ (hodd (w:V) hpos hneg) ha hpos hneg hseg

/-- Once the genuine whole-sphere cap integral has been reduced to its
Gaussian fiber, the same finite word expansion gives the full remainder.
Here lam is signed: take lam = freq for the positive cap and lam = -freq
for the antipodal cap. This requires only the stated amplitude jet budget. -/
theorem actualNear_gaussian_word_expansion {ι : Type*} [Fintype ι]
    (J : ℂ) (F : E → ℂ) (c freq lam : ℝ) (hlam : lam ≠ 0)
    (hJ : J = realPhaseExp freq c * ∫ x : E, F x *
      gaussianWeight (((lam / 2 : ℝ) : ℂ) * Complex.I) x)
    (hsmooth : ContDiff ℝ ∞ F) {K : Set E} (hK : IsCompact K) (hS : tsupport F ⊆ K)
    (n : ℕ) (basis : OrthonormalBasis ι ℝ E) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hjets : ∀ j ≤ 2*(n+1)+(Module.finrank ℝ E+1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j F x‖ ≤ B * A^j) :
    let r := lam / 2
    let C := ((Real.pi : ℂ) / ((r : ℂ) * Complex.I)) ^ (Module.finrank ℝ E / 2 : ℂ)
    ‖J - realPhaseExp freq c * (C *
        ∑ j ∈ Finset.range (n+1), ((j ! : ℂ)⁻¹ * (-Complex.I / (2 * (lam : ℂ)))^j) *
          ∑ σ : Fin j → ι, gaussianDirectionWord F (j+j) (repeatedBasisDirections basis σ) 0)‖ ≤
      (Real.pi / |r|) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ((Real.pi^2 / |r|) ^ (n+1) / (n ! : ℝ)) *
          (morseFourierConstant E K (2*(n+1)) B * A^(2*(n+1)+(Module.finrank ℝ E+1))) := by
  dsimp only
  let r := lam/2
  have hr : r ≠ 0 := div_ne_zero hlam (by norm_num)
  have hsup : HasCompactSupport F := hK.of_isClosed_subset isClosed_closure hS
  let f := compactSchwartzAmplitude F hsmooth hsup
  have heq := gaussian_multiplier_integral_eq_words f basis n hlam
  change (∫ ξ : E, (𝓕 F) ξ * imaginaryQuadraticTaylor n (Real.pi ^ 2 / r) ‖ξ‖) = _ at heq
  rw [show (f : E → ℂ) = F from rfl] at heq
  dsimp only [r] at heq
  rw [hJ, ← mul_sub, norm_mul, norm_realPhaseExp, one_mul, ← heq]
  have h := quadratic_stationary_phase_frequency_budget n hr f
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hj := compact_fourier_moment_le_morse_budget hsmooth hK hS (2*(n+1)) hA hB hjets
  simpa only [← pow_mul, mul_comm] using hj

end Falconer
