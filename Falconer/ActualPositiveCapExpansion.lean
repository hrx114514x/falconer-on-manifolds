import Falconer.ActualNearDistancePolynomial
import Falconer.ActualUnweightedLeading

/-! The actual positive cap in the physical distance frequency, with
separate symbol size and derivative scale. No reflected or remote cap
appears in the estimated integral. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators Nat
namespace Falconer
noncomputable section

variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [HasContDiffBump E]
    [HasContDiffBump (FixedFrameMorseParameter E)] [MeasurableSpace E] [BorelSpace E]

theorem positiveCap_morseConstant_mul (K : Set V) (k : ℕ) (C B : ℝ) :
    morseFourierConstant V K k (C*B) = morseFourierConstant V K k C * B := by
  unfold morseFourierConstant
  ring

theorem actualPositiveCap_distance_budget
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (ho : ∀ v, ⟪e,T v⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x : P) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x ρ)
    (hb : ContDiffOn ℝ ∞ b (ball x ρ))
    (hD : ball x ρ ×ˢ ball (0:V) (3*ρ) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x ρ ×ˢ ball (0:V) (3*ρ)))
    (hpres : ∀ z ∈ ball x ρ ×ˢ ball (0:V) (3*ρ), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x ρ ×ˢ ball (0:V) (3*ρ)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × V → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*ρ))))
    (plus : P × E → ℝ)
    (hplus0 : ∀ p ∈ K, ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hplus : ∀ p ∈ K, ∀ v, plus (p,gnomonicChart e T v) = A (p,v))
    (hout : ∀ p ∉ K, ∀ w, plus (p,w) = 0)
    {H : ℝ} (hH : 0 < H) :
    ∃ C ≥ (0:ℝ), ∀ (p : P) (a : E → ℂ), ContDiff ℝ ∞ a →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 2*(j+1)+(Module.finrank ℝ V+1),
        ‖iteratedFDeriv ℝ i a w‖ ≤ B*S^i) →
      ∀ (phase : sphere (0:E) 1 → ℝ) {h r chord : ℝ},
      0 < h → h ≤ H → 0 < r → 0 < chord →
      (∀ w, phase (morseAntipode w) = -phase w) →
      (p ∈ K → ∀ v ∈ ball (0:V) (3*ρ),
        phase (gnomonicSphereChart e T he ho (b p+(m.symm (p,v)).2)) = h-(1/2)*‖v‖^2) →
      let lam := r*(chord*h)
      ‖(∫ w : sphere (0:E) 1, (plus (p,w) : ℂ) * (realPhaseExp (r*chord) (phase w) * a w)
          ∂(volume : Measure E).toSphere) -
        realPhaseExp lam 1 * ∑ k ∈ Finset.range (j+1),
          ((lam ^ (-((Module.finrank ℝ V:ℝ)/2+k)) : ℝ) : ℂ) *
          actualNearDistanceCoefficient e T m b ρ A K p a h 1 k‖ ≤
        C*B*(lam ^ (-((Module.finrank ℝ V:ℝ)/2) - (j+1:ℕ)) *
          S^(2*(j+1)+Module.finrank ℝ V+3)) := by
  classical
  let minus : P × E → ℝ := fun z => plus (z.1,-z.2)
  have hminus0 : ∀ p ∈ K, ∀ w, 0 ≤ ⟪e,w⟫_ℝ → minus (p,w) = 0 := by
    intro p hp w hw
    apply hplus0 p hp (-w)
    simpa using hw
  have hminus : ∀ p ∈ K, ∀ v, minus (p,-gnomonicChart e T v) = A (p,v) := by
    intro p hp v
    simpa [minus] using hplus p hp v
  obtain ⟨C,hC,HC⟩ := actualNear_frame_both_expansion (stdOrthonormalBasis ℝ V) j e T he ho hd
    m b x hρ hK hKx hb hD hm hpres hW hmW hforward A hAs hA plus minus hplus0 hminus0 hplus hminus
  let D := (2*Real.pi)^((Module.finrank ℝ V:ℝ)/2) * ((2*Real.pi^2)^(j+1)/(j ! : ℝ)) *
    morseFourierConstant V (closedBall (0:V) (2*ρ)) (2*(j+1)) C
  let s := ((Module.finrank ℝ V:ℝ)/2) + (j+1:ℕ)
  have hDc : 0 ≤ D := mul_nonneg (by positivity) (morseFourierConstant_nonneg hC)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  refine ⟨D*H^s,by positivity,fun p a ha S B hS hB hj phase h r chord hh hbound hr hchord hodd hphase => ?_⟩
  dsimp only
  rw [← actualNearFrame_distance_polynomial j e T m b ρ A K p a hh hr hchord (Or.inl rfl)]
  let freq := r*chord
  have hf : 0 < freq := mul_pos hr hchord
  have hmul (v : ℝ) (w : sphere (0:E) 1) :
      (v:ℂ) * (realPhaseExp freq (phase w) * a w) =
        (v • a w) * realPhaseExp freq (phase w) := by rw [Complex.real_smul]; ring
  change ‖(∫ w : sphere (0:E) 1, (plus (p,w):ℂ) * (realPhaseExp freq (phase w) * a w)
          ∂(volume : Measure E).toSphere) - _‖ ≤ _
  simp_rw [hmul]
  have hend : freq*h = r*(chord*h) := by dsimp [freq]; ring
  have hexp : -s = -((Module.finrank ℝ V:ℝ)/2) - (j+1:ℕ) := by dsimp [s]; ring
  have hbudget : D*B*(freq^(-s)*S^(2*(j+1)+Module.finrank ℝ V+3)) ≤
      D*H^s*B*((r*(chord*h))^(-s)*S^(2*(j+1)+Module.finrank ℝ V+3)) := by
    have H' := physical_remainder_scale hh hf hbound hs (mul_nonneg hDc hB)
      (show 0 ≤ S^(2*(j+1)+Module.finrank ℝ V+3) by positivity)
    rw [hend] at H'
    convert H' using 1 <;> ring
  rw [← hexp]
  apply le_trans ?_ hbudget
  by_cases hp : p ∈ K
  · have HH := HC p hp a ha hS hB hj phase h freq hf.ne' hodd (hphase hp)
    have Herr := actualNear_error_frequency_power (V := V) (closedBall (0:V) (2*ρ)) j (mul_nonneg hC hB) hS hf
    dsimp only at HH Herr
    have hp' : actualNearFrameApprox j e T m b ρ A K p a h freq 1 =
        actualNearWordApprox (stdOrthonormalBasis ℝ V) j
          (actualNearWeightedFiber e T m b ρ A p a 1) freq h freq := by
      simp [actualNearFrameApprox,hp]
    rw [hp']
    rw [hexp]
    refine (by simpa only [actualNearWeightedFiber,one_smul,mul_one] using HH.1 : ‖_ - _‖ ≤ _).trans ?_
    simp only [positiveCap_morseConstant_mul] at Herr ⊢
    convert Herr using 1 <;> dsimp [D] <;> ring
  · have hzero : (fun w : sphere (0:E) 1 => (plus (p,(w:E)) • a w) * realPhaseExp freq (phase w)) = 0 := by
      funext w
      simp [hout p hp (w:E)]
    rw [hzero]
    simp [actualNearFrameApprox,hp]
    positivity


/-- Frequency-independent Gaussian coefficient with the exact density
and chart, but no parameter or target weight. Only its jet at zero
is used, so no arbitrary extension away from the inverse chart is needed. -/
def actualPositiveCapUnweightedCoefficient
    (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (p : P) (a : E → ℂ) (h : ℝ) (j : ℕ) : ℂ :=
  let g := fun v : V => b p + (m.symm (p,v)).2
  let F := fun v : V => gnomonicMorseDensity (Module.finrank ℝ E) g (fderiv ℝ g) v •
      a (gnomonicChart e T (g v))
  let basis := stdOrthonormalBasis ℝ V
  let n := Module.finrank ℝ V
  let C := ((Real.pi : ℂ) / (((1 /2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ)
  (((h ^ ((n:ℝ)/2+j) : ℝ):ℂ) *
      (C * ((-Complex.I / (2 * (1:ℂ))) ^ j *
        ((j ! : ℂ)⁻¹ *
          ∑ σ : Fin j → Fin n, gaussianDirectionWord F (j+j) (repeatedBasisDirections basis σ) 0))))

/-- Extract the parameter weight from an actual cap on its plateau,
without dividing by it. In particular all weighted coefficients
vanish when the parameter weight is zero. -/
theorem actualPositiveCap_coefficient_factor
    (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) {ρ : ℝ} (hρ : 0 < ρ) (A : P × V → ℝ)
    (K : Set P) (p : P) (a : E → ℂ) (h χ : ℝ) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ 3*ρ)
    (hout : p ∉ K → χ = 0)
    (hplat : p ∈ K → ∀ v ∈ closedBall (0:V) δ, A (p,b p+(m.symm (p,v)).2) = χ)
    (hsmooth : p ∈ K → let g := fun v : V => b p+(m.symm (p,v)).2
      ContDiffOn ℝ ∞
        (fun v : V => gnomonicMorseDensity (Module.finrank ℝ E) g (fderiv ℝ g) v •
          a (gnomonicChart e T (g v))) (ball 0 δ)) :
    actualNearDistanceCoefficient e T m b ρ A K p a h 1 j =
      χ • actualPositiveCapUnweightedCoefficient e T m b p a h j := by
  classical
  by_cases hp : p ∈ K
  · let g := fun v : V => b p+(m.symm (p,v)).2
    let k := gnomonicMorseDensity (Module.finrank ℝ E) g (fderiv ℝ g)
    let aa := fun u : V => a (gnomonicChart e T u)
    let F := actualNearWeightedFiber e T m b ρ A p a 1
    have hF : ∀ z ∈ ball (0:V) δ, F z = k z • (A (p,g z) • aa (g z)) := by
      intro z hz
      have hz' : z ∈ ball (0:V) (3*ρ) := ball_subset_ball hδρ hz
      simp only [F,actualNearWeightedFiber,if_pos hz',one_smul,k,aa,g,mul_smul]
    have hword (n : ℕ) (v : Fin n → V) :
        gaussianDirectionWord F n v 0 = χ • gaussianDirectionWord (fun z => k z • aa (g z)) n v 0 :=
      actualNear_plateau_word_factor g (fun u => A (p,u)) χ k aa F hδ (hplat hp) hF
        (hsmooth hp) n v
    simp only [actualNearDistanceCoefficient,if_pos hp,actualPositiveCapUnweightedCoefficient]
    change _ * (_ * (_ * (_ * ∑ σ : Fin j → Fin (Module.finrank ℝ V),
      gaussianDirectionWord F (j+j) (repeatedBasisDirections (stdOrthonormalBasis ℝ V) σ) 0))) = _
    simp_rw [hword, ← Finset.smul_sum]
    simp only [Complex.real_smul]
    dsimp [k,aa,g]
    ring
  · simp [actualNearDistanceCoefficient,hp,hout hp]


/-- The local unweighted chart amplitude is smooth without requiring
the parameter weight to be nonzero. -/
theorem actualPositiveCap_unweighted_smooth
    (e : E) (T : V →ₗᵢ[ℝ] E)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x p : P) {ρ : ℝ} (hp : p ∈ ball x ρ)
    (hD : ball x ρ ×ˢ ball (0:V) (3*ρ) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x ρ ×ˢ ball (0:V) (3*ρ)))
    (hpres : ∀ z ∈ ball x ρ ×ˢ ball (0:V) (3*ρ), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x ρ ×ˢ ball (0:V) (3*ρ)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) :
    let g := fun v : V => b p+(m.symm (p,v)).2
    ContDiffOn ℝ ∞
      (fun v : V => gnomonicMorseDensity (Module.finrank ℝ E) g (fderiv ℝ g) v •
        a (gnomonicChart e T (g v))) (ball 0 (3*ρ)) := by
  dsimp only
  let U := ball (0:V) (3*ρ)
  let g := fun v : V => b p + (m.symm (p,v)).2
  have hsmooth : ContDiffOn ℝ ∞ g U := by
    apply contDiffOn_const.add
    exact (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => ⟨hp,hv⟩)).snd
  have hdet (v : V) (hv : v ∈ U) : (fderiv ℝ g v).det ≠ 0 := by
    change (fderiv ℝ (fun v : V => b p + (m.symm (p,v)).2) v).det ≠ 0
    rw [fderiv_const_add]
    exact actualMorse_inverseFiber_det_ne_zero m (isOpen_ball.prod isOpen_ball) hW hD hm hmW hforward hpres (p,v) ⟨hp,hv⟩
  have hden : ContDiffOn ℝ ∞ (gnomonicMorseDensity (Module.finrank ℝ E) g (fderiv ℝ g)) U :=
    contDiffOn_morse_chart_density _ hsmooth (hsmooth.fderiv_of_isOpen isOpen_ball (by simp)) hdet
  exact hden.smul ((ha.comp (gnomonicChart_contDiff e T)).comp_contDiffOn hsmooth)


/-- The entire positive cap polynomial admits the same external factor;
the frequency and stationary phase factors are unaffected. -/
theorem actualPositiveCap_polynomial_factor
    (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) {ρ : ℝ} (hρ : 0 < ρ) (A : P × V → ℝ)
    (K : Set P) (p : P) (a : E → ℂ) (h χ lam : ℝ) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ 3*ρ)
    (hout : p ∉ K → χ = 0)
    (hplat : p ∈ K → ∀ v ∈ closedBall (0:V) δ, A (p,b p+(m.symm (p,v)).2) = χ)
    (hsmooth : p ∈ K → let g := fun v : V => b p+(m.symm (p,v)).2
      ContDiffOn ℝ ∞
        (fun v : V => gnomonicMorseDensity (Module.finrank ℝ E) g (fderiv ℝ g) v •
          a (gnomonicChart e T (g v))) (ball 0 δ)) :
    realPhaseExp lam 1 * (∑ k ∈ Finset.range (j+1),
      ((lam ^ (-((Module.finrank ℝ V:ℝ)/2+k)) : ℝ) : ℂ) *
        actualNearDistanceCoefficient e T m b ρ A K p a h 1 k) =
    χ • (realPhaseExp lam 1 * ∑ k ∈ Finset.range (j+1),
      ((lam ^ (-((Module.finrank ℝ V:ℝ)/2+k)) : ℝ) : ℂ) *
        actualPositiveCapUnweightedCoefficient e T m b p a h k) := by
  rw [← mul_smul_comm,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [actualPositiveCap_coefficient_factor e T m b hρ A K p a h χ k
    hδ hδρ hout hplat hsmooth,mul_smul_comm]

/-- Uniform positive-cap expansion with the external parameter weight extracted. -/
theorem actualPositiveCap_factored_distance_budget
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (ho : ∀ v, ⟪e,T v⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x : P) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x ρ)
    (hb : ContDiffOn ℝ ∞ b (ball x ρ))
    (hD : ball x ρ ×ˢ ball (0:V) (3*ρ) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x ρ ×ˢ ball (0:V) (3*ρ)))
    (hpres : ∀ z ∈ ball x ρ ×ˢ ball (0:V) (3*ρ), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x ρ ×ˢ ball (0:V) (3*ρ)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × V → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*ρ))))
    (plus : P × E → ℝ)
    (hplus0 : ∀ p ∈ K, ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hplus : ∀ p ∈ K, ∀ v, plus (p,gnomonicChart e T v) = A (p,v))
    (hout : ∀ p ∉ K, ∀ w, plus (p,w) = 0)
    (χ : P → ℝ)
    (hχout : ∀ p ∉ K, χ p = 0)
    (hplat : ∀ p ∈ K, ∀ v ∈ closedBall (0:V) ρ,
      A (p,b p+(m.symm (p,v)).2) = χ p)
    {H : ℝ} (hH : 0 < H) :
    ∃ C ≥ (0:ℝ), ∀ (p : P) (a : E → ℂ), ContDiff ℝ ∞ a →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 2*(j+1)+(Module.finrank ℝ V+1),
        ‖iteratedFDeriv ℝ i a w‖ ≤ B*S^i) →
      ∀ (phase : sphere (0:E) 1 → ℝ) {h r chord : ℝ},
      0 < h → h ≤ H → 0 < r → 0 < chord →
      (∀ w, phase (morseAntipode w) = -phase w) →
      (p ∈ K → ∀ v ∈ ball (0:V) (3*ρ),
        phase (gnomonicSphereChart e T he ho (b p+(m.symm (p,v)).2)) = h-(1/2)*‖v‖^2) →
      let lam := r*(chord*h)
      ‖(∫ w : sphere (0:E) 1, (plus (p,w) : ℂ) * (realPhaseExp (r*chord) (phase w) * a w)
          ∂(volume : Measure E).toSphere) -
        χ p • (realPhaseExp lam 1 * ∑ k ∈ Finset.range (j+1),
          ((lam ^ (-((Module.finrank ℝ V:ℝ)/2+k)) : ℝ) : ℂ) *
          actualPositiveCapUnweightedCoefficient e T m b p a h k)‖ ≤
        C*B*(lam ^ (-((Module.finrank ℝ V:ℝ)/2) - (j+1:ℕ)) *
          S^(2*(j+1)+Module.finrank ℝ V+3)) := by
  obtain ⟨C,hC,HC⟩ := actualPositiveCap_distance_budget j e T he ho hd m b x hρ
    hK hKx hb hD hm hpres hW hmW hforward A hAs hA plus hplus0 hplus hout hH
  refine ⟨C,hC,fun p a ha S B hS hB hj phase h r chord hh hbound hr hchord hodd hphase => ?_⟩
  dsimp only
  have hsmooth (hp : p ∈ K) := (actualPositiveCap_unweighted_smooth e T m b x p
    (hKx hp) hD hm hpres hW hmW hforward a ha).mono
      (ball_subset_ball (by linarith : ρ ≤ 3*ρ))
  rw [← actualPositiveCap_polynomial_factor e T m b hρ A K p a h (χ p) (r*(chord*h)) j
    hρ (by linarith) (hχout p) (hplat p) hsmooth]
  exact HC p a ha hS hB hj phase hh hbound hr hchord hodd hphase

end
end Falconer
