import Falconer.ActualNearWholeCoefficientSupport

/-! Exact conversion of each genuine near chart polynomial to the distance
frequency. The zero parameter-weight branch is kept zero; the reflected
symbol's Gaussian words are unchanged, not conjugated. -/
open Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff Nat
namespace Falconer
noncomputable section

variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [CompleteSpace E] [HasContDiffBump E]
    [HasContDiffBump (FixedFrameMorseParameter E)] [MeasurableSpace E] [BorelSpace E]

theorem actual_zoom_distance_coefficient_support_expansion
    (n j : ℕ) [Fact (Module.finrank ℝ E = n+2)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ R,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1+p.2.1 • p.2.2 ∈ R)
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    ∃ ε > (0:ℝ), ε ≤ δ ∧
    let C := Icc (-(ε/2)) (ε/2) ×ˢ K
    ∃ (N : ℕ) (h : FixedFrameMorseParameter E → ℝ)
      (cpos cneg : Fin N → FixedFrameMorseParameter E → (E → ℂ) → ℕ → ℂ),
      (∀ p ∈ C, 0 < h p ∧ ∃ w : E, ‖w‖ = 1 ∧
        zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
        zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w = h p) ∧
      (∀ i p, p∈C → ∀ a k, ∃ w : E, ‖w‖=1 ∧
        zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
        zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w = h p ∧
        (cpos i p a k ≠ 0 → w ∈ tsupport a) ∧
        (cneg i p a k ≠ 0 → -w ∈ tsupport a)) ∧
      (∃ Bc ≥ (0:ℝ), ∀ (p) (_hp : p ∈ C) (a : E → ℂ) (S B : ℝ), ContDiff ℝ ∞ a →
        1 ≤ S → 0 ≤ B →
        (∀ w : E, ‖w‖ = 1 → ∀ k ≤ j+j, ‖iteratedFDeriv ℝ k a w‖ ≤ B*S^k) →
        ∀ i k, k ≤ j → ‖cpos i p a k‖ ≤ Bc*B*S^(k+k) ∧ ‖cneg i p a k‖ ≤ Bc*B*S^(k+k)) ∧
      ∃ U > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ p ∈ C, ∀ a : E → ℂ, ContDiff ℝ ∞ a →
        ∀ r chord D S : ℝ, 0 < r → 0 < chord → D = chord * h p →
        max 1 U ≤ r*D → 1 ≤ S →
        (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 2*(j+1)+(n+1)+3, ‖iteratedFDeriv ℝ i a w‖ ≤ S^i) →
        let freq := r*chord
        let lam := r*D
        let f := fun w : sphere (0:E) 1 =>
          realPhaseExp freq (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:E)) * a w
        ‖(∫ w, f w ∂(volume : Measure E).toSphere) -
          ∑ i : Fin N, ((realPhaseExp lam 1 *
            ∑ k ∈ Finset.range (j+1), ((lam ^ (-((n+1:ℝ)/2+k)) : ℝ):ℂ) * cpos i p a k) +
            (realPhaseExp lam (-1) *
            ∑ k ∈ Finset.range (j+1), ((lam ^ (-((n+1:ℝ)/2+k)) : ℝ):ℂ) * cneg i p a k))‖ ≤
          B*(lam ^ (-((n+1:ℝ)/2) - (j+1:ℕ)) * S^(2*(j+1)+(n+1)+3)) := by
  classical
  dsimp only
  obtain ⟨ε,hε,hεδ,N,χ,e,T,b,m,ρ,A,h,hcrit,⟨l,hl,U,hU,hbounds⟩,hχ,hχsum,hcommon,Hsupport,Hcoef,B,hB,H⟩ :=
    actual_zoom_full_sphere_coefficient_support_expansion n j hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit
  let cpos (i : Fin N) (p : FixedFrameMorseParameter E) (a : E → ℂ) (k : ℕ) :=
    actualNearDistanceCoefficient (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i)) p a (h p) 1 k
  let cneg (i : Fin N) (p : FixedFrameMorseParameter E) (a : E → ℂ) (k : ℕ) :=
    actualNearDistanceCoefficient (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i)) p a (h p) (-1) k
  let aexp : ℝ := (n+1:ℝ)/2+(j+1:ℕ)
  have hsupport : ∀ i p, p ∈ Icc (-(ε/2)) (ε/2) ×ˢ K → ∀ a k, ∃ w : E, ‖w‖=1 ∧
      zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
      zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w = h p ∧
      (cpos i p a k ≠ 0 → w ∈ tsupport a) ∧ (cneg i p a k ≠ 0 → -w ∈ tsupport a) := by
    intro i p hp a k
    by_cases hn : cpos i p a k ≠ 0 ∨ cneg i p a k ≠ 0
    · let w := gnomonicChart (e i) (T i) (b i p)
      have Hpos (h : cpos i p a k ≠ 0) := Hsupport i p a k 1 hp (Or.inl rfl) h
      have Hneg (h : cneg i p a k ≠ 0) := Hsupport i p a k (-1) hp (Or.inr rfl) h
      have hroot : ‖w‖=1 ∧ zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
          zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w = h p := by
        rcases hn with hpos | hneg
        · exact (Hpos hpos).2.2.2
        · exact (Hneg hneg).2.2.2
      exact ⟨w,hroot.1,hroot.2.1,hroot.2.2,fun hh => by simpa [w] using (Hpos hh).1,
        fun hh => by simpa [w] using (Hneg hh).1⟩
    · obtain ⟨_,w,hw,hgrad,hval⟩ := hcrit p hp
      exact ⟨w,hw,hgrad,hval,fun hh => (hn (Or.inl hh)).elim,fun hh => (hn (Or.inr hh)).elim⟩
  have hbcoef : ∃ Bc ≥ (0:ℝ), ∀ (p) (_hp : p ∈ Icc (-(ε/2)) (ε/2) ×ˢ K)
      (a : E → ℂ) (S B : ℝ), ContDiff ℝ ∞ a → 1 ≤ S → 0 ≤ B →
      (∀ w : E, ‖w‖ = 1 → ∀ k ≤ j+j, ‖iteratedFDeriv ℝ k a w‖ ≤ B*S^k) →
      ∀ i k, k ≤ j → ‖cpos i p a k‖ ≤ Bc*B*S^(k+k) ∧ ‖cneg i p a k‖ ≤ Bc*B*S^(k+k) := by
    obtain ⟨Bc,hBc,Hc⟩ := Hcoef U hU
    refine ⟨Bc,hBc,?_⟩
    intro p hp a S B ha hS hB hj i k hk
    exact ⟨Hc i p a S B ha (hcrit p hp).1 (hbounds p hp).2 hS hB hj k hk 1 (Or.inl rfl),
      Hc i p a S B ha (hcrit p hp).1 (hbounds p hp).2 hS hB hj k hk (-1) (Or.inr rfl)⟩
  refine ⟨ε,hε,hεδ,N,h,cpos,cneg,hcrit,hsupport,hbcoef,U,hU,B*U^aexp,
    mul_nonneg hB (Real.rpow_nonneg hU.le _),?_⟩
  intro p hp a ha r chord D S hr hc hD hfreq hS hj
  have hh : 0 < h p := (hcrit p hp).1
  have hf : 1 ≤ r*chord := by
    have hU' := (hbounds p hp).2
    have hhigh := (le_max_right (1:ℝ) U).trans hfreq
    rw [hD] at hhigh
    by_contra! hlt
    have hmul := mul_lt_mul_of_pos_right hlt hh
    linarith [show r*(chord*h p) = r*chord*h p by ring]
  have H₀ := H p hp a ha (r*chord) S hf hS hj
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1 := by simp
  have heqp (i : Fin N) := actualNearFrame_distance_polynomial j (e i) (T i) (m i) (b i)
    (ρ i) (A i) (tsupport (χ i)) p a hh hr hc (Or.inl (rfl : (1:ℝ)=1))
  have heqm (i : Fin N) := actualNearFrame_distance_polynomial j (e i) (T i) (m i) (b i)
    (ρ i) (A i) (tsupport (χ i)) p a hh hr hc (Or.inr (rfl : (-1:ℝ)=-1))
  simp only [hdim,Nat.cast_add,Nat.cast_one,← hD] at heqp
  simp only [hdim,Nat.cast_add,Nat.cast_one,← hD] at heqm
  -- the finite frame and word sums are the same; only the frequency convention has changed
  have hR := physical_remainder_scale (h := h p) (f := r*chord) (H := U) (C := B)
    (W := S^(2*(j+1)+(n+1)+3)) (s := aexp) hh (mul_pos hr hc) (hbounds p hp).2
    (by dsimp [aexp]; positivity) hB (by positivity)
  rw [show (r*chord)*h p = r*D by rw [hD]; ring] at hR
  have hhR : B * ((r*chord) ^ (-((n+1:ℝ)/2) - (j+1:ℕ)) * S^(2*(j+1)+(n+1)+3)) ≤
      B*U^aexp * ((r*D)^(-((n+1:ℝ)/2) - (j+1:ℕ)) * S^(2*(j+1)+(n+1)+3)) := by
    simpa only [aexp,neg_add,sub_eq_add_neg,mul_assoc] using hR
  apply le_trans _ hhR
  simpa only [heqp,heqm,cpos,cneg] using H₀


end
end Falconer
