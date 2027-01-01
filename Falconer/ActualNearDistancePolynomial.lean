import Falconer.ActualNearWholeExpansion
import Falconer.ActualPhysicalFrequency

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

noncomputable def actualNearDistanceCoefficient
    (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (ρ : ℝ) (A : P × V → ℝ) (K : Set P)
    (p : P) (a : E → ℂ) (h s : ℝ) (j : ℕ) : ℂ := by
  classical
  let F := actualNearWeightedFiber e T m b ρ A p a s
  let basis := stdOrthonormalBasis ℝ V
  let n := Module.finrank ℝ V
  let C := ((Real.pi : ℂ) / (((s /2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ)
  exact if p ∈ K then (((h ^ ((n:ℝ)/2+j) : ℝ):ℂ) *
      (C * ((-Complex.I / (2 * (s:ℂ))) ^ j *
        ((j ! : ℂ)⁻¹ *
          ∑ σ : Fin j → Fin n, gaussianDirectionWord F (j+j) (repeatedBasisDirections basis σ) 0)))) else 0

theorem actualNearFrame_distance_polynomial
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (ρ : ℝ) (A : P × V → ℝ) (K : Set P)
    (p : P) (a : E → ℂ) {h r chord s : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hchord : 0 < chord) (hs : s = 1 ∨ s = -1) :
    actualNearFrameApprox j e T m b ρ A K p a h (r*chord) s =
      realPhaseExp (r*(chord*h)) s *
        ∑ k ∈ Finset.range (j+1), (( (r*(chord*h)) ^ (-((Module.finrank ℝ V:ℝ)/2+k)) : ℝ) : ℂ) *
          actualNearDistanceCoefficient e T m b ρ A K p a h s k := by
  classical
  by_cases hp : p ∈ K
  · simp only [actualNearFrameApprox,actualNearDistanceCoefficient,if_pos hp]
    let F := actualNearWeightedFiber e T m b ρ A p a s
    let basis := stdOrthonormalBasis ℝ V
    let n := Module.finrank ℝ V
    let word (k : ℕ) : ℂ := (k ! : ℂ)⁻¹ *
      ∑ σ : Fin k → Fin n, gaussianDirectionWord F (k+k) (repeatedBasisDirections basis σ) 0
    unfold actualNearWordApprox
    have H := physical_gaussian_distance_polynomial hr hchord hh s hs n (j+1) word
    dsimp only at H
    rw [← H]
    have he : ((n : ℂ)/2) = (((n:ℝ)/2:ℝ):ℂ) := by simp [Complex.ofReal_div]
    simp only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [word,basis,F,n]
    ring
  · simp [actualNearFrameApprox,actualNearDistanceCoefficient,hp]

variable [CompleteSpace E] [HasContDiffBump E]
    [HasContDiffBump (FixedFrameMorseParameter E)] [MeasurableSpace E] [BorelSpace E]

/-- Uniform finite actual two-sign expansion in physical distance
frequency on the separated region where D=chord*h. The equality of
this D with intrinsic distance is a geometric calibration, rather
than an approximation. Coefficients are independent of r and chord. -/
theorem actual_zoom_distance_frequency_expansion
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
  obtain ⟨ε,hε,hεδ,N,χ,e,T,b,m,ρ,A,h,hcrit,⟨l,hl,U,hU,hbounds⟩,hχ,hχsum,hcommon,B,hB,H⟩ :=
    actual_zoom_full_sphere_expansion n j hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit
  let cpos (i : Fin N) (p : FixedFrameMorseParameter E) (a : E → ℂ) (k : ℕ) :=
    actualNearDistanceCoefficient (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i)) p a (h p) 1 k
  let cneg (i : Fin N) (p : FixedFrameMorseParameter E) (a : E → ℂ) (k : ℕ) :=
    actualNearDistanceCoefficient (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i)) p a (h p) (-1) k
  let aexp : ℝ := (n+1:ℝ)/2+(j+1:ℕ)
  refine ⟨ε,hε,hεδ,N,h,cpos,cneg,hcrit,U,hU,B*U^aexp,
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
