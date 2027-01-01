import Falconer.ActualShellFrameIdentity

open Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace BigOperators Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (ShellAngularParameter E V × ShellPairSpace E)]

/-- A genuine compact cell produces the actual frame integral kernel;
the distance-ratio and phase identities are exactly the intrinsic
normalized zoom identities. No separated representation is assumed. -/
theorem actualShell_frame_kernel
    {J : Set (ShellAngularParameter E V × ShellPairSpace E)} (hJ : IsCompact J)
    (hsep : ∀ p∈J, shellLocalDiff (shellAngularPairInput p) ≠ 0)
    {U : Set (FixedFrameMorseParameter E)} (hU : IsOpen U)
    (h : FixedFrameMorseParameter E→ℝ) (hh : ContDiffOn ℝ ∞ h U)
    (hpos : ∀ p∈U, 0<h p)
    (χ : FixedFrameMorseParameter E→ℝ) (hχ : tsupport χ ⊆ U)
    (A : FixedFrameMorseParameter E×V→ℝ) (hA : ContDiff ℝ ∞ A)
    (hAout : ∀ p∉tsupport χ, ∀ z, A (p,z)=0)
    (S : ℕ→Finset (ZoomInverseWord V))
    (g : ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (hg : ∀ t w, ContDiff ℝ ∞ (g t w))
    (Ψ : ℝ×(E×E)→ℝ) (e : E) (T : V→ₗᵢ[ℝ] E)
    (M : ℝ) (hsupport : ∀ q z, M<‖z‖ → A (q,z)=0) :
    ∃ F : ℕ→ZoomInverseWord V→ShellAngularParameter E V→ShellPairSpace E→ℂ,
      (∀ t w, ContDiff ℝ ∞ (Function.uncurry (F t w))) ∧
      (∀ t w, ∃ K : Set (ShellAngularParameter E V × ShellPairSpace E), IsCompact K ∧ ∀ p∉K, F t w p.1 p.2=0) ∧
      (∀ t w, Continuous (fun p : ShellAngularParameter E V × ShellPairSpace E => separatedCoefficient (F t w p.1) p.2)) ∧
      ∀ (p : ℝ×ℝ×E×E) (u v : E),
        (∀ θ∈closedBall (0:V) M, ((p,θ),shellEmbedLeft u+shellEmbedRight v)∈J) →
        let q := shellRescaledFrame (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))
        ∀ (D freq W : ℝ), 0<W →
        (q ∈ tsupport χ → D = (p.1*p.2.1)*shellDistanceRatio h (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))) →
        ∀ (a₁ a₂ : E→ℂ),
        ContDiff ℝ ∞ (fun z => a₁ (gnomonicChart e T z)) →
        ContDiff ℝ ∞ (fun z => a₂ (gnomonicChart e T z)) →
        ∀ (phase₁ phase₂ : V→ℂ),
        (∀ z∈closedBall (0:V) M, q∈tsupport χ →
          realPhaseExp (freq*(q.1*q.2.2.1)) (zoomInversePhase Ψ q (gnomonicChart e T z)) = phase₁ z*phase₂ z) →
        ∀ t,
        let axis := fun i => stdOrthonormalBasis ℝ V i
        (((freq*D)⁻¹:ℝ):ℂ)^t * zoomInverseFixedIntegral Ψ e T A S g q (fun x => a₁ x*a₂ x) (freq*(q.1*q.2.2.1)) t =
        ∫ z in closedBall (0:V) M, ∑ w∈S t,
          ((endpointWordSplits w.toList).map (fun l =>
            (((((freq*(p.1*p.2.1))⁻¹)^t*W^w.length:ℝ):ℂ)) *
            F t w (p,z) (shellEmbedLeft u+shellEmbedRight v) *
            (normalizedEndpointWord axis l.1 (fun θ => a₁ (gnomonicChart e T θ)) W z*phase₁ z) *
            (normalizedEndpointWord axis l.2 (fun θ => a₂ (gnomonicChart e T θ)) W z*phase₂ z))).sum := by
  have H (t : ℕ) (w : ZoomInverseWord V) := actualShell_pair_word_separation hJ hsep hU h hh hpos χ hχ A hA hAout (g t w) (hg t w) t
  choose F hF hFc he hcon hsm hsepF using H
  refine ⟨F,hF,hFc,hcon,?_⟩
  intro p u v hp
  dsimp only
  intro D freq W hW hD a₁ a₂ ha₁ ha₂ phase₁ phase₂ hphase t
  let q := shellRescaledFrame (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))
  let P := p.1*p.2.1
  apply actualShell_inverse_frame_identity Ψ e T A S g q a₁ a₂ ha₁ ha₂ freq
    (freq*(q.1*q.2.2.1)) D P W M t hW (hsupport q) (fun w z => F t w (p,z) (shellEmbedLeft u+shellEmbedRight v)) phase₁ phase₂
  · intro z hz hAz
    exact hphase z hz (by by_contra hn; exact hAz (hAout q hn z))
  · intro w hw z hz
    have heq := he t w ((p,z),shellEmbedLeft u+shellEmbedRight v) (hp z hz)
    change F t w (p,z) (shellEmbedLeft u+shellEmbedRight v) =
      ((shellDistanceRatio h (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))^(-(t:ℝ)):ℝ):ℂ) *
      ((((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ E)*A (q,z):ℝ):ℂ)*g t w q at heq
    rw [heq]
    by_cases hactive : q∈tsupport χ
    · have hratio : 0<shellDistanceRatio h (shellPairInput p (shellEmbedLeft u+shellEmbedRight v)) :=
        mul_pos (norm_pos_iff.mpr (hsep _ (hp z hz))) (hpos q (hχ hactive))
      have hcast : ((freq*D)⁻¹)^t = ((freq*P)⁻¹)^t*shellDistanceRatio h (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))^(-(t:ℝ)) := by
        rw [hD hactive,←mul_assoc,mul_inv,mul_pow,Real.rpow_neg hratio.le,Real.rpow_natCast,inv_pow]
        rw [inv_pow]
      rw [hcast,Complex.ofReal_mul]
      ring
    · simp [hAout q hactive z]
  · intro w hw z hz hAz
    rw [he t w _ (hp z hz)]
    simp [shellAngularPairInput,hAz,q]

end
end Falconer
