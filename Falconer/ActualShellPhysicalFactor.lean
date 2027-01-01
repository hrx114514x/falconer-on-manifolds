import Falconer.ActualShellPhysicalWord

/-! Exact pre-Fourier form of the physical endpoint term. -/
open Set MeasureTheory Metric ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators Manifold Topology
namespace Falconer
noncomputable section
section Pair
variable {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace (ShellPairSpace E)]
  [BorelSpace (ShellPairSpace E)]

/-- On the genuine compact cell test, the actual physical inverse
weight of one Leibniz term separates exactly into two physical
phase transforms. The angular masks appear only as their normalized
constant-coordinate derivatives; neither is differentiated in x or y. -/
theorem actualShell_pair_physical_endpoint_factor
    [HasContDiffBump (ShellAngularParameter E V × ShellPairSpace E)]
    {J : Set (ShellAngularParameter E V × ShellPairSpace E)} (hJ : IsCompact J)
    (hsep : ∀ p∈J, shellLocalDiff (shellAngularPairInput p) ≠ 0)
    {U : Set (FixedFrameMorseParameter E)} (hU : IsOpen U)
    (h : FixedFrameMorseParameter E → ℝ) (hh : ContDiffOn ℝ ∞ h U)
    (hpos : ∀ p∈U, 0<h p)
    (χ : FixedFrameMorseParameter E → ℝ) (hχ : tsupport χ ⊆ U)
    (A : FixedFrameMorseParameter E × V → ℝ) (hA : ContDiff ℝ ∞ A)
    (hAout : ∀ p ∉ tsupport χ, ∀ z, A (p,z)=0)
    (g : FixedFrameMorseParameter E → ℂ) (hg : ContDiff ℝ ∞ g)
    (t : ℕ)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] (Q : M → E → ℝ) (scale : ℝ) (z : M)
    (Ψ : ℝ × (E×E) → ℝ) (e : E) (T : V →ₗᵢ[ℝ] E) :
    ∃ F : ShellAngularParameter E V → ShellPairSpace E → ℂ,
      ContDiff ℝ ∞ (Function.uncurry F) ∧
      (∃ K : Set (ShellAngularParameter E V × ShellPairSpace E), IsCompact K ∧
        ∀ p∉K, F p.1 p.2=0) ∧
      Continuous (fun p : ShellAngularParameter E V × ShellPairSpace E => separatedCoefficient (F p.1) p.2) ∧
      (∀ ξ, ContDiff ℝ ∞ (fun p => separatedCoefficient (F p) ξ)) ∧
      ∀ (p : ShellAngularParameter E V) (u v : E),
        (p,shellEmbedLeft u+shellEmbedRight v)∈J →
        0<p.1.1 → 0<p.1.2.1 →
        let r := shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v)
        let q := shellRescaledFrame r
        let D := actualIntrinsicZoomDistance Q scale z q
        let w₀ := gnomonicChart e T p.2
        q∈tsupport χ →
        D = q.1*|q.2.2.1| * h q →
        ∀ Φ : E×E → ℝ,
        Φ (w₀,q.1 • (q.2.1+q.2.2.1 • q.2.2.2)) - Φ (w₀,q.1 • q.2.1) =
          (q.1*q.2.2.1)*zoomInversePhase Ψ q w₀ →
        ∀ {I : Type} (axis : I → V) (w : List I) (spl : List I×List I),
        spl∈endpointWordSplits w →
        ∀ f₁ f₂ : V → ℂ, ∀ {W freq : ℝ}, 0<W → 0<freq →
        let x := p.1.1 • (p.1.2.2.1+p.1.2.1 • u)
        let y := p.1.1 • (p.1.2.2.1+p.1.2.1 • (p.1.2.2.2+v))
        ((((freq*D)⁻¹)^t:ℝ):ℂ) *
        ((((Real.sqrt (1+‖p.2‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,p.2)):ℝ):ℂ) * g q *
          (directionalWord (fun i _ => axis i) spl.1 f₁ p.2 *
            directionalWord (fun i _ => axis i) spl.2 f₂ p.2) *
          realPhaseExp (freq*(q.1*q.2.2.1)) (zoomInversePhase Ψ q w₀) =
        (((((freq*(p.1.1*p.1.2.1))⁻¹)^t * W^w.length:ℝ):ℂ)) *
          F p (shellEmbedLeft u+shellEmbedRight v) *
            (normalizedEndpointWord axis spl.1 f₁ W p.2 * star (realPhaseExp freq (Φ (w₀,x)))) *
            (normalizedEndpointWord axis spl.2 f₂ W p.2 * realPhaseExp freq (Φ (w₀,y))) := by
  obtain ⟨F,hF,hFc,he,hcon,hsm,hsepF⟩ :=
    actualShell_pair_word_separation hJ hsep hU h hh hpos χ hχ A hA hAout g hg t
  refine ⟨F,hF,hFc,hcon,hsm,?_⟩
  intro p u v hp ha hb
  dsimp only
  intro hactive hD Φ hphase I axis w spl hs f₁ f₂ W freq hW hf
  let r := shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v)
  let q := shellRescaledFrame r
  let D := actualIntrinsicZoomDistance Q scale z q
  let w₀ := gnomonicChart e T p.2
  let x := p.1.1 • (p.1.2.2.1+p.1.2.1 • u)
  let y := p.1.1 • (p.1.2.2.1+p.1.2.1 • (p.1.2.2.2+v))
  let a₁ := normalizedEndpointWord axis spl.1 f₁ W p.2
  let a₂ := normalizedEndpointWord axis spl.2 f₂ W p.2
  let E₁ := star (realPhaseExp freq (Φ (w₀,x)))
  let E₂ := realPhaseExp freq (Φ (w₀,y))
  let ratio := shellDistanceRatio h r
  have hqpos : 0<h q := hpos _ (hχ hactive)
  have hratio : 0<ratio := mul_pos (norm_pos_iff.mpr (hsep _ hp)) hqpos
  have hD' := (shellAngularPair_physical_ratio Q scale z h p u v ha hb (hsep _ hp) hqpos hD).1
  change D=(p.1.1*p.1.2.1)*ratio at hD'
  have hfreq : ((freq*D)⁻¹)^t =
      ((freq*(p.1.1*p.1.2.1))⁻¹)^t*ratio^(-(t:ℝ)) := by
    rw [hD',←mul_assoc,mul_inv,mul_pow,Real.rpow_neg hratio.le,Real.rpow_natCast,inv_pow]
    ring
  have Hend := shellAngularPair_physical_endpoints p u v (hsep _ hp)
  dsimp only at Hend
  rw [Hend.1,Hend.2] at hphase
  have hphase' : realPhaseExp (freq*(q.1*q.2.2.1)) (zoomInversePhase Ψ q w₀) = E₁*E₂ := by
    rw [realPhaseExp_freq_mul,←hphase,realPhaseExp_sub_endpoints]
  have hgeom :
    ratio^(-(t:ℝ)) *
      ((Real.sqrt (1+‖p.2‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,p.2):ℝ) =
      ratio^(-(t:ℝ))*((Real.sqrt (1+‖p.2‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,p.2)) := rfl
  have hF' :
      F p (shellEmbedLeft u+shellEmbedRight v) =
      ((ratio^(-(t:ℝ)):ℝ):ℂ) *
        ((((Real.sqrt (1+‖p.2‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,p.2)):ℝ):ℂ) * g q :=
    he _ hp
  have hword := normalizedEndpointWord_product axis w spl hs f₁ f₂ p.2 hW
  change ((((freq*D)⁻¹)^t:ℝ):ℂ) *
    ((((Real.sqrt (1+‖p.2‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,p.2)):ℝ):ℂ) * g q *
      (directionalWord (fun i _ => axis i) spl.1 f₁ p.2*directionalWord (fun i _ => axis i) spl.2 f₂ p.2) *
      realPhaseExp (freq*(q.1*q.2.2.1)) (zoomInversePhase Ψ q w₀) = _
  rw [hfreq,Complex.ofReal_mul,hword,hphase',hF']
  change _ = _ * _ * (a₁*E₁)*(a₂*E₂)
  dsimp [a₁,a₂]
  simp only [Complex.ofReal_mul]
  ring

end Pair
end
end Falconer
