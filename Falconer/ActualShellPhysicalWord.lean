import Falconer.ActualShellPairWord
import Falconer.ActualIntrinsicInversePartition
import Falconer.ShellPhysicalRadial

/-! The true physical inverse coefficients at a cell pair split radial
frequency, distance ratio, angular derivatives, and endpoint characters
exactly. The intrinsic identity and endpoint phase relation are the
ones produced by ActualIntrinsicInversePartition. -/
open Set MeasureTheory Metric ChartedSpace
open scoped ContDiff InnerProductSpace BigOperators Manifold Topology
namespace Falconer
noncomputable section

theorem realPhaseExp_freq_mul (r s h : ℝ) :
    realPhaseExp (r*s) h = realPhaseExp r (s*h) := by
  unfold realPhaseExp
  congr 2
  ring

theorem realPhaseExp_neg_conj (r x : ℝ) :
    realPhaseExp r (-x) = star (realPhaseExp r x) := by
  unfold realPhaseExp
  change _ = (starRingEnd ℂ) _
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_neg]

theorem realPhaseExp_sub_endpoints (r x y : ℝ) :
    realPhaseExp r (y-x) = star (realPhaseExp r x) * realPhaseExp r y := by
  rw [sub_eq_add_neg,realPhaseExp_add,realPhaseExp_neg_conj,mul_comm]

section Pair
variable {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace (ShellPairSpace E)]
  [BorelSpace (ShellPairSpace E)]

theorem shellAngularPair_physical_endpoints (p : ShellAngularParameter E V)
    (u v : E) (hsep : shellLocalDiff (shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v)) ≠ 0) :
    let r := shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v)
    let q := shellRescaledFrame r
    q.1 • q.2.1 = p.1.1 • (p.1.2.2.1+p.1.2.1 • u) ∧
    q.1 • (q.2.1+q.2.2.1 • q.2.2.2) =
      p.1.1 • (p.1.2.2.1+p.1.2.1 • (p.1.2.2.2+v)) := by
  dsimp only
  have he : shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v) =
      (p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2,u,v) := shellPairInput_embedding p.1 u v
  refine ⟨?_,?_⟩
  · rw [he]; rfl
  · rw [shellRescaledFrame_endpoint _ hsep,he]
    rfl

theorem shellAngularPair_physical_ratio {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    (Q : M → E → ℝ) (scale : ℝ) (z : M)
    (h : FixedFrameMorseParameter E → ℝ)
    (p : ShellAngularParameter E V) (u v : E)
    (ha : 0<p.1.1) (hb : 0<p.1.2.1)
    (hsep : shellLocalDiff (shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v)) ≠ 0)
    (hh : 0<h (shellRescaledFrame (shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v))))
    (hD : let q := shellRescaledFrame (shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v))
      actualIntrinsicZoomDistance Q scale z q = q.1*|q.2.2.1| * h q) :
    let r := shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v)
    let q := shellRescaledFrame r
    let D := actualIntrinsicZoomDistance Q scale z q
    D = (p.1.1*p.1.2.1)*shellDistanceRatio h r ∧ 0<D := by
  dsimp only at hD ⊢
  have he : shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v) =
      (p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2,u,v) := shellPairInput_embedding p.1 u v
  let r := shellAngularPairInput (p,shellEmbedLeft u+shellEmbedRight v)
  have hs0 : 0 < ‖shellLocalDiff r‖ := norm_pos_iff.mpr hsep
  have he0 : r.1=p.1.1 := congrArg Prod.fst he
  have he1 : r.2.1=p.1.2.1 := congrArg (fun z : RescaledShellInput E => z.2.1) he
  have H : actualIntrinsicZoomDistance Q scale z (shellRescaledFrame r) =
      (p.1.1*p.1.2.1)*shellDistanceRatio h r := by
    change actualIntrinsicZoomDistance Q scale z (shellRescaledFrame r) =
      (p.1.1*p.1.2.1)*shellDistanceRatio h r
    change actualIntrinsicZoomDistance Q scale z (shellRescaledFrame r) =
      r.1*|r.2.1*‖shellLocalDiff r‖| * h (shellRescaledFrame r) at hD
    rw [hD, he0, he1, abs_of_pos (mul_pos hb hs0), shellDistanceRatio]
    ring
  exact ⟨H,H.symm ▸ mul_pos (mul_pos ha hb) (mul_pos hs0 hh)⟩

/-- The derivative-scale coefficient at order t is bounded by one after
extracting the exact physical parent frequency. Word lengths may be
strictly less than 2t. -/
theorem shellParent_radial_word_budget {r S W : ℝ} {t l : ℕ}
    (hr : 0<r) (hS : 0<S) (hW : 1≤W) (hl : l≤2*t)
    (hq : W^2/(r*S)≤1) :
    ‖((((r*S)⁻¹)^t * W^l:ℝ):ℂ)‖ ≤ 1 := by
  have hR : 0<r*S := mul_pos hr hS
  have hW0 : 0≤W := by linarith
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((r*S)⁻¹)^t * W^(2*t) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hW hl) (by positivity)
    _ = (W^2/(r*S))^t := by rw [pow_mul,div_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by positivity) hq

/-- On the genuine compact cell test, the actual physical inverse
weight of one Leibniz term separates exactly into two physical
phase transforms. The angular masks appear only as their normalized
constant-coordinate derivatives; neither is differentiated in x or y. -/
theorem actualShell_pair_physical_endpoint_term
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
          ∫ ξ, separatedCoefficient (F p) ξ *
            (endpointChar ξ (shellEmbedLeft u)*normalizedEndpointWord axis spl.1 f₁ W p.2 *
              star (realPhaseExp freq (Φ (w₀,x)))) *
            (endpointChar ξ (shellEmbedRight v)*normalizedEndpointWord axis spl.2 f₂ W p.2 *
              realPhaseExp freq (Φ (w₀,y))) ∂(separationMeasure : Measure (ShellPairSpace E)) := by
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
  have hI := hsepF p u v hp
  dsimp only at hI
  have hI' :
      ((ratio^(-(t:ℝ)):ℝ):ℂ) *
        ((((Real.sqrt (1+‖p.2‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,p.2)):ℝ):ℂ) * g q =
        ∫ ξ, separatedCoefficient (F p) ξ *
          (endpointChar ξ (shellEmbedLeft u)*endpointChar ξ (shellEmbedRight v)) ∂separationMeasure :=
    hI
  have hword := normalizedEndpointWord_product axis w spl hs f₁ f₂ p.2 hW
  change ((((freq*D)⁻¹)^t:ℝ):ℂ) *
    ((((Real.sqrt (1+‖p.2‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,p.2)):ℝ):ℂ) * g q *
      (directionalWord (fun i _ => axis i) spl.1 f₁ p.2*directionalWord (fun i _ => axis i) spl.2 f₂ p.2) *
      realPhaseExp (freq*(q.1*q.2.2.1)) (zoomInversePhase Ψ q w₀) = _
  rw [hfreq,Complex.ofReal_mul,hword,hphase']
  have hsplit :
      (∫ ξ, separatedCoefficient (F p) ξ *
        (endpointChar ξ (shellEmbedLeft u)*a₁*E₁) *
        (endpointChar ξ (shellEmbedRight v)*a₂*E₂) ∂separationMeasure) =
      (∫ ξ, separatedCoefficient (F p) ξ *
        (endpointChar ξ (shellEmbedLeft u)*endpointChar ξ (shellEmbedRight v)) ∂separationMeasure) *
        (a₁*a₂)*(E₁*E₂) := by
    have heq : ∀ ξ : ShellPairSpace E,
        separatedCoefficient (F p) ξ * (endpointChar ξ (shellEmbedLeft u)*a₁*E₁) *
          (endpointChar ξ (shellEmbedRight v)*a₂*E₂) =
        (separatedCoefficient (F p) ξ *
          (endpointChar ξ (shellEmbedLeft u)*endpointChar ξ (shellEmbedRight v))) *
          ((a₁*a₂)*(E₁*E₂)) := by intro ξ; ring
    simp_rw [heq]
    rw [integral_mul_const]
    ring
  rw [Complex.ofReal_mul]
  change _ = _ * (∫ ξ, separatedCoefficient (F p) ξ *
    (endpointChar ξ (shellEmbedLeft u)*a₁*E₁) *
    (endpointChar ξ (shellEmbedRight v)*a₂*E₂) ∂separationMeasure)
  rw [hsplit,←hI']
  dsimp [a₁,a₂]
  simp only [Complex.ofReal_mul]
  ring

end Pair
end
end Falconer
