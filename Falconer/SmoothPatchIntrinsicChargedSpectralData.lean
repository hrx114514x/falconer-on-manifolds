import Falconer.SmoothPatchIntrinsicChargedSpectralGeometry
import Falconer.SmoothPatchFiniteAvailability
import Falconer.SmoothPatchMetricEuclideanTransfer
import Falconer.SmoothPatchTransverseSpectralData

namespace Falconer
open Set Metric MeasureTheory Filter ChartedSpace
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace Manifold
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_charged_split_spectral_data
    {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    {G : E → E →L[ℝ] E} {U : Set E} {Q : M → E → ℝ} (z : M)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : (0:E) ∈ U)
    (hchart : U ⊆ (chartAt E z).target)
    (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsy : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (hpull : ∀ u ∈ U, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (distLaw : E × E → ℝ) (hLaw : Measurable distLaw)
    (hIntrinsic : ∀ p : E × E, p.1 ∈ U → p.2 ∈ U →
      distLaw p = sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm p.2)
          ((chartAt E z).symm p.1) => scale * P.length) '' univ)) :

    ∃ δ > 0, ∃ Log : E × E → E, ∃ V : Set (E × E),
      IsOpen V ∧ Measurable (smoothPatchBorelDirection G Log V) ∧
      (∀ p ∈ ball (0:E × E) δ, distLaw p = coordinateMetricSpeed G p.2 (Log (p.2,p.1))) ∧
      (∀ {n : ℕ}
      (ψ φ : EuclideanSpace ℝ (Fin (n+1)) → E)
      (P Q : Set (EuclideanSpace ℝ (Fin (n+1))))
      (hP : IsOpen P) (hQ : IsOpen Q)
      (hψ : ContDiffOn ℝ ∞ ψ P) (hφ : ContDiffOn ℝ ∞ φ Q)
      (hiψ : InjOn ψ P) (hiφ : InjOn φ Q)
      (hcψ : ∀ u ∈ P, Function.Injective (fderiv ℝ ψ u))
      (hcφ : ∀ v ∈ Q, Function.Injective (fderiv ℝ φ v))
      (K L : Set (EuclideanSpace ℝ (Fin (n+1))))
      (hK : IsCompact K) (hL : IsCompact L)
      (hKP : K ⊆ P) (hLQ : L ⊆ Q)
      (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (s : ℝ≥0) (hss : ((n+1:ℕ):ℝ)*2-1 < 2*(s:ℝ))
      (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
      (hk : 2 ≤ n+1),
    let A := {p ∈ K ×ˢ L | (ψ p.1,φ p.2) ∈ ball (0:E × E) δ ∧ ψ p.1 ≠ φ p.2 ∧
      Log (φ p.2,ψ p.1) ∈ LinearMap.range (fderiv ℝ φ p.2).toLinearMap}
    (((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))).restrict
      ((fun p => (ψ p.1,φ p.2)) '' A)).map distLaw ≪ volume) ∧
      ∀ {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → E) (x₀ : E)
        (u₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R),
      ContDiffOn ℝ ∞ ψ (ball u₀ R) → Function.Injective (fderiv ℝ ψ u₀) →
      x₀ ∈ ball (0:E) δ → ψ u₀ ∈ ball (0:E) δ → x₀ ≠ ψ u₀ →
      Log (ψ u₀,x₀) ∉ LinearMap.range (fderiv ℝ ψ u₀).toLinearMap →
      ∃ a > 0, a < R ∧
        let A := closedBall x₀ a
        let B := ψ '' closedBall u₀ a
        IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
        (∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ V ∧ (y,x) ∈ V) ∧
        ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
          μ Aᶜ = 0 → ν Bᶜ = 0 → ∀ s S : ℝ, 0 ≤ S → S < s →
          FrostmanBound μ s → FrostmanBound ν s → ∀ σ n : ℝ, 0 < σ → 0 ≤ n →
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    ∃ e > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ Gs : ℕ → Set (E × E),
    ∃ α : Measure ℝ, ∃ hαf : IsFiniteMeasure α,
    ∃ β : ℕ → Measure ℝ, ∃ hβf : ∀ N, IsFiniteMeasure (β N),
      let w := fun p : E × E => ENNReal.ofReal ((distLaw p)^(-n/2))
      α = (((μ.prod ν).restrict (A ×ˢ B)).withDensity w).map distLaw ∧
      0 < α univ ∧ (∀ᵐ y ∂α, y ∈ Icc a b) ∧
      ∀ N, MeasurableSet (Gs N) ∧ Gs N ⊆ A ×ˢ B ∧
        radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log)
          (radialLogDirection Log)) (Gs N) S σ N ∧
        β N = (((μ.prod ν).restrict (Gs N)).withDensity w).map distLaw ∧
        (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ ≤
          ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) := by
  obtain ⟨δ,hδ,C,hC,Log,V,hV,hπ,hLawEq,hTang,hGeom⟩ :=
    exists_intrinsic_charged_split_spectral_geometry z hs hU h0 hchart hG hp hsy hpull distLaw hLaw hIntrinsic
  refine ⟨δ,hδ,Log,V,hV,hπ,hLawEq,hTang,?_⟩
  intro n ψ x₀ u₀ R hR hψ hCψ hx hy hsep htrans
  obtain ⟨a,ha,haR,L,hL,hA,hB,hdisj,hDcont,hDpos,hpair,⟨m,hm,M,hM,hcmp⟩,hInv,hcap⟩ :=
    hGeom ψ x₀ u₀ R hR hψ hCψ hx hy hsep htrans
  refine ⟨a,ha,haR,hA,hB,hdisj,(fun x hx y hy => ⟨(hpair x hx y hy).1,(hpair x hx y hy).2.1⟩),?_⟩
  intro μ ν _ _ hμ hν s S hS hSs hFμ hFν σ n hσ hn
  apply smoothPatch_transverse_spectral_data μ ν _ _ hA hB hμ hν distLaw hLaw hDcont hDpos
    (radialLogDirection Log) S σ n hσ hn
  let t := (S+s)/2
  have hSt : S < t := by dsimp [t]; linarith
  have hts : t < s := by dsimp [t]; linarith
  obtain ⟨Kx,hKx,hFx⟩ := hFμ
  obtain ⟨Ky,hKy,hFy⟩ := hFν
  apply smoothPatch_actual_euclidean_available G Log V μ ν _ _ S m M hS hm hM hcmp hpair
  apply smoothPatch_actual_metric_available G Log V μ ν _ _ hA.measurableSet hB.measurableSet hμ hν
    (fun x hx y hy => (hpair x hx y hy).1) (fun x hx y hy => (hpair x hx y hy).2.1)
    hdisj hπ s t S (max 1 Kx) Ky L C hS hSt hts
    (zero_le_one.trans (le_max_left _ _)) hKy hL hC _ hFy hInv hcap
  apply smoothPatch_lower_exponent μ s t (max 1 Kx) (hS.trans hSt.le) hts.le (le_max_left _ _)
  intro x r hr hr1
  exact (hFx x r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end Falconer
