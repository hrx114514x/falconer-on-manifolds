import Falconer.ActualGraphFourAngleOuter
import Falconer.ActualGraphAngularCenter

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
theorem actualGraphFourTransforms_angular_second_center {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (q : E) (hq : ‖q‖ = 1) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E)
    (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
    (hTr : ∀ v : E, ⟪v,q⟫_ℝ = 0 → ∃ a : RemoteAxisSpace n, T a = v)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
    (B : OrthonormalBasis ι ℝ (RemoteAxisSpace n))
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w : E, ‖w‖=1 → ∀ x∈S, (e,(w,x))∈U)
    (hinv : ∀ e p w z, (e,(p,z))∈U → (e,(w,z))∈U →
      radialNormalize p=radialNormalize w → ψ (e,(p,z))=ψ (e,(w,z)))
    (J : ℕ) :
    ∃ M ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ e∈I, ∀ x₀ y₀ : S, ∀ {τ s d δ W R : ℝ},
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
  obtain ⟨M,hM,C,hC,HC⟩ := actualGraphAngularPair_center_failure hU hψ q hq T hT hTr hd B hI hS hcI hcS hdom hinv J
  refine ⟨M,hM,C,hC,?_⟩
  intro e he x₀ y₀ τ s d δ W R hτ hs hd' hδ hδ1 hW hR hfail hdiam hbudget
    α₁ μ₁ μ₂ ν₁ ν₂ iα iα₁ iμ₁ iμ₂ iν₁ iν₂ β₂ β₁ b₂ c₂ b₁ c₁ hβ₂ hβ₁ hb₂ hc₂ hb₁ hc₁
    hβ₂B hβ₁B hb₂B hc₂B hb₁B hc₁B hS' hAll
  apply actualGraphFourTransforms_angular_second_of_pair_decay hU hψ e R
    (fun a ha x hx => hdom e he a (by simpa [mem_sphere,dist_zero_right] using ha) x hx)
    α₁ ((volume : Measure E).toSphere) μ₁ μ₂ ν₁ ν₂
    β₁ (fun q => β₂ q) b₁ (fun q => b₂ q) c₁ (fun q => c₂ q)
    hβ₁ (hβ₂.continuous.measurable.comp measurable_subtype_coe) hb₁ hb₂ hc₁ hc₂
    hβ₁B hβ₂B hb₁B hb₂B hc₁B hc₂B (by positivity)
  filter_upwards [hAll] with x hx
  exact HC e he x₀ y₀ hτ hs hd' hδ hδ1 hW hR hfail hdiam hbudget β₂ b₂ c₂ hβ₂ hS'
    x.1.2 x.2.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2

end
end Falconer
