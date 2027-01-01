import Falconer.SmoothPatchRankLocalLaw
import Falconer.SmoothPatchChartFrostman
import Falconer.SmoothPatchLocalPhaseRank

/-! Actual chart Frostman and original product law: the local analytic
rank implication applies to the original ambient subpatch restrictions
and their original metric distance pushforward, not a reweighted
coordinate law. -/
open Set Metric MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace Falconer

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

theorem smoothPatch_original_rank_local_besov {n : ℕ}
    (D : X × Y → ℝ) (hD : Measurable D)
    (u₀ v₀ : EuclideanSpace ℝ (Fin (n+1))) (H : ℝ) (hH : 0 < H)
    (ψ : EuclideanSpace ℝ (Fin (n+1)) → X) (φ : EuclideanSpace ℝ (Fin (n+1)) → Y)
    (hψ : ContDiffOn ℝ 1 ψ (ball u₀ H)) (hφ : ContDiffOn ℝ 1 φ (ball v₀ H))
    (hiψ : InjOn ψ (ball u₀ H)) (hiφ : InjOn φ (ball v₀ H))
    (hf : ContDiffOn ℝ ∞ (fun p => D (ψ p.1,φ p.2)) (ball u₀ H ×ˢ ball v₀ H))
    (hrank : ∀ t : PatchShell, Function.Injective
      (patchBundledMixed (fun p => D (ψ p.1,φ p.2)) u₀ v₀ t.1))
    (hk : 2 ≤ n+1) :
    ∃ e > 0, e < H ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ]
      (ν : Measure Y) [IsFiniteMeasure ν] (s : ℝ),
      0 ≤ s → ((n+1:ℕ):ℝ)*2-1 < 2*s →
      FrostmanBound μ s → FrostmanBound ν s →
      ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      A ⊆ ψ '' closedBall u₀ (e/4) → B ⊆ φ '' closedBall v₀ (e/4) →
      let law := ((μ.prod ν).restrict (A ×ˢ B)).map D
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∃ ρ : ℝ → ℝ, Measurable ρ ∧ Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
          law = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
          ∃ D₀ C : ℝ, 0 ≤ D₀ ∧ 0 ≤ C ∧
            (∀ h : ℝ, (∫ x, |ρ (x+h)-ρ x|) ≤ D₀*|h|^θ) ∧
            (∀ r : ℝ, ‖spatialMeasureFourier law r‖ ≤ C*(1+|r|)^(-θ)) := by
  obtain ⟨e,he,heH,hLaw⟩ := smoothPatch_actual_rank_local_besov
    (fun p => D (ψ p.1,φ p.2)) u₀ v₀ H hH hf hrank hk
  refine ⟨e,he,heH,?_⟩
  intro μ _ ν _ s hs hss hFμ hFν A B hA hB hAs hBs
  let Q := closedBall u₀ (e/4)
  let T := closedBall v₀ (e/4)
  have he4 : e/4 < H := by linarith
  obtain ⟨χ,ψ',hχ,hψ',heψ,hmapψ,hinvψ,_,hspψ,hFrψ⟩ :=
    smoothPatch_compact_smooth_chart_frostman μ s hFμ ψ u₀ (e/4) H he4 hψ
      (hiψ.mono (closedBall_subset_ball he4)) A hAs
  obtain ⟨ζ,φ',hζ,hφ',heφ,hmapφ,hinvφ,_,hspφ,hFrφ⟩ :=
    smoothPatch_compact_smooth_chart_frostman ν s hFν φ v₀ (e/4) H he4 hφ
      (hiφ.mono (closedBall_subset_ball he4)) B hBs
  let α := (μ.restrict A).map χ
  let β := (ν.restrict B).map ζ
  have ha : ∀ᵐ u ∂α, u ∈ Q := by rwa [ae_iff]
  have hb : ∀ᵐ v ∂β, v ∈ T := by rwa [ae_iff]
  obtain ⟨B₁,hB₁,hF₁⟩ := hFrψ
  obtain ⟨B₂,hB₂,hF₂⟩ := hFrφ
  obtain ⟨θ,hθ,hθ',ρ,hρm,hρi,hρp,hρ,D₀,C,hD₀,hC,hmod,hdec⟩ :=
    hLaw α β s B₁ B₂ hs hss hB₁ hB₂ hF₁ hF₂ ha hb
  have hprod : ∀ᵐ p ∂(α.prod β), p ∈ Q ×ˢ T := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)).mpr
    filter_upwards [ha] with u hu
    filter_upwards [hb] with v hv
    exact ⟨hu,hv⟩
  have heq : ((μ.prod ν).restrict (A ×ˢ B)).map D =
      (α.prod β).map (fun p => D (ψ p.1,φ p.2)) := by
    rw [smoothPatch_original_chart_law μ ν A B hA hB ψ' φ' χ ζ hψ' hφ' hχ hζ hinvψ hinvφ D hD]
    apply Measure.map_congr
    filter_upwards [hprod] with p hp
    rw [heψ p.1 hp.1,heφ p.2 hp.2]
  refine ⟨θ,hθ,hθ',ρ,hρm,hρi,hρp,?_,D₀,C,hD₀,hC,hmod,?_⟩
  · exact heq.trans hρ
  · intro r
    rw [heq]
    exact hdec r


/-- The geometric common-kernel condition can be checked on the genuine
scalar radial and pin-tangent rows at the one spatial anchor. -/
theorem smoothPatch_original_scalar_rank_local_besov {n : ℕ}
    (D : X × Y → ℝ) (hD : Measurable D)
    (u₀ v₀ : EuclideanSpace ℝ (Fin (n+1))) (H : ℝ) (hH : 0 < H)
    (ψ : EuclideanSpace ℝ (Fin (n+1)) → X) (φ : EuclideanSpace ℝ (Fin (n+1)) → Y)
    (hψ : ContDiffOn ℝ 1 ψ (ball u₀ H)) (hφ : ContDiffOn ℝ 1 φ (ball v₀ H))
    (hiψ : InjOn ψ (ball u₀ H)) (hiφ : InjOn φ (ball v₀ H))
    (hf : ContDiffOn ℝ ∞ (fun p => D (ψ p.1,φ p.2)) (ball u₀ H ×ˢ ball v₀ H))
    (hrank : ∀ h : EuclideanSpace ℝ (Fin (n+1)),
      fderiv ℝ (fun x => D (ψ x,φ v₀)) u₀ h = 0 →
      (∀ w, fderiv ℝ (fun x => fderiv ℝ (fun y => D (ψ x,φ y)) v₀ w) u₀ h = 0) → h = 0)
    (hk : 2 ≤ n+1) :
    ∃ e > 0, e < H ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ]
      (ν : Measure Y) [IsFiniteMeasure ν] (s : ℝ),
      0 ≤ s → ((n+1:ℕ):ℝ)*2-1 < 2*s →
      FrostmanBound μ s → FrostmanBound ν s →
      ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      A ⊆ ψ '' closedBall u₀ (e/4) → B ⊆ φ '' closedBall v₀ (e/4) →
      let law := ((μ.prod ν).restrict (A ×ˢ B)).map D
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∃ ρ : ℝ → ℝ, Measurable ρ ∧ Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
          law = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
          ∃ D₀ C : ℝ, 0 ≤ D₀ ∧ 0 ≤ C ∧
            (∀ h : ℝ, (∫ x, |ρ (x+h)-ρ x|) ≤ D₀*|h|^θ) ∧
            (∀ r : ℝ, ‖spatialMeasureFourier law r‖ ≤ C*(1+|r|)^(-θ)) := by
  apply smoothPatch_original_rank_local_besov D hD u₀ v₀ H hH ψ φ hψ hφ hiψ hiφ hf _ hk
  intro t
  exact patchBundledMixed_local_rank _ u₀ v₀ H hH hf hrank t.1
    (by have h := t.2.1; linarith)

end Falconer
