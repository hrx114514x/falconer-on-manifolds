import Falconer.SmoothPatchEuclidCoords
import Falconer.SmoothPatchSlicePhase

/-! The normalized output Haar measure on Euclidean spatial coordinates
and the scalar shell parameter is exactly the rectangular sup-coordinate
measure used in the oscillatory kernel proof. -/
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
namespace Falconer

noncomputable def patchEuclideanOutput (n : ℕ) :
    (Fin (n+1) → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (patchOutputCoords n).trans ((patchEuclidCoords n).symm.prod (ContinuousLinearEquiv.refl ℝ ℝ))

theorem patchEuclideanOutput_measurePreserving (n : ℕ) :
    MeasurePreserving (patchEuclideanOutput n) :=
  ((patchEuclidCoords_symm_measurePreserving n).prod (MeasurePreserving.id (volume : Measure ℝ))).comp
    (patchOutputCoords_measurePreserving n)

@[simp] theorem patchEuclideanOutput_fst {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) :
    (patchEuclideanOutput n x).1 i = x i.castSucc := rfl

@[simp] theorem patchEuclideanOutput_snd {n : ℕ} (x : Fin (n+1) → ℝ) :
    (patchEuclideanOutput n x).2 = x (Fin.last n) := rfl

def patchEuclideanSpatialBox {n : ℕ} (l b : Fin (n+1) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ i : Fin n, v i ∈ Ioc (l i.castSucc) (b i.castSucc)}

theorem patchEuclideanOutput_box_preimage {n : ℕ} (l b : Fin (n+1) → ℝ) :
    patchEuclideanOutput n ⁻¹'
      (patchEuclideanSpatialBox l b ×ˢ Ioc (l (Fin.last n)) (b (Fin.last n))) =
      patchSliceBox (fun i => Ioc (l i) (b i)) := by
  ext x
  simp only [mem_preimage, mem_prod, patchEuclideanSpatialBox, mem_setOf_eq,
    patchEuclideanOutput_fst, patchEuclideanOutput_snd, patchSliceBox, Set.mem_pi, mem_univ, true_implies]
  constructor
  · intro hx j
    cases j using Fin.lastCases
    · exact hx.2
    · exact hx.1 _
  · intro hx
    exact ⟨fun i => hx i.castSucc, hx (Fin.last n)⟩

theorem patchEuclideanOutput_restrict_preserving {n : ℕ} (l b : Fin (n+1) → ℝ) :
    MeasurePreserving (patchEuclideanOutput n)
      ((volume : Measure (Fin (n+1) → ℝ)).restrict (patchSliceBox (fun i => Ioc (l i) (b i))))
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (patchEuclideanSpatialBox l b)).prod
        (volume.restrict (Ioc (l (Fin.last n)) (b (Fin.last n))))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← patchEuclideanOutput_box_preimage]
  exact (patchEuclideanOutput_measurePreserving n).restrict_preimage_emb
    (patchEuclideanOutput n).toHomeomorph.toMeasurableEquiv.measurableEmbedding _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

noncomputable def patchOutputPullback {n : ℕ} {F : Type*}
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) × E → F) :
    (Fin (n+1) → ℝ) × E → F :=
  fun q => g (patchEuclideanOutput n q.1,q.2)

theorem patchOutputPullback_smooth {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) × E → F) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (patchOutputPullback g) :=
  hg.comp (((patchEuclideanOutput n).contDiff.comp contDiff_fst).prodMk contDiff_snd)

theorem patchOutputPullback_smoothOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) × E → F)
    (U : Set ((EuclideanSpace ℝ (Fin n) × ℝ) × E)) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (patchOutputPullback g)
      ((fun q : (Fin (n+1) → ℝ) × E => (patchEuclideanOutput n q.1,q.2)) ⁻¹' U) :=
  hg.comp (((patchEuclideanOutput n).contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hx => hx)

theorem patchOutput_kernel_identity {n : ℕ}
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ)
    (a : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℂ)
    (l b : Fin (n+1) → ℝ) (r : ℝ) (u v : E) :
    smoothPatchAdjointKernel
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (patchEuclideanSpatialBox l b)).prod
        (volume.restrict (Ioc (l (Fin.last n)) (b (Fin.last n)))))
      (smoothPatchOscillatoryAmplitude r φ a) (u,v) =
    smoothPatchAdjointKernel
      ((volume : Measure (Fin (n+1) → ℝ)).restrict (patchSliceBox (fun i => Ioc (l i) (b i))))
      (smoothPatchOscillatoryAmplitude r (patchOutputPullback φ) (patchOutputPullback a)) (u,v) := by
  unfold smoothPatchAdjointKernel
  symm
  exact (patchEuclideanOutput_restrict_preserving l b).integral_comp
    (patchEuclideanOutput n).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun w : EuclideanSpace ℝ (Fin n) × ℝ =>
      smoothPatchOscillatoryAmplitude r φ a (w,u) * conj (smoothPatchOscillatoryAmplitude r φ a (w,v)))

/-- The genuine polynomial bound on the actual Euclidean output product
measure. Inputs retain their original norm (for example Euclidean norm)
throughout, so the bound directly serves the radial Schur estimate. -/
theorem patchOutput_oscillatoryAdjoint_bound {n : ℕ}
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ)
    (a : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℂ)
    (p₀ : Fin (n+1) → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ (patchOutputPullback φ) (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient (patchOutputPullback φ)) (p₀,u₀)))
    (ha : ContDiff ℝ ∞ a) (J : ℕ) :
    ∃ δ > (0:ℝ), δ < R ∧
      ∀ l b : Fin (n+1) → ℝ, l ≤ b → Icc l b ⊆ ball p₀ δ →
      ∃ C ≥ (0:ℝ),
        ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ,
        (∀ i, tsupport (fun p => patchOutputPullback a (p,u)) ⊆ {p | p i ∈ Ioo (l i) (b i)}) →
        ∀ r : ℝ,
          ‖smoothPatchAdjointKernel
            (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (patchEuclideanSpatialBox l b)).prod
              (volume.restrict (Ioc (l (Fin.last n)) (b (Fin.last n)))))
            (smoothPatchOscillatoryAmplitude r φ a) (u,v)‖ ≤ C / (1 + |r| * ‖v-u‖)^J := by
  obtain ⟨δ,hδ,hδR,h⟩ := patchSlice_oscillatoryAdjoint_bound
    (patchOutputPullback φ) (patchOutputPullback a) p₀ u₀ R hR hφ hinj
      (patchOutputPullback_smooth a ha) J
  refine ⟨δ,hδ,hδR,?_⟩
  intro l b hl hbox
  obtain ⟨C,hC,hbnd⟩ := h l b hl hbox
  refine ⟨C,hC,?_⟩
  intro u hu v hv hsup r
  rw [patchOutput_kernel_identity]
  exact hbnd u hu v hv hsup r

end Falconer

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of genuine output covectors on the coordinate basis
transported by the same output equivalence. -/
noncomputable def patchOutputCovectorCoords (n : ℕ) :
    (((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ)) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ
    (patchEuclideanOutput n (Pi.single i 1)))

theorem patchOutputCovectorCoords_injective (n : ℕ) :
    Function.Injective (patchOutputCovectorCoords n) := by
  classical
  intro L M he
  apply ContinuousLinearMap.ext
  intro w
  let x := (patchEuclideanOutput n).symm w
  have hx : x = ∑ i : Fin (n+1), x i • (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hw : w = ∑ i : Fin (n+1), x i • patchEuclideanOutput n (Pi.single i 1) := by
    conv_lhs => rw [← (patchEuclideanOutput n).apply_symm_apply w, ← show x = (patchEuclideanOutput n).symm w from rfl, hx]
    simp only [map_sum, map_smul]
  have hval (i : Fin (n+1)) : L (patchEuclideanOutput n (Pi.single i 1)) =
      M (patchEuclideanOutput n (Pi.single i 1)) := congrFun he i
  rw [hw]
  simp only [map_sum, map_smul,hval]

/-- The true output gradient of the pulled-back phase is the coordinate
evaluation of the original output differential, by the chain rule. -/
theorem patchOutput_gradient_transport {n : ℕ}
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ)
    (p : Fin (n+1) → ℝ) (u : E)
    (hφ : DifferentiableAt ℝ φ (patchEuclideanOutput n p,u)) :
    smoothPatchOutputGradient (patchOutputPullback φ) (p,u) =
      patchOutputCovectorCoords n
        (fderiv ℝ (fun w => φ (w,u)) (patchEuclideanOutput n p)) := by
  have h₁ : HasFDerivAt (patchOutputPullback φ)
      ((fderiv ℝ φ (patchEuclideanOutput n p,u)).comp
        (((patchEuclideanOutput n).toContinuousLinearMap).prodMap (ContinuousLinearMap.id ℝ E))) (p,u) :=
    hφ.hasFDerivAt.comp (p,u) (((patchEuclideanOutput n).toContinuousLinearMap).prodMap
      (ContinuousLinearMap.id ℝ E)).hasFDerivAt
  have h₂ : HasFDerivAt (fun w => φ (w,u))
      ((fderiv ℝ φ (patchEuclideanOutput n p,u)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n) × ℝ) E)) (patchEuclideanOutput n p) := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (patchEuclideanOutput n p)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) u (patchEuclideanOutput n p))
    exact hφ.hasFDerivAt.comp (patchEuclideanOutput n p) h
  funext i
  simp only [smoothPatchOutputGradient, h₁.fderiv, patchOutputCovectorCoords, h₂.fderiv]
  rfl

/-- Actual bundled mixed rank is invariant under transport to the
coordinate gradient used by the frozen-minor oscillatory estimate. -/
theorem patchOutput_mixed_rank {n : ℕ}
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ)
    (p : Fin (n+1) → ℝ) (u : E)
    (hφ : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ φ (patchEuclideanOutput n p,v))
    (hG : DifferentiableAt ℝ (fun v => fderiv ℝ (fun w => φ (w,v)) (patchEuclideanOutput n p)) u)
    (hgrad : DifferentiableAt ℝ (smoothPatchOutputGradient (patchOutputPullback φ)) (p,u))
    (hrank : Function.Injective
      (fderiv ℝ (fun v => fderiv ℝ (fun w => φ (w,v)) (patchEuclideanOutput n p)) u)) :
    Function.Injective (smoothPatchMixed (smoothPatchOutputGradient (patchOutputPullback φ)) (p,u)) := by
  have hd := (patchOutputCovectorCoords n).hasFDerivAt.comp u hG.hasFDerivAt
  have he : (fun v => patchOutputCovectorCoords n
      (fderiv ℝ (fun w => φ (w,v)) (patchEuclideanOutput n p))) =ᶠ[𝓝 u]
      (fun v => smoothPatchOutputGradient (patchOutputPullback φ) (p,v)) := by
    filter_upwards [hφ] with v hv
    exact (patchOutput_gradient_transport φ p v hv).symm
  have h1 := (hd.congr_of_eventuallyEq he.symm).fderiv
  have h2 := (smoothPatch_frozen_partial hgrad).fderiv
  rw [smoothPatchMixed, ← h2, h1]
  exact (patchOutputCovectorCoords_injective n).comp hrank

end Falconer

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Support is transported exactly, also for a fixed input slice. -/
theorem patchOutputPullback_tsupport {n : ℕ}
    (a : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℂ) (u : E) :
    tsupport (fun p => patchOutputPullback a (p,u)) =
      patchEuclideanOutput n ⁻¹' tsupport (fun w => a (w,u)) := by
  change closure (patchEuclideanOutput n ⁻¹' Function.support (fun w => a (w,u))) =
    patchEuclideanOutput n ⁻¹' closure (Function.support (fun w => a (w,u)))
  exact ((patchEuclideanOutput n).toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage
    (patchEuclideanOutput n).continuous _).symm

/-- Compactly supported Euclidean spatial cutoffs and scalar shell cutoffs
supply every coordinate support condition of the rectangular kernel. -/
theorem patchOutputPullback_support_strips {n : ℕ}
    (a : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℂ) (u : E)
    (l b : Fin (n+1) → ℝ)
    (hs : tsupport (fun w => a (w,u)) ⊆
        {w | (∀ i : Fin n, w.1 i ∈ Ioo (l i.castSucc) (b i.castSucc)) ∧
          w.2 ∈ Ioo (l (Fin.last n)) (b (Fin.last n))}) :
    ∀ i, tsupport (fun p => patchOutputPullback a (p,u)) ⊆ {p | p i ∈ Ioo (l i) (b i)} := by
  intro i p hp
  rw [patchOutputPullback_tsupport] at hp
  have h := hs hp
  cases i using Fin.lastCases
  · simpa using h.2
  · simpa using h.1 _

/-- Conversion to the precise real exponent and distance convention of
the radial operator estimate. -/
theorem patchOutput_kernel_exponent {C R : ℝ} (hR : 0 ≤ R)
    (u v : E) (J : ℕ) :
    C / (1 + |R| * ‖v-u‖)^J = C * (1 + R * dist u v)^(-(J:ℝ)) := by
  rw [abs_of_nonneg hR, dist_comm u v, dist_eq_norm, Real.rpow_neg (by positivity),
    Real.rpow_natCast, div_eq_mul_inv]

end Falconer
