import Falconer.SmoothPatchProductSlices
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Fourier.FourierTransform

/-! Euclidean Fourier variables and max-norm coordinates have identical
coordinate values and the same normalized Haar measure, not merely
comparable measures. The Euclidean inner product becomes the actual
coordinate linear form; both norm comparisons are explicit. -/
open Set MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff FourierTransform ENNReal
namespace Falconer

noncomputable abbrev patchEuclidCoords (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  EuclideanSpace.equiv (Fin n) ℝ

@[simp] theorem patchEuclidCoords_apply {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : patchEuclidCoords n x i = x i := rfl

@[simp] theorem patchEuclidCoords_symm_apply {n : ℕ}
    (x : Fin n → ℝ) (i : Fin n) : (patchEuclidCoords n).symm x i = x i := rfl

theorem patchEuclidCoords_measurePreserving (n : ℕ) :
    MeasurePreserving (patchEuclidCoords n) :=
  EuclideanSpace.volume_preserving_measurableEquiv (Fin n)

theorem patchEuclidCoords_symm_measurePreserving (n : ℕ) :
    MeasurePreserving (patchEuclidCoords n).symm :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).symm

theorem patchEuclidCoords_norm_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖patchEuclidCoords n x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  exact PiLp.norm_apply_le x i

theorem patchEuclidCoords_norm_ge {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt n * ‖patchEuclidCoords n x‖ := by
  rw [EuclideanSpace.norm_eq]
  calc
    √(∑ i, ‖x i‖ ^ 2) ≤ √(∑ i : Fin n, ‖patchEuclidCoords n x‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (patchEuclidCoords n x) i) 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]

theorem patchEuclidCoords_symm_norm_le {n : ℕ} (x : Fin n → ℝ) :
    ‖(patchEuclidCoords n).symm x‖ ≤ Real.sqrt n * ‖x‖ := by
  simpa using patchEuclidCoords_norm_ge ((patchEuclidCoords n).symm x)

theorem patchEuclidCoords_symm_norm_ge {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ ≤ ‖(patchEuclidCoords n).symm x‖ := by
  simpa using patchEuclidCoords_norm_le ((patchEuclidCoords n).symm x)

theorem patchEuclidCoords_inner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x,y⟫_ℝ = ∑ i, patchEuclidCoords n x i * patchEuclidCoords n y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem patchEuclidCoords_inner_symm {n : ℕ} (x y : Fin n → ℝ) :
    ⟪(patchEuclidCoords n).symm x, (patchEuclidCoords n).symm y⟫_ℝ =
      ∑ i, x i * y i := by
  simpa using patchEuclidCoords_inner ((patchEuclidCoords n).symm x) ((patchEuclidCoords n).symm y)

theorem patchEuclidCoords_integral {n : ℕ} (f : (Fin n → ℝ) → ℂ) :
    (∫ x : EuclideanSpace ℝ (Fin n), f (patchEuclidCoords n x)) =
      ∫ x, f x := by
  exact (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).integral_comp' f

theorem patchEuclidCoords_integral_symm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    (∫ x : Fin n → ℝ, f ((patchEuclidCoords n).symm x)) =
      ∫ x, f x := by
  exact ((EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).symm).integral_comp' f

theorem patchEuclidCoords_setIntegral_symm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    (∫ x in (patchEuclidCoords n).symm ⁻¹' S, f ((patchEuclidCoords n).symm x)) =
      ∫ x in S, f x := by
  let e := (EuclideanSpace.measurableEquiv (Fin n)).symm
  have he := (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).symm
  change (∫ x in e ⁻¹' S, f (e x)) = ∫ x in S, f x
  rw [← he.map_eq, setIntegral_map_equiv]

theorem patchEuclidCoords_smooth_symm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => f ((patchEuclidCoords n).symm x)) :=
  hf.comp (patchEuclidCoords n).symm.contDiff

theorem patchEuclidCoords_tsupport_symm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    tsupport (fun x => f ((patchEuclidCoords n).symm x)) =
      (patchEuclidCoords n).symm ⁻¹' tsupport f := by
  change closure ((patchEuclidCoords n).symm ⁻¹' Function.support f) =
    (patchEuclidCoords n).symm ⁻¹' closure (Function.support f)
  exact ((patchEuclidCoords n).symm.toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage
    (patchEuclidCoords n).symm.continuous _).symm

/-- The actual mathlib Fourier transform is the coordinate oscillatory
integral, with exactly the factor -2π and normalized Haar measure. -/
theorem patchEuclidCoords_fourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : Fin n → ℝ) :
    (𝓕 f) ((patchEuclidCoords n).symm ξ) =
      ∫ x : Fin n → ℝ, Complex.exp ((↑(-2 * Real.pi * ∑ i, x i * ξ i) : ℂ) * Complex.I) *
        f ((patchEuclidCoords n).symm x) := by
  rw [Real.fourierIntegral_eq']
  rw [← patchEuclidCoords_integral_symm]
  congr 1
  funext x
  rw [patchEuclidCoords_inner_symm]
  rfl

/-- A large Euclidean frequency has a large max coordinate, with the
explicit dimension constant (also valid in dimension zero). -/
theorem patchEuclidCoords_largeFrequency {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : Real.sqrt n * R < ‖ξ‖) : R < ‖patchEuclidCoords n ξ‖ := by
  by_contra! h
  exact (not_lt_of_ge ((patchEuclidCoords_norm_ge ξ).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg n)))) hR

theorem patchEuclidCoords_lintegral_symm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x : Fin n → ℝ, f ((patchEuclidCoords n).symm x)) = ∫⁻ x, f x :=
  (patchEuclidCoords_symm_measurePreserving n).lintegral_comp_emb
    (EuclideanSpace.measurableEquiv (Fin n)).symm.measurableEmbedding f

theorem patchEuclidCoords_lintegral_set_symm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (S : Set (EuclideanSpace ℝ (Fin n))) :
    (∫⁻ x in (patchEuclidCoords n).symm ⁻¹' S, f ((patchEuclidCoords n).symm x)) =
      ∫⁻ x in S, f x := by
  let e := (EuclideanSpace.measurableEquiv (Fin n)).symm
  have he := (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).symm
  change (∫⁻ x in e ⁻¹' S, f (e x)) = ∫⁻ x in S, f x
  exact (he.restrict_preimage_emb e.measurableEmbedding S).lintegral_comp_emb e.measurableEmbedding f

/-- Transfer a Fourier tail integral using the exact change of coordinates
and the explicit tail inclusion. This does not use integrability of the
function on a larger set. -/
theorem patchEuclidCoords_lintegral_tail_le {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (T : ℝ) :
    (∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | Real.sqrt n * T < ‖x‖}, f x) ≤
      ∫⁻ x in {x : Fin n → ℝ | T < ‖x‖}, f ((patchEuclidCoords n).symm x) := by
  rw [← patchEuclidCoords_lintegral_set_symm]
  apply lintegral_mono_set
  intro x hx
  simpa using patchEuclidCoords_largeFrequency ((patchEuclidCoords n).symm x) hx

/-- Join two max-norm coordinate blocks without changing either block's
coordinate values or the normalized product Haar measure. -/
noncomputable def patchJointCoords (m n : ℕ) :
    (Fin (m+n) → ℝ) ≃L[ℝ] ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m+n) => ℝ) finSumFinEquiv).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin m) (Fin n) (fun _ => ℝ))

@[simp] theorem patchJointCoords_fst {m n : ℕ} (x : Fin (m+n) → ℝ) (i : Fin m) :
    (patchJointCoords m n x).1 i = x (Fin.castAdd n i) := rfl

@[simp] theorem patchJointCoords_snd {m n : ℕ} (x : Fin (m+n) → ℝ) (i : Fin n) :
    (patchJointCoords m n x).2 i = x (Fin.natAdd m i) := rfl

theorem patchJointCoords_measurePreserving (m n : ℕ) :
    MeasurePreserving (patchJointCoords m n) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (m+n) => ℝ)
      finSumFinEquiv).symm (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => ℝ) finSumFinEquiv))

theorem patchJointCoords_inner_sum {m n : ℕ} (x y : Fin (m+n) → ℝ) :
    ∑ i, x i * y i =
      (∑ i, (patchJointCoords m n x).1 i * (patchJointCoords m n y).1 i) +
      (∑ i, (patchJointCoords m n x).2 i * (patchJointCoords m n y).2 i) := by
  simp only [patchJointCoords_fst, patchJointCoords_snd]
  exact Fin.sum_univ_add (fun i => x i * y i)

/-- Pair the spatial outputs and the scalar shell parameter in one
max-norm chart, using the genuine last coordinate for the parameter. -/
noncomputable def patchOutputCoords (n : ℕ) :
    (Fin (n+1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  (patchJointCoords n 1).trans
    ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prod
      (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)))

theorem patchOutputCoords_measurePreserving (n : ℕ) :
    MeasurePreserving (patchOutputCoords n) :=
  ((MeasurePreserving.id (volume : Measure (Fin n → ℝ))).prod
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))).comp (patchJointCoords_measurePreserving n 1)

@[simp] theorem patchOutputCoords_fst {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) :
    (patchOutputCoords n x).1 i = x i.castSucc := rfl

@[simp] theorem patchOutputCoords_snd {n : ℕ} (x : Fin (n+1) → ℝ) :
    (patchOutputCoords n x).2 = x (Fin.last n) := rfl

theorem patchOutputCoords_restrict_preserving (n : ℕ)
    (S : Set (Fin n → ℝ)) (T : Set ℝ) :
    MeasurePreserving (patchOutputCoords n)
      ((volume : Measure (Fin (n+1) → ℝ)).restrict ((patchOutputCoords n) ⁻¹' (S ×ˢ T)))
      (((volume : Measure (Fin n → ℝ)).restrict S).prod (volume.restrict T)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (patchOutputCoords_measurePreserving n).restrict_preimage_emb
    (patchOutputCoords n).toHomeomorph.toMeasurableEquiv.measurableEmbedding _

theorem patchOutputCoords_setIntegral {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : (Fin n → ℝ) × ℝ → G) (S : Set (Fin n → ℝ)) (T : Set ℝ) :
    (∫ x in (patchOutputCoords n) ⁻¹' (S ×ˢ T), f (patchOutputCoords n x)) =
      ∫ x, f x ∂(((volume : Measure (Fin n → ℝ)).restrict S).prod (volume.restrict T)) :=
  (patchOutputCoords_restrict_preserving n S T).integral_comp
    (patchOutputCoords n).toHomeomorph.toMeasurableEquiv.measurableEmbedding f

theorem patchOutputCoords_setIntegral_iterated {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : (Fin n → ℝ) × ℝ → G) (S : Set (Fin n → ℝ)) (T : Set ℝ)
    (hf : IntegrableOn f (S ×ˢ T) ((volume : Measure (Fin n → ℝ)).prod volume)) :
    (∫ x in (patchOutputCoords n) ⁻¹' (S ×ˢ T), f (patchOutputCoords n x)) =
      ∫ v in S, ∫ τ in T, f (v,τ) := by
  rw [patchOutputCoords_setIntegral, Measure.prod_restrict, setIntegral_prod]
  exact hf

end Falconer
