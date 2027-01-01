import Falconer.PlateGridTable
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic

/-! Reverse-band transfer for actual tangent kernels. The separated collar
supplies an invertible logarithmic derivative, radial reversal, and a
Lipschitz direction map. The cluster estimate below does not assume a
measurable reference-plane selection. -/
namespace Falconer
open Set
open scoped InnerProductSpace

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

noncomputable def plateAmbientProj (V : Submodule ℝ E) : E →L[ℝ] E :=
  V.subtypeL.comp V.orthogonalProjection

@[simp] theorem plateAmbientProj_apply (V : Submodule ℝ E) (u : E) :
    plateAmbientProj V u = (V.orthogonalProjection u : E) := rfl

theorem plateAmbientProj_residual_le (V : Submodule ℝ E) (u : E) (v : V) :
    ‖u - plateAmbientProj V u‖ ≤ ‖u - (v : E)‖ := by
  rw [plateAmbientProj_apply, Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ v

theorem plateAmbientProj_normal_contraction (V : Submodule ℝ E) (u : E) :
    ‖u - plateAmbientProj V u‖ ≤ ‖u‖ := by
  simpa using plateAmbientProj_residual_le V u (0 : V)

/-- Moving a unit direction from its own tangent projection to a nearby
reference projection pays the operator-norm gap only once. -/
theorem plateReverseCluster_projection_gap (P Q : E →L[ℝ] E) (u : E)
    {r δ : ℝ} (hu : ‖u‖ ≤ 1) (hδ : 0 ≤ δ)
    (hr : ‖u - Q u‖ ≤ r) (hg : ‖P-Q‖ ≤ δ) :
    ‖u - P u‖ ≤ r+δ := by
  have hb : ‖(P-Q) u‖ ≤ δ := calc
    _ ≤ ‖P-Q‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ δ*‖u‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ ≤ δ := by simpa using mul_le_mul_of_nonneg_left hu hδ
  have hc : ‖Q u - P u‖ ≤ δ := by
    rw [norm_sub_rev]
    simpa using hb
  calc
    _ = ‖(u-Q u)+(Q u-P u)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hr hc)

/-- A point of the true tangent kernel is obtained by applying the inverse
logarithmic derivative to the normal component. No lower singular-value
hypothesis beyond the inverse norm is necessary. -/
theorem plateReverseCluster_kernel_bound (A : E ≃L[ℝ] W) (H : Submodule ℝ W)
    (u : E) (M : ℝ) (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) :
    ‖u - plateAmbientProj (LinearMap.ker
      (Hᗮ.orthogonalProjection.comp A.toContinuousLinearMap).toLinearMap) u‖ ≤
      M * ‖Hᗮ.orthogonalProjection (A u)‖ := by
  let V := LinearMap.ker (Hᗮ.orthogonalProjection.comp A.toContinuousLinearMap).toLinearMap
  let z : W := Hᗮ.orthogonalProjection (A u)
  have hz : Hᗮ.orthogonalProjection z = Hᗮ.orthogonalProjection (A u) := by
    simp [z]
  have hk : u - A.symm z ∈ V := by
    change Hᗮ.orthogonalProjection (A (u-A.symm z)) = 0
    simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply, hz, sub_self]
  calc
    _ ≤ ‖u - (⟨u-A.symm z,hk⟩ : V)‖ := plateAmbientProj_residual_le V u _
    _ = ‖A.symm z‖ := by congr 1; simp
    _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖z‖ := ContinuousLinearMap.le_opNorm A.symm.toContinuousLinearMap z
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)

/-- Actual geodesic reversal within a separated collar yields (1) in
residual form, including the moved pin. -/
theorem plateReverseCluster_radial (A : E ≃L[ℝ] W) (H : Submodule ℝ W)
    (v w : E) (z : W) {ρ ρ₀ C r M a : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M)
    (hrad : A v = (-ρ⁻¹) • z)
    (hband : ‖Hᗮ.orthogonalProjection z‖ ≤ C*r)
    (hshift : ‖w-v‖ ≤ a*r) :
    ‖w - plateAmbientProj (LinearMap.ker
      (Hᗮ.orthogonalProjection.comp A.toContinuousLinearMap).toLinearMap) w‖ ≤
      a*r + M*(C*r/ρ₀) := by
  let V := LinearMap.ker (Hᗮ.orthogonalProjection.comp A.toContinuousLinearMap).toLinearMap
  have hm : 0 ≤ M := (norm_nonneg _).trans hM
  have hv : ‖v - plateAmbientProj V v‖ ≤ M*(C*r/ρ₀) := by
    apply (plateReverseCluster_kernel_bound A H v M hM).trans
    apply mul_le_mul_of_nonneg_left _ hm
    rw [hrad,map_smul,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (hρ₀.le.trans hρ))]
    calc
      _ ≤ ρ⁻¹ * (C*r) := mul_le_mul_of_nonneg_left hband (inv_nonneg.mpr (hρ₀.le.trans hρ))
      _ = C*r/ρ := by ring
      _ ≤ _ := div_le_div_of_nonneg_left ((norm_nonneg _).trans hband) hρ₀ hρ
  calc
    _ ≤ ‖w - (V.orthogonalProjection v : E)‖ := plateAmbientProj_residual_le V w _
    _ = ‖(w-v)+(v-plateAmbientProj V v)‖ := by rw [plateAmbientProj_apply]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hshift hv)

/-- Shift to the representative of an earlier reverse row. The residual
of an orthogonal projector is a contraction, so a single Lipschitz shift
in the direction suffices. -/
theorem plateReverseCluster_shift (V : Submodule ℝ E) (u v : E)
    {R b : ℝ} (hr : ‖u-plateAmbientProj V u‖ ≤ R) (hs : ‖v-u‖ ≤ b) :
    ‖v-plateAmbientProj V v‖ ≤ R+b := by
  have he : v-plateAmbientProj V v =
      (u-plateAmbientProj V u) + ((v-u)-plateAmbientProj V (v-u)) := by
    rw [map_sub]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hr
    ((plateAmbientProj_normal_contraction V (v-u)).trans hs))

/-- The reverse representative logarithm is radial length times its unit
direction. Thus the actual clustered direction fits the earlier selected
logarithm band at that row, including a moved second-coordinate pin. -/
theorem plateReverseCluster_reverse_log (V U : Submodule ℝ E)
    (w w₀ z : E) {R δ b ρ ρ₁ cut : ℝ}
    (hw : ‖w‖ ≤ 1) (hδ : 0 ≤ δ)
    (hr : ‖w-plateAmbientProj U w‖ ≤ R)
    (hg : ‖plateAmbientProj V-plateAmbientProj U‖ ≤ δ)
    (hs : ‖w₀-w‖ ≤ b)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ ρ₁) (hz : z = ρ • w₀)
    (hcut : ρ₁*(R+δ+b) ≤ cut) :
    ‖z-plateAmbientProj V z‖ ≤ cut := by
  have hc := plateReverseCluster_projection_gap (plateAmbientProj V) (plateAmbientProj U) w hw hδ hr hg
  have hb := plateReverseCluster_shift V w w₀ hc hs
  rw [hz,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ]
  calc
    _ ≤ ρ*(R+δ+b) := mul_le_mul_of_nonneg_left hb hρ
    _ ≤ ρ₁*(R+δ+b) := mul_le_mul_of_nonneg_right hρ₁ ((norm_nonneg _).trans hb)
    _ ≤ _ := hcut

namespace FrostmanCube
open MeasureTheory
open scoped ENNReal

/-- A reverse row at an earlier depth controls each fixed-reference
cluster from a later deletion. The reverse row is the actual union of
half-open cells, not a new relation or a new measure. The reference
plane is arbitrary and need not be chosen measurably. -/
theorem plateReverseCluster_row_bound {d e : ℕ}
    (C : FrostmanCube d) (D : FrostmanCube e) (μ : Measure (Fin d → ℝ))
    (T : Finset (PlateAddr e × PlateAddr d)) (j : ℕ) (hT : plateDepth j T)
    (b : PlateAddr e) (hb : b.length = j) (y : Fin e → ℝ)
    (hy : y ∈ (D.descend b).carrier)
    (removed : Set (Fin d → ℝ))
    (hsub : ∀ x ∈ removed, (y,x) ∈ plateTableSet D C T)
    (label : (Fin d → ℝ) → Submodule ℝ E) (V : Submodule ℝ E)
    (v v₀ z : (Fin d → ℝ) → E) (ρ : (Fin d → ℝ) → ℝ)
    {R δ shift ρ₁ cut τ : ℝ} (hδ : 0 ≤ δ)
    (hdir : ∀ x ∈ removed, ‖v x‖ ≤ 1)
    (hrad : ∀ x ∈ removed, ‖v x-plateAmbientProj (label x) (v x)‖ ≤ R)
    (hshift : ∀ x ∈ removed, ‖v₀ x-v x‖ ≤ shift)
    (hρ : ∀ x ∈ removed, 0 ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hlog : ∀ x ∈ removed, z x = ρ x • v₀ x)
    (hcut : ρ₁*(R+δ+shift) ≤ cut)
    (hband : ∀ U : Submodule ℝ E, μ (plateRowSet C T b ∩
      {x | ‖z x-plateAmbientProj U (z x)‖ ≤ cut}) ≤ ENNReal.ofReal τ) :
    μ (removed ∩ {x | ‖plateAmbientProj V-plateAmbientProj (label x)‖ ≤ δ}) ≤ ENNReal.ofReal τ := by
  have hc : (removed ∩ {x | ‖plateAmbientProj V-plateAmbientProj (label x)‖ ≤ δ}) ⊆
      plateRowSet C T b ∩ {x | ‖z x-plateAmbientProj V (z x)‖ ≤ cut} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [← plateTable_row_section D C T j hT b hb y hy]
      exact hsub x hx.1
    · exact plateReverseCluster_reverse_log V (label x) (v x) (v₀ x) (z x)
        (hdir x hx.1) hδ (hrad x hx.1) hx.2 (hshift x hx.1)
        (hρ x hx.1).1 (hρ x hx.1).2 (hlog x hx.1) hcut
  exact (measure_mono hc).trans (hband V)

/-- The same finite earlier row bound with the later labels instantiated
as the kernels of the actual normal-projected logarithmic derivatives.
The derivative's inverse bound and geodesic reversal are the genuine
geometric premises. -/
theorem plateReverseCluster_actual_row {d e : ℕ}
    (C : FrostmanCube d) (D : FrostmanCube e) (μ : Measure (Fin d → ℝ))
    (T : Finset (PlateAddr e × PlateAddr d)) (j : ℕ) (hT : plateDepth j T)
    (b : PlateAddr e) (hb : b.length = j) (y : Fin e → ℝ)
    (hy : y ∈ (D.descend b).carrier)
    (removed : Set (Fin d → ℝ))
    (hsub : ∀ x ∈ removed, (y,x) ∈ plateTableSet D C T)
    (A : (Fin d → ℝ) → E ≃L[ℝ] W) (H : (Fin d → ℝ) → Submodule ℝ W)
    (V : Submodule ℝ E)
    (v vrep v₀ z : (Fin d → ℝ) → E)
    (log : (Fin d → ℝ) → W) (len ρ : (Fin d → ℝ) → ℝ)
    {M ρmin width r a δ shift ρ₁ cut τ : ℝ}
    (hρmin : 0 < ρmin) (hδ : 0 ≤ δ)
    (hdir : ∀ x ∈ removed, ‖v x‖ ≤ 1)
    (hM : ∀ x ∈ removed, ‖(A x).symm.toContinuousLinearMap‖ ≤ M)
    (hsep : ∀ x ∈ removed, ρmin ≤ len x)
    (hrad : ∀ x ∈ removed, A x (vrep x) = (-(len x)⁻¹) • log x)
    (hwidth : ∀ x ∈ removed, ‖(H x)ᗮ.orthogonalProjection (log x)‖ ≤ width*r)
    (hmove : ∀ x ∈ removed, ‖v x-vrep x‖ ≤ a*r)
    (hshift : ∀ x ∈ removed, ‖v₀ x-v x‖ ≤ shift)
    (hρ : ∀ x ∈ removed, 0 ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hlog : ∀ x ∈ removed, z x = ρ x • v₀ x)
    (hcut : ρ₁*(a*r+M*(width*r/ρmin)+δ+shift) ≤ cut)
    (hband : ∀ U : Submodule ℝ E, μ (plateRowSet C T b ∩
      {x | ‖z x-plateAmbientProj U (z x)‖ ≤ cut}) ≤ ENNReal.ofReal τ) :
    μ (removed ∩ {x | ‖plateAmbientProj V-plateAmbientProj
      (LinearMap.ker ((H x)ᗮ.orthogonalProjection.comp
        (A x).toContinuousLinearMap).toLinearMap)‖ ≤ δ}) ≤ ENNReal.ofReal τ := by
  apply plateReverseCluster_row_bound C D μ T j hT b hb y hy removed hsub
    (fun x => LinearMap.ker ((H x)ᗮ.orthogonalProjection.comp
      (A x).toContinuousLinearMap).toLinearMap) V v v₀ z ρ hδ hdir
    _ hshift hρ hlog hcut hband
  intro x hx
  exact plateReverseCluster_radial (A x) (H x) (vrep x) (v x) (log x)
    hρmin (hsep x hx) (hM x hx) (hrad x hx) (hwidth x hx) (hmove x hx)

end FrostmanCube

end Falconer
