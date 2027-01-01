import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Differential rank in the charged smooth patch branch, riem/main.md
§2. The geometric radial kernel, first-variation and identification of
the angular derivative with the restricted fibre Hessian are explicit
premises. Rank is proved for the combined linear differential itself. -/
namespace Falconer

variable {E V W : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- A positive definite restricted Hessian has no angular null-vector.
Here V is the tangent space to the angular unit sphere in the patch. -/
theorem smoothPatch_hessian_injective (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < H v v) : Function.Injective H := by
  intro x y he
  have hz : H (x-y) = 0 := by rw [map_sub,he,sub_self]
  by_contra! hne
  have hp := hpos (x-y) (sub_ne_zero.mpr hne)
  rw [hz] at hp
  exact (lt_irrefl 0) hp

/-- If all angular information is passed through that Hessian, no new
kernel vectors arise. -/
theorem smoothPatch_hessian_comp_ker (A : E →ₗ[ℝ] V)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < H v v) :
    LinearMap.ker (H.comp A) = LinearMap.ker A := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    apply smoothPatch_hessian_injective H hpos
    simpa using h
  · intro h
    simp [h]

/-- Positive definiteness on a subspace also follows by restricting a
positive definite ambient Hessian. This is an actual linear restriction,
not a new abstract positive form. -/
def smoothPatch_restrictHessian (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (T : Submodule ℝ V) : T →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
  { toFun := fun t => (H t).comp T.subtype
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro c x; ext z; simp }

theorem smoothPatch_restrictHessian_positive (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (T : Submodule ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < H v v)
    (v : T) (hv : v ≠ 0) :
    0 < smoothPatch_restrictHessian H T v v := by
  change 0 < H (v : V) (v : V)
  apply hpos
  intro h
  apply hv
  exact Subtype.ext h

theorem smoothPatch_restrictHessian_injective (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (T : Submodule ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < H v v) :
    Function.Injective (smoothPatch_restrictHessian H T) :=
  smoothPatch_hessian_injective _ (smoothPatch_restrictHessian_positive H T hpos)

/-- Joint mixed differential of τF. The τ row is the distance derivative;
the v rows are scaled by nonzero τ. The radial line is precisely the
kernel left by those angular rows. -/
theorem smoothPatch_mixed_injective (A : E →ₗ[ℝ] W) (r : E →ₗ[ℝ] ℝ)
    (v : E) (hker : LinearMap.ker A = ℝ ∙ v) (hr : r v ≠ 0)
    (τ : ℝ) (hτ : τ ≠ 0) :
    Function.Injective (r.prod (τ • A)) := by
  intro x y hxy
  have hzero : (r.prod (τ • A)) (x-y) = 0 := by
    rw [map_sub,hxy,sub_self]
  have hzr : r (x-y) = 0 := congrArg Prod.fst hzero
  have hza : τ • A (x-y) = 0 := congrArg Prod.snd hzero
  have hA : A (x-y) = 0 := (smul_eq_zero.mp hza).resolve_left hτ
  have hmem : x-y ∈ LinearMap.ker A := hA
  rw [hker] at hmem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc' : c * r v = 0 := by
    rw [←hc,map_smul,smul_eq_mul] at hzr
    exact hzr
  have hcz := (mul_eq_zero.mp hc').resolve_right hr
  apply sub_eq_zero.mp
  rw [←hc,hcz,zero_smul]

/-- The concrete restricted Legendre differential has the claimed radial
kernel, provided the angular coordinate differential has that kernel. -/
theorem smoothPatch_mixed_legendre_injective (A : E →ₗ[ℝ] V)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hpos : ∀ v : V, v ≠ 0 → 0 < H v v)
    (r : E →ₗ[ℝ] ℝ) (v : E) (hker : LinearMap.ker A = ℝ ∙ v)
    (hr : r v ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) :
    Function.Injective (r.prod (τ • H.comp A)) :=
  smoothPatch_mixed_injective _ r v ((smoothPatch_hessian_comp_ker A H hpos).trans hker) hr τ hτ

/-- Angular derivative has rank k-1: this is exact rank-nullity, with
the actual radial vector nonzero rather than a rank inequality. -/
theorem smoothPatch_angular_rank [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] V) (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < H v v)
    (v : E) (hv : v ≠ 0) (hker : LinearMap.ker A = ℝ ∙ v) :
    Module.finrank ℝ (LinearMap.range (H.comp A)) + 1 = Module.finrank ℝ E := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.comp A)
  rw [smoothPatch_hessian_comp_ker A H hpos, hker, finrank_span_singleton hv] at h
  exact h

/-- The joint rank is exactly the source dimension, i.e. k for a
k-dimensional patch coordinate chart. -/
theorem smoothPatch_mixed_rank [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] V) (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < H v v)
    (r : E →ₗ[ℝ] ℝ) (v : E) (hker : LinearMap.ker A = ℝ ∙ v)
    (hr : r v ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) :
    Module.finrank ℝ (LinearMap.range (r.prod (τ • H.comp A))) = Module.finrank ℝ E :=
  LinearMap.finrank_range_of_inj (smoothPatch_mixed_legendre_injective A H hpos r v hker hr τ hτ)

/-- In the transverse branch the differential restricted to a tangent
space not containing the joining ray is already injective. -/
theorem smoothPatch_transverse_injective (A : E →ₗ[ℝ] W)
    (v : E) (hker : LinearMap.ker A = ℝ ∙ v) (T : Submodule ℝ E)
    (hv : v ∉ T) : Function.Injective (A.comp T.subtype) := by
  intro x y he
  apply Subtype.ext
  have hz : A ((x:E)-(y:E)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he
  have hmem : (x:E)-(y:E) ∈ LinearMap.ker A := hz
  rw [hker] at hmem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hcT : c • v ∈ T := by rw [hc]; exact T.sub_mem x.property y.property
  by_cases h : c = 0
  · apply sub_eq_zero.mp
    rw [←hc,h,zero_smul]
  · exfalso
    apply hv
    have h' := T.smul_mem c⁻¹ hcT
    simpa [smul_smul, inv_mul_cancel₀ h] using h'

end Falconer
