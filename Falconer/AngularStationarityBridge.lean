import Falconer.ZoomAngularTangent
import Falconer.GnomonicCapCoordinates

/-! The noncentral gnomonic derivative detects every nonzero covector
annihilating the radial direction. -/
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gnomonic_stationary_iff_ambient_radial
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (_ho : ∀ u, ⟪e,T u⟫_ℝ = 0)
    (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    (z : E) {f : V → ℝ} {L : V →L[ℝ] ℝ}
    (hf : HasFDerivAt f L (gnomonicChart e T z))
    (hL : L (gnomonicChart e T z) = 0) :
    fderiv ℝ (fun u => f (gnomonicChart e T u)) z = 0 ↔ L = 0 := by
  let G := gnomonicChart e T
  let b (u : E) := Real.sqrt (1 + ‖u‖^2)
  have hb (u : E) : 0 < b u := Real.sqrt_pos.2 (by positivity)
  have hg := ((gnomonicChart_contDiff e T).differentiable (by simp) z).hasFDerivAt
  have hd : DifferentiableAt ℝ b z := by
    have hq : ContDiff ℝ ∞ (fun u : E => 1 + ‖u‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    exact ((hq.sqrt (fun u => by positivity)).differentiable (by simp)) z
  have hBG (u : E) : b u • G u = e + T u := by
    change b u • ((b u)⁻¹ • (e + T u)) = _
    rw [smul_smul, mul_inv_cancel₀ (hb u).ne', one_smul]
  have hF := (hf.comp z hg).fderiv
  change fderiv ℝ (f ∘ G) z = _ at hF
  change fderiv ℝ (f ∘ G) z = 0 ↔ L = 0
  rw [hF]
  constructor
  · intro h
    have hnum : T.toContinuousLinearMap = b z • fderiv ℝ G z +
        (fderiv ℝ b z).smulRight (G z) := by
      have hprod := (hd.hasFDerivAt.smul hg).fderiv
      have hlin := (T.toContinuousLinearMap.hasFDerivAt.const_add e (x := z)).fderiv
      rw [show (fun u => b u • G u) = (fun u => e + T u) from funext hBG] at hprod
      exact hlin.symm.trans hprod
    change L (G z) = 0 at hL
    have hT0 (u : E) : L (T u) = 0 := by
      have ht := DFunLike.congr_fun hnum u
      change T u = _ at ht
      rw [ht]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, map_add, map_smul, hL, smul_zero, zero_add, add_zero]
      have hu := DFunLike.congr_fun h u
      change L (fderiv ℝ G z u) = 0 at hu
      simp [hu]
    have he0 : L e = 0 := by
      have hh := congrArg L (hBG z)
      simpa [map_smul, hL, hT0] using hh.symm
    ext v
    have ht : ⟪e,v - ⟪e,v⟫_ℝ • e⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    obtain ⟨u,hu⟩ := honto _ ht
    have hl := hT0 u
    rw [hu, map_sub, map_smul, he0, smul_zero, sub_zero] at hl
    simpa using hl
  · rintro rfl
    simp

/-- For a locally odd angular extension, the ambient differential is
even, with the spatial/displacement variables held fixed. -/
theorem angular_fderiv_even_of_locally_odd {f : V → ℝ} {q : V}
    (hf : DifferentiableAt ℝ f q) (hn : DifferentiableAt ℝ f (-q))
    (ho : (fun v => f (-v)) =ᶠ[𝓝 q] (fun v => -f v)) :
    fderiv ℝ f (-q) = fderiv ℝ f q := by
  have h₁ := (hn.hasFDerivAt.comp q (hasFDerivAt_id (𝕜 := ℝ) q).neg).fderiv
  have h₂ := hf.hasFDerivAt.neg.fderiv
  have h := ho.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (f ∘ Neg.neg) q = fderiv ℝ (fun v => -f v) q at h
  rw [h₁,h₂] at h
  ext u
  have hu := DFunLike.congr_fun h u
  simpa using hu


/-- Radial annihilation and tangent stationarity together are equivalent to
vanishing of the full angular covector. -/
theorem angular_tangent_stationarity_iff {q : V} (hq : ‖q‖ = 1)
    (L : V →L[ℝ] ℝ) (hL : L q = 0) :
    (∀ v, ⟪q,v⟫_ℝ = 0 → L v = 0) ↔ L = 0 := by
  constructor
  · intro h
    ext v
    have hv : ⟪q,v - ⟪q,v⟫_ℝ • q⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq]
      ring
    simpa [map_sub, map_smul, hL] using h _ hv
  · rintro rfl v _
    rfl

/-- Same stationary predicate in angular coordinates and in the actual
zoomed ambient gradient, including a zero displacement parameter. -/
theorem zoomAngularGradient_eq_zero_iff_gnomonic_stationary
    [CompleteSpace V]
    (Ψ : ℝ × (V × V) → ℝ) (ε s : ℝ) (y v e : V)
    (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ u, ⟪e,T u⟫_ℝ = 0)
    (honto : ∀ a, ⟪e,a⟫_ℝ = 0 → ∃ u, T u = a) (z : E)
    (hf : DifferentiableAt ℝ (fun a => zoomSegmentPhase Ψ (ε,((a,y),(s,v))))
      (gnomonicChart e T z))
    (ht : ⟪gnomonicChart e T z, zoomAngularGradient Ψ ε ((gnomonicChart e T z,y),(s,v))⟫_ℝ = 0) :
    zoomAngularGradient Ψ ε ((gnomonicChart e T z,y),(s,v)) = 0 ↔
    fderiv ℝ (fun u => zoomSegmentPhase Ψ (ε,((gnomonicChart e T u,y),(s,v)))) z = 0 := by
  rw [real_inner_comm, zoomAngularGradient, InnerProductSpace.toDual_symm_apply] at ht
  rw [gnomonic_stationary_iff_ambient_radial e T he ho honto z hf.hasFDerivAt ht, zoomAngularGradient]
  constructor
  · intro h
    exact (InnerProductSpace.toDual ℝ V).symm.injective (by simpa only [map_zero] using h)
  · intro h
    simp only [h,map_zero]

end Falconer
