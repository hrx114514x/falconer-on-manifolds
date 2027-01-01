import Falconer.MovingMetricNormal
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Reading the geometric derivatives of an inverse signed time coordinate.
The metric Gauss transport supplies the conserved pairings separately. -/
open scoped InnerProductSpace Topology
open Filter
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiate the moving-hyperplane constraint at an arbitrary angle
along any smooth angular curve. -/
theorem moving_foot_constraint_derivative {q p : ℝ → E} {s : ℝ} {qd pd : E}
    (hq : HasDerivAt q qd s) (hp : HasDerivAt p pd s)
    (hperp : ∀ᶠ u in 𝓝 s, ⟪q u,p u⟫_ℝ = 0) :
    ⟪q s,pd⟫_ℝ = -⟪qd,p s⟫_ℝ := by
  have hzero : HasDerivAt (fun u ↦ ⟪q u,p u⟫_ℝ) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hperp
  linarith [((hq.inner ℝ hp).deriv).symm.trans hzero.deriv]

/-- The coordinate differential agrees with the terminal metric covector
if it does so on the time and transverse directions of the direct chart. -/
theorem inverse_time_covector_of_chart
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (G : E →L[ℝ] E) (T : E) (L : (H × ℝ) →L[ℝ] E) (dφ : E →L[ℝ] ℝ)
    (honto : Function.Surjective L)
    (ht : L (0,1) = T) (hunit : ⟪G T,T⟫_ℝ = 1) (hdt : dφ T = 1)
    (htrans : ∀ p, ⟪G T,L (p,0)⟫_ℝ = 0)
    (hdtrans : ∀ p, dφ (L (p,0)) = 0) :
    ∀ x, dφ x = ⟪G T,x⟫_ℝ := by
  intro x
  obtain ⟨⟨p,t⟩,rfl⟩ := honto x
  have hsplit : (p,t) = (p,0) + t • (0,1) := by simp [Prod.smul_mk, smul_eq_mul]
  rw [hsplit, map_add, map_smul, ht, map_add, map_smul, hdtrans,
    inner_add_right, real_inner_smul_right, htrans, hdt, hunit]
  simp [smul_eq_mul]

/-- At a fixed ray time, differentiating the inverse phase along a moving
angle gives the normalized initial foot contraction. The spatial differential
and the pairing conserved by Gauss transport are explicit inputs. -/
theorem inverse_phase_angular_foot
    {φ : E × E → ℝ} {D : (E × E) →L[ℝ] ℝ} {z q p : ℝ → E}
    {s : ℝ} {zd qd pd T : E} (G G₀ K₀ : E →L[ℝ] E)
    (hφ : HasFDerivAt φ D (z s,q s))
    (hz : HasDerivAt z zd s) (hq : HasDerivAt q qd s) (hp : HasDerivAt p pd s)
    (hconst : ∀ᶠ u in 𝓝 s, φ (z u,q u) = φ (z s,q s))
    (hperp : ∀ᶠ u in 𝓝 s, ⟪q u,p u⟫_ℝ = 0)
    (hspatial : ∀ w, D (w,0) = ⟪G T,w⟫_ℝ)
    (htransport : ⟪G T,zd⟫_ℝ = ⟪G₀ (movingMetricNormal K₀ (q s)),pd⟫_ℝ)
    (hinv : G₀ (K₀ (q s)) = q s) :
    D (0,qd) = (Real.sqrt ⟪q s,K₀ (q s)⟫_ℝ)⁻¹ * ⟪p s,qd⟫_ℝ := by
  have hd := hφ.comp_hasDerivAt s (hz.prodMk hq)
  have h0 : HasDerivAt (fun u ↦ φ (z u,q u)) 0 s :=
    (hasDerivAt_const s (φ (z s,q s))).congr_of_eventuallyEq hconst
  have hsum : D (zd,qd) = 0 := hd.deriv.symm.trans h0.deriv
  have hsplit : (zd,qd) = (zd,0) + (0,qd) := by simp
  rw [hsplit, map_add, hspatial, htransport, movingMetricNormal_pairing G₀ K₀ _ _ hinv,
    moving_foot_constraint_derivative hq hp hperp, mul_neg] at hsum
  rw [real_inner_comm qd (p s)]
  linarith

/-- The represented spatial inverse-phase covector has unit dual metric
length, as soon as the direct ray has unit metric speed. -/
theorem inverse_phase_dual_metric_unit
    (G K : E →L[ℝ] E) (T : E) (dφ : E →L[ℝ] ℝ)
    (hd : ∀ w, dφ w = ⟪G T,w⟫_ℝ) (hinv : K (G T) = T)
    (hunit : ⟪G T,T⟫_ℝ = 1) :
    dφ (K (G T)) = 1 := by rw [hinv, hd, hunit]

end Falconer
