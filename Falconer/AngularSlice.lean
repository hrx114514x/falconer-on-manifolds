import Mathlib.Analysis.Calculus.MeanValue
import Falconer.GnomonicJets
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set

namespace Falconer

variable {X A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A failed center test supplies a signed angular derivative on an entire
enlarged convex slice box. The change in angular derivatives is estimated on
the phase difference, retaining the spatial separation factor. -/
theorem angularSlice_deriv_lower_of_failed_center
    (φ : X → A → ℝ) (b : X → A → ℝ) (L : X → A → A →L[ℝ] ℝ)
    (U : Set X) (W : Set A) (hU : Convex ℝ U) (hW : Convex ℝ W)
    {θ₀ θ : A} (h₀ : θ₀ ∈ W) (hθ : θ ∈ W)
    {x x' c c' : X} (hx : x ∈ U) (hx' : x' ∈ U) (hc : c ∈ U) (hc' : c' ∈ U)
    (v : A) (hφ : ∀ z ∈ U, ∀ η ∈ W, HasFDerivAt (φ z) (fderiv ℝ (φ z) η) η)
    (hb : ∀ z ∈ U, ∀ η ∈ W, b z η = fderiv ℝ (φ z) η v)
    (hL : ∀ z ∈ U, ∀ η ∈ W, HasFDerivAt (b z) (L z η) η)
    {D K : ℝ}
    (hcell : ∀ z ∈ U, DifferentiableAt ℝ (fun y => b y θ₀) z)
    (hcellBound : ∀ z ∈ U, ‖fderiv ℝ (fun y => b y θ₀) z‖ ≤ D)
    (hmix : ∀ η ∈ W, ∀ z ∈ U, DifferentiableAt ℝ (fun y => L y η) z)
    (hmixBound : ∀ η ∈ W, ∀ z ∈ U, ‖fderiv ℝ (fun y => L y η) z‖ ≤ K)
    {τ : ℝ} (hfail : τ ≤ b c θ₀ - b c' θ₀)
    (hsmall : D * ‖x-c‖ + D * ‖x'-c'‖ + K * ‖x-x'‖ * ‖θ-θ₀‖ ≤ τ/2) :
    τ/2 ≤ fderiv ℝ (fun η => φ x η - φ x' η) θ v := by
  have hcell1 := (hU.norm_image_sub_le_of_norm_fderiv_le hcell hcellBound hc hx)
  have hcell2 := (hU.norm_image_sub_le_of_norm_fderiv_le hcell hcellBound hc' hx')
  have hLbound (η : A) (hη : η ∈ W) : ‖L x η - L x' η‖ ≤ K * ‖x-x'‖ :=
    hU.norm_image_sub_le_of_norm_fderiv_le (hmix η hη) (hmixBound η hη) hx' hx
  have hchange := hW.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun η hη => ((hL x hx η hη).sub (hL x' hx' η hη)).hasFDerivWithinAt)
    hLbound h₀ hθ
  rw [Real.norm_eq_abs] at hcell1 hcell2 hchange
  have hs := (hφ x hx θ hθ).sub (hφ x' hx' θ hθ)
  rw [hs.fderiv, ContinuousLinearMap.sub_apply, ← hb x hx θ hθ, ← hb x' hx' θ hθ]
  linarith [(abs_le.mp hcell1).1, (abs_le.mp hcell2).2, (abs_le.mp hchange).1]


/-- The zero-coordinate speed of the gnomonic chart is exactly the embedded
axis; thus rotating and aligning the axis does not shrink a failed test. -/
theorem hasDerivAt_gnomonic_axis_zero {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V) (T : E →ₗᵢ[ℝ] V) (v : E) :
    HasDerivAt (fun u : ℝ => gnomonicChart e T (u • v)) (T v) 0 := by
  have hline : HasDerivAt (fun u : ℝ => u • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hnorm : HasDerivAt (fun u : ℝ => ‖u • v‖^2) 0 0 := by
    simpa using hline.norm_sq
  have hcoeff : HasDerivAt (fun u : ℝ => (Real.sqrt (1 + ‖u • v‖^2))⁻¹) 0 0 := by
    have hp := hnorm.const_add (1 : ℝ)
    have hs := hp.sqrt (by simp)
    have hi := hs.inv (by simp)
    simpa using hi
  have ha : HasDerivAt (fun u : ℝ => e + T (u • v)) (T v) 0 :=
    (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hline).const_add e
  simpa [gnomonicChart] using hcoeff.smul ha


/-- Transfer a directional ambient lower bound to the actual scalar derivative
used for the one-coordinate integration by parts. -/
theorem affineSlice_deriv_lower {f : A → ℝ}
    (z v : A) (u : ℝ) (h : DifferentiableAt ℝ f (z + u • v)) {k : ℝ}
    (hk : k ≤ fderiv ℝ f (z + u • v) v) :
    k ≤ deriv (fun t : ℝ => f (z + t • v)) u := by
  have hv : HasDerivAt (fun t : ℝ => z + t • v) v u := by
    simpa using ((hasDerivAt_id u).smul_const v).const_add z
  change k ≤ deriv (f ∘ fun t : ℝ => z + t • v) u
  rw [(h.hasFDerivAt.comp_hasDerivAt u hv).deriv]
  exact hk

end Falconer
