import Falconer.SmoothPatchDirectionBorel
import Falconer.SmoothPatchSupportedEnergy

/-! Assembly of the actual antipodal cap geometry on separated original
supports with the exact Borel extension and original Frostman laws.
No global direction map regularity is imposed away from the collar. -/
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem smoothPatch_actual_supported_cap_mean
    (G : E → E →L[ℝ] E) (Log : E × E → E) (T : Set (E × E))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A S : Set E) (hA : μ Aᶜ = 0) (hS : ν Sᶜ = 0)
    (_h₁ : ∀ x ∈ A, ∀ y ∈ S, (x,y) ∈ T)
    (h₂ : ∀ x ∈ A, ∀ y ∈ S, (y,x) ∈ T)
    (hsep : Disjoint A S)
    (hπ : Measurable (smoothPatchBorelDirection G Log T))
    (r s t Kx Ky L C : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hst : t < s)
    (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky) (hL : 0 < L) (hC : 0 < C)
    (hFx : ∀ x : E, ∀ a : ℝ, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (Kx*a^t))
    (hFy : ∀ y : E, ∀ a : ℝ, 0 < a → ν (closedBall y a) ≤ ENNReal.ofReal (Ky*a^s))
    (hInv : ∀ x ∈ A, ∀ y ∈ S, ∀ w ∈ S, dist y w ≤ L *
      dist (smoothPatchMetricDirection G Log (x,y)) (smoothPatchMetricDirection G Log (x,w)))
    (hcap : ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ S, x ≠ z →
      ‖smoothPatchMetricDirection G Log (y,x) - smoothPatchMetricDirection G Log (y,z)‖ ≤ r →
      ‖smoothPatchMetricDirection G Log (x,z) - smoothPatchMetricDirection G Log (x,y)‖ ≤ C*r/dist x z ∨
      ‖smoothPatchMetricDirection G Log (x,z) - (-smoothPatchMetricDirection G Log (x,y))‖ ≤ C*r/dist x z)
    (x : E) (hx : x ∈ A) :
    ∫⁻ y, μ {z | dist (smoothPatchBorelDirection G Log T (y,x))
      (smoothPatchBorelDirection G Log T (y,z)) ≤ r} ∂ν ≤
      ENNReal.ofReal ((max 1 (2*Ky*(2*L*C)^s))*Kx*r^t*(2:ℝ)^t/(1-(2:ℝ)^(t-s))) := by
  have hne (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ S) : x ≠ y := by
    intro h
    subst y
    exact Set.disjoint_left.mp hsep hx hy
  have hcalc := smoothPatch_cap_mean_from_supported_geometry μ ν A hA S
    (smoothPatchBorelDirection G Log T) hπ (fun x y => smoothPatchMetricDirection G Log (x,y))
    r s t Kx Ky L C 1 hr ht hst hKx hKy hL hC le_rfl hFx hFy hInv hS
  rw [Real.one_rpow] at hcalc
  refine hcalc ?_ x hx
  intro x' hx' z hz hd
  have hneq : x' ≠ z := by
    intro he
    subst z
    simp at hd
    linarith
  let v := smoothPatchMetricDirection G Log (x',z)
  refine ⟨v,-v,fun y hy hh => ?_⟩
  rw [smoothPatchBorelDirection_eq G Log T y x' (h₂ x' hx' y hy) (hne x' hx' y hy).symm,
      smoothPatchBorelDirection_eq G Log T y z (h₂ z hz y hy) (hne z hz y hy).symm,
      dist_eq_norm] at hh
  rcases hcap x' hx' z hz y hy hneq hh with hh' | hh'
  · left
    rw [dist_comm,dist_eq_norm]
    simpa [v,mul_div_assoc] using hh'
  · right
    rw [dist_eq_norm]
    have he : smoothPatchMetricDirection G Log (x',y) - (-v) =
      v - (-smoothPatchMetricDirection G Log (x',y)) := by abel
    rw [he]
    simpa [v,mul_div_assoc] using hh'

end Falconer
