import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone
import Mathlib.Tactic

/-! Endpoint radial identity for the genuine inverse of an exponential ray.
The equality Log(Exp(tv))=tv on the ray follows from the chosen inverse
chart and signed spray scaling.  Only one-sided ray membership at time
one is required; the logarithmic derivative itself is ambient. -/
open Set
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem metricLog_radial_derivative
    (γ : ℝ → E) (Log : E → E) (D : E →L[ℝ] E)
    (v w : E) (hγ : HasDerivAt γ w 1)
    (hLog : HasFDerivAt Log D (γ 1))
    (hray : ∀ t ∈ Icc (0:ℝ) 1, Log (γ t) = t • v) :
    D w = v := by
  have h1 := (hLog.comp_hasDerivAt 1 hγ).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have h2 : HasDerivWithinAt (fun t : ℝ => Log (γ t)) v (Icc 0 1) 1 := by
    have h := ((hasDerivAt_id (1:ℝ)).smul_const v).hasDerivWithinAt (s := Icc (0:ℝ) 1)
    exact (by simpa only [one_smul,id_eq] using h.congr_of_mem hray (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
  have huniq := uniqueDiffOn_Icc_zero_one 1 ⟨zero_le_one,le_rfl⟩
  exact (h1.derivWithin huniq).symm.trans (h2.derivWithin huniq)

/-- In the backwards unit direction the logarithmic derivative equals the
negative initial vector divided by the ray length. -/
theorem metricLog_reverse_radial_derivative
    (γ : ℝ → E) (Log : E → E) (D : E →L[ℝ] E)
    (v w u : E) (ρ : ℝ)
    (hγ : HasDerivAt γ w 1) (hLog : HasFDerivAt Log D (γ 1))
    (hray : ∀ t ∈ Icc (0:ℝ) 1, Log (γ t) = t • v)
    (hu : u = (-ρ⁻¹) • w) :
    D u = (-ρ⁻¹) • Log (γ 1) := by
  rw [hu, map_smul, metricLog_radial_derivative γ Log D v w hγ hLog hray]
  rw [hray 1 ⟨zero_le_one,le_rfl⟩, one_smul]

/-- The ray identity uses the same inverse chart and exponential at every
point, not a different radial parametrization for each time. -/
theorem metricLog_reverse_from_exp
    (Exp Log : E → E) (γ : ℝ → E) (D : E →L[ℝ] E)
    (V : Set E) (v w u : E) (ρ : ℝ)
    (hγ : HasDerivAt γ w 1) (hLog : HasFDerivAt Log D (γ 1))
    (hscale : ∀ t ∈ Icc (0:ℝ) 1, γ t = Exp (t • v))
    (hV : ∀ t ∈ Icc (0:ℝ) 1, t • v ∈ V)
    (hinv : LeftInvOn Log Exp V)
    (hu : u = (-ρ⁻¹) • w) :
    D u = (-ρ⁻¹) • Log (γ 1) := by
  apply metricLog_reverse_radial_derivative γ Log D v w u ρ hγ hLog _ hu
  intro t ht
  rw [hscale t ht, hinv (hV t ht)]

end Falconer
