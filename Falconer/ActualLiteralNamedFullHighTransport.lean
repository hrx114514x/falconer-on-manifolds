import Falconer.ActualLiteralNamedFullHighBase
import Falconer.ActualLiteralNamedFullSupport
import Falconer.ActualNamedShellCoordinate

open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 350000
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {d N : ℕ}

/-- Exact physical version of the normalized high A angular carrier,
keeping its Fourier modulation in the original spatial coordinate. -/
def actualLiteralHighLiftEndpoint
    (ctx : ActualLiteralNamedContext E d N) (F : E≃ᵐ E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ) (ex : E→H) (ξ : H) :
    ActualLiteralLiftedEndpoint E V :=
  ⟨η,L,e,T,word,W,ctx.rootSpatial,fun x=>(amp:ℂ)⁻¹*star (endpointChar ξ (ex (F.symm x)))⟩

theorem actualLiteralHighLiftEndpoint_symbol_eq
    (ctx : ActualLiteralNamedContext E d N) (hq : 0<ctx.q) (a t i : ℕ) (F : E≃ᵐ E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ) (ex : E→H) (ξ : H) :
    let u := actualLiteralHighLiftEndpoint ctx F η L e T word W amp ex ξ
    (fun z : E×E=>u.symbol ctx a t a i (F z.1,z.2)) =
    fun z=>amp⁻¹ • shellGraphCarrier ex ξ
      (shellActualSphereLift η L e T word
        (fun z => (actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
          ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)) W) z := by
  dsimp only
  funext z
  have heq : (fun z : E×E => (actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
    ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)) =
      fun z=>ctx.angularSymbol a t a i ctx.rootSpatial (F z.1,z.2) := by
    funext z
    exact congrFun (actualLiteralNamedHigh_baseMask_eq ctx hq a t i) (F z.1,z.2)
  rw [heq]
  have hpull : shellActualSphereLift η L e T word (fun z=>ctx.angularSymbol a t a i ctx.rootSpatial (F z.1,z.2)) W z =
      shellActualSphereLift η L e T word (ctx.angularSymbol a t a i ctx.rootSpatial) W (F z.1,z.2) := by
    cases z
    rfl
  unfold actualLiteralHighLiftEndpoint ActualLiteralLiftedEndpoint.symbol shellGraphCarrier
  dsimp only
  rw [hpull]
  simp only [F.symm_apply_apply,Complex.real_smul,Complex.ofReal_inv,star_mul]
  ring

theorem actualLiteralHighLiftEndpoint_modulation_bound
    (ctx : ActualLiteralNamedContext E d N) (F : E≃ᵐ E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ) (hamp : 0<amp)
    (ex : E→H) (ξ : H) (x : E) :
    ‖(actualLiteralHighLiftEndpoint ctx F η L e T word W amp ex ξ).modulation x‖≤amp⁻¹ := by
  unfold actualLiteralHighLiftEndpoint
  dsimp only
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hamp,norm_star]
  rw [norm_endpointChar,mul_one]

theorem actualLiteralHighLiftEndpoint_modulation_measurable
    (ctx : ActualLiteralNamedContext E d N) (F : E≃ᵐ E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ)
    (ex : E→H) (hex : Measurable ex) (ξ : H) :
    Measurable (actualLiteralHighLiftEndpoint ctx F η L e T word W amp ex ξ).modulation := by
  have hchar : Continuous (endpointChar ξ : H→ℂ) := by unfold endpointChar; fun_prop
  exact measurable_const.mul (Complex.continuous_conj.measurable.comp
    (hchar.measurable.comp (hex.comp F.symm.measurable)))

/-- Complete named high A carrier transport from normalized affine
coordinates back to the same literal original physical H energy,
before the actual B split. Original model mass and measure are
transported exactly, not independently renormalized. -/
theorem actualLiteralNamedHigh_normalizedH_eq
    (ctx : ActualLiteralNamedContext E d N) (hq : 0<ctx.q) (a t v i : ℕ) (F G : E≃ᵐ E)
    (P Q : List (Fin d→Bool)) (hM : 0<ctx.mass a) (hΦ : Measurable ctx.phase)
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1})
    (word₁ word₂ : List (Fin (Module.finrank ℝ V))) (W amp₁ amp₂ : ℝ)
    (ex ey : E→H) (hex : Measurable ex) (hey : Measurable ey) (ξ₁ ξ₂ : H) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let u₁ := actualLiteralHighLiftEndpoint ctx F η L e T word₁ W amp₁ ex ξ₁
    let u₂ := actualLiteralHighLiftEndpoint ctx G η L e T word₂ W amp₂ ey ξ₂
    let b₁ := fun z=>amp₁⁻¹ • shellGraphCarrier ex ξ₁
      (shellActualSphereLift η L e T word₁
        (fun z => (actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
          ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)) W) z
    let b₂ := fun z=>amp₂⁻¹ • shellGraphCarrier ey ξ₂
      (shellActualSphereLift η L e T word₂
        (fun z => (actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
          ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)) W) z
    shellNamedH (ctx.measure.map F.symm) (ctx.measure.map G.symm) (F.symm '' X) (G.symm '' Y)
      (ctx.mass a) (ctx.mass a) (fun z=>ctx.phase (z.1,F z.2)) (fun z=>ctx.phase (z.1,G z.2))
      b₁ b₂ d ((2:ℝ)^a) ((2:ℝ)^v) =
      shellNamedH ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase
        (u₁.symbol ctx a t a i) (u₂.symbol ctx a t a i) d ((2:ℝ)^a) ((2:ℝ)^v) := by
  dsimp only
  rw [←actualLiteralHighLiftEndpoint_symbol_eq ctx hq a t i F η L e T word₁ W amp₁ ex ξ₁,
      ←actualLiteralHighLiftEndpoint_symbol_eq ctx hq a t i G η L e T word₂ W amp₂ ey ξ₂]
  let u₁ := actualLiteralHighLiftEndpoint ctx F η L e T word₁ W amp₁ ex ξ₁
  let u₂ := actualLiteralHighLiftEndpoint ctx G η L e T word₂ W amp₂ ey ξ₂
  have hm₁ : Measurable (u₁.symbol ctx a t a i) := (u₁.measurable_smooth ctx a t a i hη hηc hsupp
    ctx.rootSpatial_measurable (actualLiteralHighLiftEndpoint_modulation_measurable ctx F η L e T word₁ W amp₁ ex hex ξ₁)).1
  have hm₂ : Measurable (u₂.symbol ctx a t a i) := (u₂.measurable_smooth ctx a t a i hη hηc hsupp
    ctx.rootSpatial_measurable (actualLiteralHighLiftEndpoint_modulation_measurable ctx G η L e T word₂ W amp₂ ey hey ξ₂)).1
  exact shellNamedH_map_equiv ctx.measure ctx.measure F.symm G.symm _ _ hM hM ctx.phase ctx.phase
      (u₁.symbol ctx a t a i) (u₂.symbol ctx a t a i) hΦ hΦ hm₁ hm₂ d ((2:ℝ)^a) ((2:ℝ)^v)

end
end Falconer
