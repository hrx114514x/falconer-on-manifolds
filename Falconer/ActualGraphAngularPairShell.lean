import Falconer.ActualGraphFourAngleFubini
open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- Actual full angular cap estimate with the original shell radial
frequency, uniformly on the entire actual window (not just [1/2,2]).
The 4 is the literal support endpoint 1/4. -/
theorem actualGraphAngularPair_shell_decay {S : Set E}
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (q : E) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E) (hq : ‖q‖ = 1)
    (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
    (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
    (D : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
    (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
    (hD : ∀ v, ⟪u,D v⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + D y)
    {c : ℝ} (hc : 0 < c) (Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {δ R τ W sign : ℝ}, 0 < δ → δ ≤ 1 → 0 < R → 0 < τ → 1 ≤ W →
    (sign = 1 ∨ sign = -1) →
    ∀ (e : ℝ) (x y : S) (β : E → ℂ) (b₁ c₁ : E → S → ℂ),
    (∀ w : E, ‖w‖=1 → (e,(w,(x:E))) ∈ U ∧ (e,(w,(y:E))) ∈ U) →
    ContDiff ℝ ∞ β → ContDiff ℝ ∞ (fun a => b₁ a x) → ContDiff ℝ ∞ (fun a => c₁ a y) →
    (∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
      gnomonicChart q T v = w) →
    (∀ z ∈ closedBall (0:RemoteAxisTail n) (δ/2),
      (∀ t ∈ Icc (-(δ/2)) (δ/2),
        c*τ ≤ sign*((rejectedChartSlope ψ (gnomonicChart q T) e x (L (t,z)) -
          rejectedChartSlope ψ (gnomonicChart q T) e y (L (t,z))) u)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j (deriv (fun t =>
          e*(ψ (e,(gnomonicChart q T (L (t,z)),(x:E)))-
             ψ (e,(gnomonicChart q T (L (t,z)),(y:E)))))) t‖ ≤ τ*(Q j*W^j)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i β (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => b₁ a x) (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => c₁ a y) (gnomonicChart q T (L (t,z)))‖ ≤ W^i)) →
    ∀ t ∈ Ioc (1/4:ℝ) 4,
      ‖∫ w, actualGraphAngularPair ψ e R t (fun a => β a)
        (fun a => b₁ a) (fun a => c₁ a) x y w ∂(volume : Measure E).toSphere‖ ≤
      (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
        (δ*C*(4*W/(R*τ))^J) := by
  obtain ⟨C,hC,HC⟩ := actualRejected_physical_sphere_cap hU hψ q T hq hT hd u hu D L hD hL hc Q hQ J
  refine ⟨C,hC,?_⟩
  intro δ R τ W sign hδ hδ1 hR hτ hW hs e x y β b₁ c₁ hdom hβ hb hc₁ hS hAll t ht
  have ht0 : 0 < t := (by norm_num : (0:ℝ)<1/4).trans ht.1
  have hr : 0 < R*t := mul_pos hR ht0
  have h := HC hδ hδ1 hr.ne' hτ hW hs e (x:E) (y:E) β (fun a => b₁ a x) (fun a => c₁ a y)
    hdom hβ hb hc₁ hS hAll
  have hEq (a : DirectionSphere E) :
      actualGraphAngularPair ψ e R t (fun a => β a) (fun a => b₁ a) (fun a => c₁ a) x y a =
        Complex.exp ((((R*t:ℝ):ℂ)*Complex.I)*((e*(ψ (e,((a:E),(x:E)))-ψ (e,((a:E),(y:E)))):ℝ):ℂ))*
        β a*b₁ a x*conj (c₁ a y) := by
    unfold actualGraphAngularPair actualGraphPhysicalScalar
    congr 3
    push_cast
    ring
  simp_rw [hEq]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (measureReal_nonneg)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hδ.le hC)
  rw [abs_of_pos hr]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw : 0 ≤ W*R*τ := by positivity
  nlinarith [mul_nonneg hw (show 0 ≤ 4*t-1 by linarith [ht.1])]
end
end Falconer
