import Falconer.RadialMiddleActualDerivative

/-! Uniform quadratic Taylor and transverse derivative bounds for the
same actual Euclidean-normalized logarithm on separated convex patches.
The middle contact is therefore a straight tube in the actual reverse
unit tangent, with no assumed linearization estimate. -/
namespace Falconer
noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]

theorem radialMiddle_actual_uniform
    (Exp Log : E × E → E) {S T O O' K : Set (E × E)}
    (hS : IsOpen S) (hT : IsOpen T) (hO : IsOpen O)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hOT : O ⊆ T) (hO'T : O' ⊆ T)
    (hn : ∀ p ∈ O, Log p ≠ 0) (hn' : ∀ p ∈ O', Log p ≠ 0)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hKO : K ⊆ O)
    (hKrev : ∀ p ∈ K, (p.2,p.1) ∈ O')
    (w : E × E → E)
    (hrev : ∀ p ∈ K, Log (p.2,p.1) = -w p)
    (hrad : ∀ p ∈ K, fderiv ℝ (fun z => Log (p.1,z)) p.2 (w p) = Log p) :
    ∃ k > (0:ℝ), ∃ H ≥ (0:ℝ),
      (∀ p ∈ K, ∀ v : E,
        let e := radialLogDirection Log p.2 p.1
        let D := fderiv ℝ (radialLogDirection Log p.1) p.2
        ‖e‖ = 1 ∧ D e = 0 ∧ (⟪e,v⟫_ℝ = 0 → k*‖v‖ ≤ ‖D v‖)) ∧
      ∀ x z₀ : E, ∀ V : Set E, ∀ r : ℝ,
        Convex ℝ V → (x,z₀) ∈ K → (∀ y ∈ V, (x,y) ∈ K) →
        V ⊆ closedBall z₀ r →
        ∀ y ∈ V, ∀ z ∈ V,
          ‖radialLogDirection Log x y-radialLogDirection Log x z-
            fderiv ℝ (radialLogDirection Log x) z₀ (y-z)‖ ≤ H*r*‖y-z‖ := by
  let f := fun p : E × E => radialLogDirection Log p.1 p.2
  let D := plateActualSpatialD f
  let e := fun p : E × E => radialLogDirection Log p.2 p.1
  have hf : ContDiffOn ℝ ∞ f O :=
    radialLogDirection_smooth Log (hLog.mono hOT) hn
  have he : ContinuousOn e K :=
    ((radialLogDirection_smooth Log (hLog.mono hO'T) hn').continuousOn.comp
      (continuous_snd.prodMk continuous_fst).continuousOn hKrev)
  have hD : ContinuousOn D K := by
    have hh : ContDiffOn ℝ ∞ D O :=
      ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
        (ContinuousLinearMap.inr ℝ E E)).contDiff.comp_contDiffOn
        (hf.fderiv_of_isOpen hO (by simp))
    exact hh.continuousOn.mono hKO
  have hDer (p : E × E) (hp : p ∈ K) :
      D p = fderiv ℝ (radialLogDirection Log p.1) p.2 := by
    exact (plateActualSpatialD_deriv f hO hf (hKO hp)).fderiv.symm
  have hu : ∀ p ∈ K, ‖e p‖ = 1 :=
    fun p hp => radialLogDirection_norm Log p.2 p.1 (hn' _ (hKrev p hp))
  have hk : ∀ p ∈ K, LinearMap.ker (D p).toLinearMap = ℝ ∙ e p := by
    intro p hp
    rw [hDer p hp]
    exact radialLog_reverse_kernel Exp Log hS hT hExp hLog hr
      p.1 p.2 (w p) (hOT (hKO hp)) (hn p (hKO hp)) (hn' _ (hKrev p hp))
      (hrev p hp) (hrad p hp)
  obtain ⟨k,hk0,hbound⟩ := radial_uniform_transverse hK D e hD he hu hk
  obtain ⟨H,hH,hTaylor⟩ := plateActualFrozen_log_error f hO hf hK hcK hKO
  refine ⟨k,hk0,H,hH,?_,?_⟩
  · intro p hp v
    have hker : e p ∈ LinearMap.ker (D p).toLinearMap := by
      rw [hk p hp]
      exact Submodule.mem_span_singleton_self _
    have hz : D p (e p) = 0 := hker
    rw [hDer p hp] at hz
    exact ⟨hu p hp,hz,fun h => by simpa [hDer p hp] using hbound p hp v h⟩
  · intro x z₀ V r hV hz₀ hdom hball y hy z hz
    have h := hTaylor x z₀ V r hV hz₀ hdom hball y hy z hz
    simpa [f,← hDer (x,z₀) hz₀] using h

/-- Actual rescaled straight-tube conclusion with the common witness.
All analytic inputs of the elementary Taylor contact lemma are obtained
from the real normalization derivative, compact smoothness, and true
reverse/radial identities. -/
theorem radialMiddle_actual_contact_of_uniform
    (Log : E × E → E) {K : Set (E × E)}
    {k H : ℝ} (hk : 0 < k) (hH : 0 ≤ H)
    (hgeom : ∀ p ∈ K, ∀ v : E,
      let e := radialLogDirection Log p.2 p.1
      let D := fderiv ℝ (radialLogDirection Log p.1) p.2
      ‖e‖ = 1 ∧ D e = 0 ∧ (⟪e,v⟫_ℝ = 0 → k*‖v‖ ≤ ‖D v‖))
    (hTaylor : ∀ x z₀ : E, ∀ V : Set E, ∀ r : ℝ,
      Convex ℝ V → (x,z₀) ∈ K → (∀ y ∈ V, (x,y) ∈ K) →
      V ⊆ closedBall z₀ r →
      ∀ y ∈ V, ∀ z ∈ V,
        ‖radialLogDirection Log x y-radialLogDirection Log x z-
          fderiv ℝ (radialLogDirection Log x) z₀ (y-z)‖ ≤ H*r*‖y-z‖)
    (x z₀ z z' : E) (V : Set E)
    (hV : Convex ℝ V) (hz₀ : z₀ ∈ V)
    (hdom : ∀ y ∈ V, (x,y) ∈ K)
    (hz : z ∈ V) (hz' : z' ∈ V)
    {R A B C D₀ : ℝ} (hR : 1 ≤ R) (hmargin : B ≤ 2*A) (hD₀ : 0 ≤ D₀)
    (hball : V ⊆ closedBall z₀ (D₀*R^(-A)))
    (hclose : ‖radialLogDirection Log x z-radialLogDirection Log x z'‖ ≤ C*R^(-B)) :
    ‖radialMiddlePerp (radialLogDirection Log z₀ x) (R^A • z) -
      radialMiddlePerp (radialLogDirection Log z₀ x) (R^A • z')‖ ≤
        ((C+2*(H*D₀^2))/k)*R^(A-B) := by
  let e := radialLogDirection Log z₀ x
  let D := fderiv ℝ (radialLogDirection Log x) z₀
  have hg := hgeom (x,z₀) (hdom z₀ hz₀)
  have hTaylor' (y : E) (hy : y ∈ V) :
      ‖radialLogDirection Log x y-radialLogDirection Log x z₀-D (y-z₀)‖ ≤
        (H*D₀^2)*R^(-2*A) := by
    have hh := hTaylor x z₀ V (D₀*R^(-A)) hV (hdom z₀ hz₀) hdom hball y hy z₀ hz₀
    have hd : ‖y-z₀‖ ≤ D₀*R^(-A) := by simpa [mem_closedBall,dist_eq_norm] using hball hy
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    calc
      _ ≤ H*(D₀*R^(-A))*‖y-z₀‖ := hh
      _ ≤ H*(D₀*R^(-A))*(D₀*R^(-A)) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by
        rw [show -2*A = -A+-A by ring,Real.rpow_add hR0]
        ring
  exact radialMiddleTaylor_contact (radialLogDirection Log x) D e z₀ z z'
    (hg 0).1 (hg 0).2.1 hR hmargin hk (by positivity) (fun v => (hg v).2.2)
    (hTaylor' z hz) (hTaylor' z' hz') hclose

end
end Falconer
