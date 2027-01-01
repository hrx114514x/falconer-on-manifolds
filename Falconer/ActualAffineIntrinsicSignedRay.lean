import Falconer.ActualAffineIntrinsicCalibration
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace ContDiff Topology BigOperators
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
theorem intrinsic_affine_scaled_length_infimum_eq_signed_ray
    {Q : M → E → ℝ} {z : M} (o:E) (L:E≃L[ℝ] E) {R r m scale : ℝ}
    (hm : 0 ≤ m) (hs : 0 < scale)
    (hR : (fun u:E=>o+L u) '' closedBall (0:E) R ⊆ (chartAt E z).target)
    {G : E → E →L[ℝ] E} {T : E → E} {φ : E → ℝ}
    (hG : ContinuousOn G ((fun u:E=>o+L u) '' closedBall (0:E) R))
    (hG' : ContinuousOn (actualMetricAffinePullback G o L) (closedBall (0:E) R))
    (hT : ContinuousOn T (closedBall (0:E) R))
    (hφ : ∀ u ∈ closedBall (0:E) R, HasFDerivAt φ (innerSL ℝ (actualMetricAffinePullback G o L u (T u))) u)
    (hp : ∀ u ∈ closedBall (0:E) R, ∀ v ≠ 0, 0 < ⟪actualMetricAffinePullback G o L u v,v⟫_ℝ)
    (hsy : ∀ u ∈ closedBall (0:E) R, ∀ v w, ⟪actualMetricAffinePullback G o L u v,w⟫_ℝ = ⟪actualMetricAffinePullback G o L u w,v⟫_ℝ)
    (hu : ∀ u ∈ closedBall (0:E) R, ⟪actualMetricAffinePullback G o L u (T u),T u⟫_ℝ = 1)
    (hlow : ∀ u ∈ closedBall (0:E) R, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed (actualMetricAffinePullback G o L) u v)
    (hpull : ∀ u ∈ (fun u:E=>o+L u) '' closedBall (0:E) R, ∀ v : E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    {c V : ℝ → E} {a b : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I)
    (hflow : ∀ t ∈ I, c t ∈ closedBall (0:E) R ∧
      ContDiffAt ℝ 1 c t ∧ HasDerivAt c (V t) t ∧ ⟪actualMetricAffinePullback G o L (c t) (V t),V t⟫_ℝ = 1)
    (hstart : c a ∈ ball (0:E) R) (hsmall : ‖c a‖ ≤ r)
    (hmargin : |b-a| ≤ m*(R-r)) (hφa : φ (c a) = a) (hφb : φ (c b) = b) :
    sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+L (c a)))
      ((chartAt E z).symm (o+L (c b))) ↦ scale * P.length) '' univ) = |b-a| := by
  let α : ℝ → ℝ := fun s ↦ a + s*(b-a)
  let γ := c ∘ α
  have hα : ContDiff ℝ 1 α := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hdα (s : ℝ) : HasDerivAt α (b-a) s := by
    change HasDerivAt (fun t ↦ a + t*(b-a)) (b-a) s
    simpa only [id_eq,one_mul] using (((hasDerivAt_id s).mul_const (b-a)).const_add a)
  have hmI (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : α s ∈ I := by
    have hh := hI ha hb (sub_nonneg.mpr hs'.2) hs'.1 (sub_add_cancel (1:ℝ) s)
    have he : (1-s) • a + s • b = α s := by
      change (1-s)*a + s*b = a + s*(b-a)
      ring
    rwa [he] at hh
  have hmap : MapsTo γ (Icc 0 1) (closedBall (0:E) R) :=
    fun s hs' ↦ (hflow _ (hmI s hs')).1
  have hγ (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 γ s :=
    (hflow _ (hmI s hs')).2.1.comp s hα.contDiffAt
  have hg0 : γ 0 = c a := by simp [γ,α]
  have hg1 : γ 1 = c b := by simp [γ,α]
  have hlen : (∫ t in (0:ℝ)..1, coordinateMetricSpeed (actualMetricAffinePullback G o L) (γ t) (deriv γ t)) = |b-a| := by
    have heq (s : ℝ) (hs' : s ∈ uIcc (0:ℝ) 1) :
        coordinateMetricSpeed (actualMetricAffinePullback G o L) (γ s) (deriv γ s) = |b-a| := by
      rw [uIcc_of_le zero_le_one] at hs'
      have hf := hflow _ (hmI s hs')
      have hd : HasDerivAt γ ((b-a) • V (α s)) s := hf.2.2.1.scomp s (hdα s)
      rw [hd.deriv,coordinateMetricSpeed_smul]
      change |b-a| * Real.sqrt ⟪actualMetricAffinePullback G o L (c (α s)) (V (α s)),V (α s)⟫_ℝ = _
      rw [hf.2.2.2,Real.sqrt_one,mul_one]
    rw [intervalIntegral.integral_congr heq,intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hh := intrinsic_affine_scaled_length_infimum_eq_phase o L hm hs hR hG hG' hT hφ hp hsy hu hlow hpull
    hmap hγ (hg0.symm ▸ hstart) (hg0.symm ▸ hsmall)
    (by simpa only [hg0,hg1,hφa,hφb] using hmargin)
    (by simpa only [hg0,hg1,hφa,hφb] using hlen)
  let cost : E → E → ℝ := fun x y ↦ sInf ((fun P : IntrinsicPiecewisePath Q
    ((chartAt E z).symm (o+L x)) ((chartAt E z).symm (o+L y)) ↦ scale * P.length) '' univ)
  change cost (γ 0) (γ 1) = _ at hh
  change cost (c a) (c b) = _
  simpa only [hg0,hg1,hφa,hφb] using hh


end
end Falconer
