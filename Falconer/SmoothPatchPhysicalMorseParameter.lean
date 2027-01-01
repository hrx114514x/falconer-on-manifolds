import Falconer.ActualRetainedUniformParallel
import Falconer.ActualIntrinsicInversePartition

open Set Metric MeasureTheory ChartedSpace
open scoped InnerProductSpace ENNReal Manifold
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual ordered physical pair expressed in the common normalized
Morse parameter; there is no measurable choice of a chord direction. -/
noncomputable def smoothPatchPhysicalMorseParameter (a : ℝ) (p : E × E) : FixedFrameMorseParameter E :=
  (a,(a⁻¹ • p.1,‖a⁻¹ • (p.2-p.1)‖,radialNormalize (a⁻¹ • (p.2-p.1))))

theorem smoothPatchPhysicalMorseParameter_measurable (a : ℝ) :
    Measurable (smoothPatchPhysicalMorseParameter (E := E) a) := by
  let v := fun p : E × E => a⁻¹ • (p.2-p.1)
  have hv : Continuous v := (continuous_snd.sub continuous_fst).const_smul _
  have hn : Measurable (fun p : E × E => radialNormalize (v p)) := by
    unfold radialNormalize
    exact hv.norm.measurable.inv.smul hv.measurable
  exact measurable_const.prodMk ((continuous_fst.const_smul _).measurable.prodMk (hv.norm.measurable.prodMk hn))

theorem smoothPatchPhysicalMorseParameter_endpoints
    (a : ℝ) (ha : 0 < a) (x y : E) (hne : x ≠ y) :
    let p := smoothPatchPhysicalMorseParameter a (x,y)
    p.1 = a ∧ 0 < p.2.2.1 ∧ ‖p.2.2.2‖ = 1 ∧
      a • p.2.1 = x ∧ a • (p.2.1+p.2.2.1 • p.2.2.2) = y := by
  let v := a⁻¹ • (y-x)
  have hv : v ≠ 0 := by
    exact smul_ne_zero (inv_ne_zero ha.ne') (sub_ne_zero.mpr hne.symm)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : ‖v‖ • radialNormalize v = v := by
    unfold radialNormalize
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  change a = a ∧ 0 < ‖v‖ ∧ ‖radialNormalize v‖ = 1 ∧
    a • (a⁻¹ • x) = x ∧ a • (a⁻¹ • x+‖v‖ • radialNormalize v) = y
  refine ⟨rfl,hn,norm_radialNormalize_of_ne_zero _ hv,?_,?_⟩
  · rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  · rw [he,show a⁻¹ • x+v = a⁻¹ • y by dsimp [v]; rw [smul_sub]; abel,
      smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

theorem smoothPatchPhysicalMorseParameter_mem
    (a : ℝ) (ha : 0 < a) (r : ℝ) (x y : E)
    (hx : x ∈ closedBall (0:E) (a*r)) (hy : y ∈ closedBall (0:E) (a*r)) (hne : x ≠ y) :
    (smoothPatchPhysicalMorseParameter a (x,y)).2 ∈
      retainedCompactSegments (closedBall (0:E) r) (2*r) := by
  let p := smoothPatchPhysicalMorseParameter a (x,y)
  obtain ⟨_,hℓ,hv,he₁,he₂⟩ := smoothPatchPhysicalMorseParameter_endpoints a ha x y hne
  have hx' : ‖p.2.1‖ ≤ r := by
    have hxnorm : ‖x‖ ≤ a*r := by simpa [mem_closedBall,dist_zero_right] using hx
    rw [←he₁,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hxnorm
    exact le_of_mul_le_mul_left hxnorm ha
  have hy' : ‖p.2.1+p.2.2.1 • p.2.2.2‖ ≤ r := by
    have hynorm : ‖y‖ ≤ a*r := by simpa [mem_closedBall,dist_zero_right] using hy
    rw [←he₂,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hynorm
    exact le_of_mul_le_mul_left hynorm ha
  have hb : p.2.2.1 ≤ 2*r := by
    have hh := norm_sub_le (p.2.1+p.2.2.1 • p.2.2.2) p.2.1
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ,hv,mul_one] at hh
    linarith
  refine ⟨⟨?_,⟨⟨hℓ.le,hb⟩,?_⟩⟩,?_⟩
  · simpa [mem_closedBall,dist_zero_right] using hx'
  · simpa [mem_sphere,dist_zero_right] using hv
  · simpa [mem_closedBall,dist_zero_right] using hy'


/-- The canonical parameter of the original ordered physical points
carries precisely their intrinsic path infimum, not a substitute
distance. -/
theorem smoothPatchPhysicalMorseParameter_distance
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    (Q : M → E → ℝ) (scale : ℝ) (z : M)
    (a : ℝ) (ha : 0<a) (x y : E) (hne : x≠y) :
    actualIntrinsicZoomDistance Q scale z (smoothPatchPhysicalMorseParameter a (x,y)) =
      sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm x)
        ((chartAt E z).symm y) => scale * path.length) '' univ) := by
  obtain ⟨h₀,_,_,h₁,h₂⟩ := smoothPatchPhysicalMorseParameter_endpoints a ha x y hne
  unfold actualIntrinsicZoomDistance
  rw [h₀,h₁,h₂]

end Falconer
