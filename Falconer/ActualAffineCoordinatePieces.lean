import Falconer.ActualAffineMetricNormalization
import Falconer.IntrinsicChartSubset
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace ContDiff Topology BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The actual affine coordinate change is a global homeomorphism, not
a replacement of the manifold atlas. -/
def actualMetricAffineHomeomorph (o:E) (L:E≃L[ℝ] E) : E≃ₜ E where
  toFun := fun x=>o+L x
  invFun := fun x=>L.symm (x-o)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

theorem actualMetricAffinePullback_speed (G:E→E→L[ℝ] E) (o:E) (L:E≃L[ℝ] E) (x v:E) :
    coordinateMetricSpeed (actualMetricAffinePullback G o L) (L.symm (x-o)) (L.symm v)
      =coordinateMetricSpeed G x v := by
  unfold coordinateMetricSpeed
  rw [actualMetricAffinePullback_inner]
  simp

/-- Transport actual finite smooth coordinate pieces through the
inverse affine normalization, preserving cuts and exact derivatives. -/
def CoordinatePieces.affineNormalized {n : ℕ} {p : ℕ→E}
    (P : CoordinatePieces n p) (o:E) (L:E≃L[ℝ] E) :
    CoordinatePieces n (fun i=>L.symm (p i-o)) where
  a := P.a
  b := P.b
  γ := fun i t=>L.symm (P.γ i t-o)
  v := fun i t=>L.symm (P.v i t)
  ordered := P.ordered
  left := by intro i hi; rw [P.left i hi]
  right := by intro i hi; rw [P.right i hi]
  continuous := fun i hi=>L.symm.continuous.comp_continuousOn ((P.continuous i hi).sub continuousOn_const)
  velocity := fun i hi=>L.symm.continuous.comp_continuousOn (P.velocity i hi)
  deriv := by
    intro i hi t ht
    exact L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((P.deriv i hi t ht).sub_const o)

theorem CoordinatePieces.affineNormalized_cost {n : ℕ} {p : ℕ→E}
    (P : CoordinatePieces n p) (o:E) (L:E≃L[ℝ] E) (G:E→E→L[ℝ] E) :
    let C := P.affineNormalized o L
    (∑ i∈Finset.range n, ∫ t in C.a i..C.b i,coordinateMetricSpeed (actualMetricAffinePullback G o L) (C.γ i t) (C.v i t)) =
      ∑ i∈Finset.range n,∫ t in P.a i..P.b i,coordinateMetricSpeed G (P.γ i t) (P.v i t) := by
  dsimp [CoordinatePieces.affineNormalized]
  simp_rw [actualMetricAffinePullback_speed]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
def actualNormalizedPartialChart (z:M) (o:E) (L:E≃L[ℝ] E) : PartialHomeomorph M E :=
  (chartAt E z).trans (actualMetricAffineHomeomorph o L).symm.toPartialHomeomorph

theorem actualNormalizedPartialChart_apply (z:M) (o:E) (L:E≃L[ℝ] E) (x:M) :
    actualNormalizedPartialChart z o L x=L.symm (chartAt E z x-o) := rfl

theorem actualNormalizedPartialChart_symm_apply (z:M) (o:E) (L:E≃L[ℝ] E) (x:E) :
    (actualNormalizedPartialChart z o L).symm x=(chartAt E z).symm (o+L x) := rfl

theorem actualNormalizedPartialChart_target (z:M) (o:E) (L:E≃L[ℝ] E) (x:E) :
    x∈(actualNormalizedPartialChart z o L).target ↔ o+L x∈(chartAt E z).target := by
  unfold actualNormalizedPartialChart
  rw [PartialHomeomorph.trans_target]
  simp [actualMetricAffineHomeomorph,Homeomorph.toPartialHomeomorph_target]

/-- The prefix of an actual original manifold path in a normalized
affine chart has actual normalized coordinate pieces with identical
integrated metric cost, not an assumed transformed metric. -/
theorem IntrinsicPiecewisePath.affine_chart_prefix
    {Q:M→E→ℝ} {x y z:M} (P : IntrinsicPiecewisePath Q x y)
    (o:E) (L:E≃L[ℝ] E) {R c:ℝ} {G:E→E→L[ℝ] E} {scale:ℝ}
    (hs:0≤scale)
    (hR:(fun u:E=>o+L u) '' closedBall (0:E) R⊆(chartAt E z).target)
    (hc:c∈Icc (0:ℝ) 1)
    (hpre:MapsTo P.path (Icc 0 c) ((actualNormalizedPartialChart z o L).symm '' closedBall (0:E) R))
    (hpull : ∀ u∈(fun u:E=>o+L u) '' closedBall (0:E) R,∀ v:E,
      ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v)) :
    ∃ (n:ℕ) (p:ℕ→E) (C:CoordinatePieces n p),
      p 0=actualNormalizedPartialChart z o L (P.path 0) ∧
      p n=actualNormalizedPartialChart z o L (P.path c) ∧
      (∀ i<n,MapsTo (C.γ i) (Icc (C.a i) (C.b i)) (closedBall (0:E) R)) ∧
      (∑ i∈Finset.range n,∫ t in C.a i..C.b i,coordinateMetricSpeed (actualMetricAffinePullback G o L) (C.γ i t) (C.v i t))≤scale*P.length := by
  let K := (fun u:E=>o+L u) '' closedBall (0:E) R
  have hpre' : MapsTo P.path (Icc 0 c) ((chartAt E z).symm '' K) := by
    intro t ht
    obtain ⟨u,hu,he⟩ := hpre ht
    exact ⟨o+L u,⟨u,hu,rfl⟩,(actualNormalizedPartialChart_symm_apply z o L u).symm ▸ he⟩
  obtain ⟨n,p,C,h0,h1,hmap,hcost⟩ := P.chart_prefix_on hR hc hpre' hs hpull
  let C' := C.affineNormalized o L
  refine ⟨n,fun i=>L.symm (p i-o),C',?_,?_,?_,?_⟩
  · change L.symm (p 0-o)=_
    rw [h0,actualNormalizedPartialChart_apply]
  · change L.symm (p n-o)=_
    rw [h1,actualNormalizedPartialChart_apply]
  · intro i hi t ht
    obtain ⟨u,hu,he⟩ := hmap i hi ht
    change L.symm (C.γ i t-o)∈closedBall (0:E) R
    rw [←he]
    simpa using hu
  · rw [C.affineNormalized_cost o L G]
    exact hcost
end
end Falconer
