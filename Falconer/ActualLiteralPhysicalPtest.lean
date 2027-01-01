import Falconer.ActualLiteralBorelRoot
import Falconer.ActualNamedABorelDistance
import Falconer.ActualLiteralHighGeometryPacket
open Set MeasureTheory Metric ChartedSpace
open scoped Manifold ENNReal
namespace Falconer
noncomputable section
variable {E M:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]

/-- Actual physical subfamily of the fixed compact A test family.
The phase and original rule are chosen before the smaller local
chart, while this restriction retains just the literal normalized
pairs with physical endpoints inside that chart. -/
def actualLiteralPhysicalPtest (Ptest:Set (ℝ×ℝ×E×E)) (e Rloc:ℝ) (Z:Set E) :
    Set (ℝ×ℝ×E×E) :=
  {p | p∈Ptest ∧ p.1=e ∧
    ∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
      p.1 • (p.2.2.1+p.2.1 • u)∈Z ∧
      p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))∈Z ∧
      p.1 • (p.2.2.1+p.2.1 • u)≠p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))}

theorem actualLiteralPhysicalPtest_mem (Ptest:Set (ℝ×ℝ×E×E)) (e Rloc:ℝ) (Z:Set E)
    (p:ℝ×ℝ×E×E) (hp:p∈Ptest) (he:p.1=e) (hp₁:0<p.1) (hp₂:0<p.2.1)
    (hgeom:∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
      actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne' u∈Z ∧
      actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne' v∈Z ∧
      actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne' u≠actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne' v) :
    p∈actualLiteralPhysicalPtest Ptest e Rloc Z := by
  refine ⟨hp,he,?_⟩
  intro u hu v hv
  simpa only [actualLowPhysicalLeftCoord_apply,actualLowPhysicalRightCoord_apply] using hgeom u hu v hv

/-- Actual intrinsic affine path metric at canonical original
physical endpoints agrees with its Borel parameter representative,
on the exact chosen physical family. Thus raw off-chart infimum
measurability is never needed for the A rule. -/
theorem ActualNamedAHighRule.affine_borel
    (n j:ℕ) (ε d₀ Cinv Cgeom:ℝ)
    (N:ℕ) (e:Fin N→E) (T:Fin N→EuclideanSpace ℝ (Fin n)→ₗᵢ[ℝ] E)
    (S:Fin N→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin n))))
    (η:Fin N→E→ℝ) (L:Fin N→(ℝ×EuclideanSpace ℝ (Fin n))≃L[ℝ] E)
    (Md:ℝ) (w₀:FixedFrameMorseParameter E→E) (Φ:ℝ→E×E→ℝ)
    (Ptest:Set (ℝ×ℝ×E×E)) (K:Set (FixedFrameSegment E)) (Rloc:ℝ)
    (Q:M→E→ℝ) (scale:ℝ) (z:M) (o:E) (Lnorm:E≃L[ℝ] E)
    (D:E×E→ℝ) (Z:Set E) (a:ℝ)
    (hA:ActualNamedAHighRule n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ
      (actualAffineIntrinsicZoomDistance Q scale z o Lnorm) Ptest K Rloc)
    (hD:∀ x∈Z,∀ y∈Z,D (x,y)=sInf ((fun path:IntrinsicPiecewisePath Q
      ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ)) :
    ActualNamedAHighRule n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ
      (actualLiteralBorelFrameDistance D) (actualLiteralPhysicalPtest Ptest a Rloc Z) K Rloc := by
  apply ActualNamedAHighRule.restrict_distance n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ
    (actualAffineIntrinsicZoomDistance Q scale z o Lnorm) (actualLiteralBorelFrameDistance D)
    Ptest _ K Rloc hA (fun _ hp=>hp.1)
  intro p hp hp₁ hpε hp₂ u hu v hv hK
  obtain ⟨hx,hy,hne⟩ := hp.2.2 u hu v hv
  rw [smoothPatch_shellCellFrame_eq_physical p u v hp₁ hp₂,actualLiteralBorelFrameDistance_canonical D p.1 hp₁ _ _ hne]
  obtain ⟨h₁,_,_,h₂,h₃⟩ := smoothPatchPhysicalMorseParameter_endpoints p.1 hp₁ _ _ hne
  unfold actualAffineIntrinsicZoomDistance
  rw [h₁,h₂,h₃]
  exact (hD _ hx _ hy).symm
end
end Falconer
