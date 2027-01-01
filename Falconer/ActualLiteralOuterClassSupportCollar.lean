import Falconer.ActualLiteralTwoOuterClassesCut
import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualSuffixCubeGeometry
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Every exact occupied class leaf meets the original marginal
support. Hence the full literal canonical class support, not just
almost every point, is confined to the original compact ball enlarged
by one terminal cell diameter. -/
theorem actualLiteral_outerClass_support_collar
    {d N:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ:Measure E) (A:Set E) (hμA:μ Aᶜ=0) (x₀:E) (r:ℝ)
    (hA:A⊆closedBall x₀ r)
    (P:ActualLiteralOuterClasses E d N) (s err lam κ:ℝ)
    (hP:P.Good b o C μ s err lam κ) :
    ∀ t∈P.ids,literalCanonicalClassSupport b o C (P.leaves t)⊆
      closedBall x₀ (r+Real.sqrt d*C.side/(2:ℝ)^N) := by
  classical
  intro t ht x hx
  obtain ⟨_,_,_,hC⟩ := hP
  obtain ⟨_,_,_,_,_,_,_,_,hlow,_,_,_,_⟩ := hC t ht
  let ρ:=chargedOriginalClassLaw μ (P.X t)
  have hρac : ρ≪μ := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hρA : ρ Aᶜ=0 := hρac hμA
  change nearShellCoordinates b o x∈C.gridLeafUnion (P.leaves t) at hx
  obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hx
  have hxl' : x∈suffixPhysicalCube b o (C.descend l.val) := hxl
  have hmass : 0<ρ (suffixPhysicalCube b o (C.descend l.val)) := by
    apply (ENNReal.ofReal_pos.mpr (show 0<((2:ℝ)^N)^(-P.m t N-err) by positivity)).trans_le
    apply hlow N le_rfl l.val l.property
    exact ⟨l,hl,List.take_of_length_le (le_of_eq l.property)⟩
  have hex : ∃ y∈suffixPhysicalCube b o (C.descend l.val),y∈A := by
    by_contra! hn
    have hsub : suffixPhysicalCube b o (C.descend l.val)⊆Aᶜ := fun y hy=>hn y hy
    exact hmass.ne' (measure_mono_null hsub hρA)
  obtain ⟨y,hy,hyA⟩:=hex
  have hxy := suffixPhysicalCube_diam b o (C.descend l.val) hxl' hy
  rw [FrostmanCube.descend_side,l.property,←mul_div_assoc] at hxy
  have hyx := mem_closedBall.mp (hA hyA)
  exact mem_closedBall.mpr ((dist_triangle x y x₀).trans (by linarith))
end
end Falconer
