import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualLiteralDirectConversion
import Falconer.ActualLiteralBorelRoot
open Set MeasureTheory Metric
open scoped ContDiff
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N:ℕ}

/-- All true class points and all original occupied prefix centres
are in the fixed phase collar, because the entire half-open
original root was chosen inside the much smaller physical ball. -/
theorem actualLiteral_root_normalized_geometry
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (e:ℝ) (he:0<e) (hroot:suffixPhysicalCube b o C⊆closedBall (0:E) (e/160))
    (leaves:Finset (FrostmanCube.GridLeaf d N)) :
    (∀ x∈literalCanonicalClassSupport b o C leaves,
      literalPhysicalNormalize e he.ne' x∈closedBall (0:E) (1/10)) ∧
    (∀ p≤N,∀ j:bCanonicalOccupiedPrefixes leaves p,
      e⁻¹ • suffixPhysicalCentre b o (C.descend j.val)∈closedBall (0:E) (1/10)) := by
  have H (x:E) (hx:x∈suffixPhysicalCube b o C) : e⁻¹ • x∈closedBall (0:E) (1/10) := by
    have hh:‖x‖≤e/160:=by simpa [mem_closedBall,dist_zero_right] using hroot hx
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
    have hk := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr he.le)
    have heq:e⁻¹*(e/160)=1/160:=by field_simp
    rw [heq] at hk
    linarith
  refine ⟨?_,?_⟩
  · intro x hx
    change (0:E)+e⁻¹ • x∈closedBall (0:E) (1/10)
    rw [zero_add]
    change nearShellCoordinates b o x∈C.gridLeafUnion leaves at hx
    obtain ⟨l,hl,hxl⟩:=mem_iUnion₂.mp hx
    exact H x (C.descend_subset l.val hxl)
  · intro p hp j
    exact H _ (C.descend_subset j.val (suffixPhysicalCentre_mem b o _))

/-- The actual raw phase on this root gives a total Borel endpoint
phase with its true normalized relation everywhere that could
matter to the literal original classes and prefix tests. -/
theorem actualLiteral_root_same_phase
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (e:ℝ) (he:0<e)
    (O:Set E) (hO:IsOpen O) (hunit:∀ w:E,‖w‖=1→w∈O)
    (hroot:suffixPhysicalCube b o C⊆closedBall (0:E) (e/160))
    (Φraw Φ:E×E→ℝ) (hEq:EqOn Φ Φraw (O×ˢball (0:E) (9*(e/80))))
    (hΦraw:ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*(e/80))))
    (Ψ:ℝ×(E×E)→ℝ)
    (hNorm:∀ w x,w∈O→x∈ball (0:E) (9*(e/80))→Φraw (w,x)=e*Ψ (e,(w,e⁻¹ • x)))
    (leaves:Finset (FrostmanCube.GridLeaf d N)) :
    ContDiffOn ℝ ∞ Φ (O×ˢball (0:E) (9*(e/80))) ∧
    (∀ w:DirectionSphere E,∀ x∈literalCanonicalClassSupport b o C leaves,
      Φ (w,x)=e*Ψ (e,(w,literalPhysicalNormalize e he.ne' x))) := by
  refine ⟨hΦraw.congr hEq,?_⟩
  intro w x hx
  have hxroot:x∈suffixPhysicalCube b o C:=by
    change nearShellCoordinates b o x∈C.gridLeafUnion leaves at hx
    obtain ⟨l,hl,hxl⟩:=mem_iUnion₂.mp hx
    exact C.descend_subset l.val hxl
  have hxnorm:‖x‖≤e/160:=by simpa [mem_closedBall,dist_zero_right] using hroot hxroot
  have hxball:x∈ball (0:E) (9*(e/80)):=by
    rw [mem_ball,dist_zero_right]
    linarith
  have hw: (w:E)∈O:=hunit w (by simpa [mem_sphere,dist_zero_right] using w.property)
  rw [hEq ⟨hw,hxball⟩,hNorm _ _ hw hxball]
  change e*Ψ (e,(w,e⁻¹ • x))=e*Ψ (e,(w,(0:E)+e⁻¹ • x))
  rw [zero_add]
end
end Falconer
