import Falconer.ActualProjectionPhaseInputs
import Falconer.ActualSuffixTestMeasurability
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d:ℕ}

/-- Simultaneous actual covector estimates at every original descendant,
obtained from the same normalized phase, before selection of any anchors. -/
theorem actualLiteral_projection_geometry
    (Ψ : ℝ×(E×E)→ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U)
    (hunit : ∀ w:E, ‖w‖=1 → w∈O)
    (ε : ℝ) (hε : 0<ε)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢU)))
    (hflat : ∀ w∈O, ∀ z∈U, Ψ (0,(w,z))=⟪z,radialNormalize w⟫_ℝ) :
    ∃ δ>0, δ≤ε ∧ ∀ a, 0<a → a≤δ/2 →
    ∀ (Φ:E×E→ℝ) (V:Set E) (hV:IsOpen V)
    (hΦ:∀ w∈O,∀ x∈V,Φ (w,x)=a*Ψ (a,(w,a⁻¹ • x)))
    (hΦsmooth:ContDiffOn ℝ ∞ Φ (O×ˢV))
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (hroot:suffixPhysicalCube b o C⊆V)
    (hscaled:∀ x∈suffixPhysicalCube b o C,a⁻¹ • x∈Z)
    (j:SuffixAnchorIndex d),
    Continuous (suffixProjectionCovector Φ b o C j) ∧
      (∀ w, (1:ℝ)/2≤‖(InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)‖) ∧
      (∀ w u:DirectionSphere E, dist w u≤2*dist
        (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)))
        (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u)))) := by
  obtain ⟨δ,hδ,hδε,H⟩ := actual_projection_phase_covector_inputs Ψ O U Z hO hU hZ hZU hunit ε hε hΨ hflat
  refine ⟨δ,hδ,hδε,?_⟩
  intro a ha haδ Φ V hV hΦ hΦsmooth b o C hroot hscaled j
  let x := suffixPhysicalCentre b o (C.descend j.2)
  have hx : x∈suffixPhysicalCube b o C :=
    C.descend_subset j.2 (suffixPhysicalCentre_mem b o _)
  obtain ⟨hmag,hinv⟩ := H a ha haδ Φ V hV hΦ x (hroot hx) (hscaled x hx)
  exact ⟨suffixProjectionCovector_continuous_actual Φ b o C O V hO hV hroot hunit hΦsmooth j,
    fun w=>(hmag w).1,hinv⟩
end
end Falconer
