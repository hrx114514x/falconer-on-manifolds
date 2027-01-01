import Falconer.ActualProjectionGoodSetMarkov

open Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The genuine common normalized phase outputs the exact two
covector assumptions used in the original projection Markov theorem,
at every original physical centre lying in the scaled compact patch.
The physical covector is taken from Φraw itself, not from a separate
angular model or an independently chosen direction. -/
theorem actual_projection_phase_covector_inputs
    (Ψ : ℝ×(E×E)→ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U)
    (hunit : ∀ w:E, ‖w‖=1 → w∈O)
    (ε : ℝ) (hε : 0<ε)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢU)))
    (hflat : ∀ w∈O, ∀ z∈U, Ψ (0,(w,z))=⟪z,radialNormalize w⟫_ℝ) :
    ∃ δ>0, δ≤ε ∧ ∀ a, 0<a → a≤δ/2 →
      ∀ (Φ : E×E→ℝ) (V : Set E), IsOpen V →
      (∀ w∈O, ∀ x∈V, Φ (w,x)=a*Ψ (a,(w,a⁻¹ • x))) →
      ∀ x∈V, a⁻¹ • x∈Z →
      let B := fun w : DirectionSphere E =>
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => Φ ((w:E),y)) x)
      (∀ w, 1/2≤‖B w‖ ∧ ‖B w‖≤3/2) ∧
      (∀ w v, dist w v≤2*dist (radialNormalize (B w)) (radialNormalize (B v))) := by
  obtain ⟨δ,hδ,hδε,H⟩ := actualScaledCovectorVector_uniform_direction Ψ O U Z hO hU hZ hZU
    hunit ε hε hΨ hflat
  refine ⟨δ,hδ,hδε,?_⟩
  intro a ha haδ Φ V hV hΦ x hx hz
  have haε : a<ε := by linarith
  have haI : a∈Icc (-(δ/2)) (δ/2) := ⟨by linarith,haδ⟩
  let z := a⁻¹ • x
  let B := fun w : DirectionSphere E =>
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => Φ ((w:E),y)) x)
  have hB (w : DirectionSphere E) : B w=actualScaledCovectorVector Ψ (a,((w:E),z)) := by
    dsimp [B,z]
    rw [actualScaledCovectorVector_physical Ψ Φ O U V hO hU hV a ha ε haε hΨ hΦ
      (w:E) x (hunit _ (mem_sphere_zero_iff_norm.mp w.property)) hx (hZU hz)]
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
    ext y
    simp [InnerProductSpace.toDual_apply]
  obtain ⟨Hmag,Hinv⟩ := H a haI z hz
  dsimp only
  constructor
  · intro w
    change 1/2≤‖B w‖ ∧ ‖B w‖≤3/2
    rw [hB]
    exact Hmag w (mem_sphere_zero_iff_norm.mp w.property)
  · intro w v
    change dist (w:E) (v:E)≤2*dist (radialNormalize (B w)) (radialNormalize (B v))
    rw [hB,hB]
    exact Hinv w v (mem_sphere_zero_iff_norm.mp w.property) (mem_sphere_zero_iff_norm.mp v.property)

end
end Falconer
