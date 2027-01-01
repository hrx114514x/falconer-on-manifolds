import Falconer.FixedFrameHessian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finitely many fixed frames cover all displacement directions. This
construction requires no compactness theorem for a space of frames. -/
open Set Metric
open scoped InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_transverse_euclidean_frame (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    (q : E) (hq : ‖q‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E,
      (∀ u, ⟪q,T u⟫_ℝ = 0) ∧ (∀ v, ⟪q,v⟫_ℝ = 0 → ∃ u, T u = v) := by
  have hq' : q ≠ 0 := by intro h; simp [h] at hq
  let W := (ℝ ∙ q)ᗮ
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hq'
  let T : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨T,fun u => ?_,fun v hv => ?_⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm u).property
  · let w : W := ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩
    refine ⟨b.repr w,?_⟩
    change (↑(b.repr.symm (b.repr w)) : E) = v
    rw [b.repr.symm_apply_apply]

/-- A finite covering by fixed pole and tangent frame patches. On a
slightly enlarged direction patch, both the flat Hessian and the moving
cap are controlled in its same fixed coordinate ball. -/
theorem exists_finite_fixed_direction_cover (n : ℕ)
    [Fact (Module.finrank ℝ E = n+1)] {η : ℝ} (hη : 0 < η) :
    ∃ (S : Finset (sphere (0 : E) 1))
      (T : sphere (0 : E) 1 → EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E)
      (R ρ : sphere (0 : E) 1 → ℝ),
      (∀ w : E, ‖w‖ = 1 → ∃ q ∈ S, w ∈ ball q.1 (ρ q / 2)) ∧
      ∀ q ∈ S, 0 < R q ∧ 0 < ρ q ∧
        (∀ u, ⟪q.1,T q u⟫_ℝ = 0) ∧ (∀ v, ⟪q.1,v⟫_ℝ = 0 → ∃ u, T q u = v) ∧
        ∀ θ ∈ ball q.1 (ρ q),
          (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R q),
            ‖fderiv ℝ (fixedFrameGradient q.1 (T q) θ) z + 1‖ < η) ∧
          (∀ w : E, ‖w‖ = 1 → ‖w-θ‖ ≤ ρ q →
            ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R q), gnomonicChart q.1 (T q) z = w) := by
  classical
  have hn (w : E) : w ∈ sphere (0 : E) 1 ↔ ‖w‖ = 1 := by rw [mem_sphere,dist_zero_right]
  choose T ho ht using fun q : sphere (0 : E) 1 =>
    exists_transverse_euclidean_frame n q.1 ((hn _).mp q.2)
  choose R hR ρ hρ hpatch using fun q : sphere (0 : E) 1 =>
    exists_fixedFrame_hessian_and_chord_patch q.1 (T q) ((hn _).mp q.2) (ho q) (ht q) hη
  have hcover : sphere (0 : E) 1 ⊆ ⋃ q : sphere (0 : E) 1, ball q.1 (ρ q / 2) := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball_self (half_pos (hρ _))⟩
  obtain ⟨S,hS⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun q : sphere (0 : E) 1 => ball q.1 (ρ q / 2)) (fun _ => isOpen_ball) hcover
  refine ⟨S,T,R,ρ,?_,fun q _ => ⟨hR q,hρ q,ho q,ht q,hpatch q⟩⟩
  intro w hw
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hS ((hn _).mpr hw))
  obtain ⟨hqS,hwq⟩ := mem_iUnion.mp hq
  exact ⟨q,hqS,hwq⟩

end Falconer
