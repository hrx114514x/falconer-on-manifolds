import Falconer.PlateActualGridBand
import Falconer.SmoothPatchLogBounds

/-! All fixed grid constants from a true compact collar, allowing the
ambient Hilbert norm and coordinate maximum norm to differ. -/
open Set Metric
open scoped ContDiff
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

theorem plateGridLog_ambient_uniform {d : ℕ}
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hLog : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U)
    (hbox : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, (coord.symm x,coord.symm y) ∈ K) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ‖Log (coord.symm x,coord.symm y)‖ ≤ M) ∧
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
          L*max (dist x x') (dist y y')) := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hLog.continuousOn.mono hsub)
  obtain ⟨L,hL,hLip⟩ := smoothPatch_joint_lipschitz_on Log hU hLog hK hcK hsub
  let A := ‖coord.symm.toContinuousLinearMap‖
  refine ⟨max 0 M,L*A,le_max_left _ _,by dsimp [A]; positivity,?_,?_⟩
  · intro x hx y hy
    exact (hM _ (hbox x hx y hy)).trans (le_max_right _ _)
  · intro H x hx y hy x' hx' y' hy'
    have hcoord (q q' : Fin d → ℝ) : dist (coord.symm q) (coord.symm q') ≤ A*dist q q' := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact coord.symm.toContinuousLinearMap.le_opNorm _
    have hdist : dist (coord.symm x,coord.symm y) (coord.symm x',coord.symm y') ≤
        A*max (dist x x') (dist y y') := by
      rw [Prod.dist_eq]
      apply max_le
      · exact (hcoord x x').trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
      · exact (hcoord y y').trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    unfold plateGridLogNorm
    calc
      _ ≤ ‖Hᗮ.orthogonalProjection (Log (coord.symm x,coord.symm y)) -
            Hᗮ.orthogonalProjection (Log (coord.symm x',coord.symm y'))‖ := abs_norm_sub_norm_le _ _
      _ = ‖Hᗮ.orthogonalProjection (Log (coord.symm x,coord.symm y) -
            Log (coord.symm x',coord.symm y'))‖ := by rw [map_sub]
      _ ≤ ‖Log (coord.symm x,coord.symm y)-Log (coord.symm x',coord.symm y')‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by
            simpa only [one_mul] using (mul_le_mul_of_nonneg_right (Submodule.orthogonalProjection_norm_le Hᗮ) (norm_nonneg (Log (coord.symm x,coord.symm y)-Log (coord.symm x',coord.symm y')))))
      _ ≤ L*(A*max (dist x x') (dist y y')) := by
        rw [← dist_eq_norm]
        exact (hLip _ (hbox x hx y hy) _ (hbox x' hx' y' hy')).trans
          (mul_le_mul_of_nonneg_left hdist hL.le)
      _ = _ := by ring

/-- The small transverse-cover constant can be chosen once for both
all stages and all finite row certificate families. -/
theorem plateActualTransverse_choose_c (A M : ℝ) (hA : 0 ≤ A) (hM : 0 < M) :
    ∃ c > (0:ℝ), max 1 M*(A*c) ≤ 1/(4*(2*M+2)) := by
  let c := 1/(4*(2*M+2)*(max 1 M)*(max 1 A))
  have h₁ : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have h₂ : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
  have h₃ : 0 < 4*(2*M+2) := by positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  calc
    _ ≤ max 1 M*(max 1 A*c) := by gcongr; exact le_max_right _ _
    _ = _ := by dsimp [c]; field_simp [h₁.ne',h₂.ne',h₃.ne']; ring

end
end FrostmanCube
end Falconer
