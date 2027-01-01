import Falconer.ActualLiteralOuterClassGeometryPacket
open Set
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d:ℕ}

private theorem fullAnchorTests_eq_of_fields {I:Type*} (A B:FullAnchorTests I E)
    (hg:A.good=B.good) (hr:A.radius=B.radius) : A=B := by
  cases A
  cases B
  cases hg
  cases hr
  rfl

/-- The unused projection-index part of the parallel family can be
replaced by the full sphere. This does not alter a single actual
mixed test or mixed radius. Hence the realized full test can be
used by the literal suffix theorem requiring all PT radii. -/
theorem suffixMixedTests_parallel_radius_exact
    (PT T : FullAnchorTests (SuffixAnchorIndex d) E) (R σ c:ℝ)
    (hF:∀ j,(suffixMixedTests PT T).radius j=suffixProjectionRadius R σ c j)
    (hT:∀ j,T.radius j=suffixProjectionRadius R σ c j) :
    ∃ PT' : FullAnchorTests (SuffixAnchorIndex d) E,
      (∀ j,PT'.radius j=suffixProjectionRadius R σ c j) ∧
      suffixMixedTests PT' T=suffixMixedTests PT T ∧
      (∀ n j,j.1.2.2=false→PT'.good n j=PT.good n j) := by
  have hP (j:SuffixAnchorIndex d) (hj:j.1.2.2=false) : PT.radius j=suffixProjectionRadius R σ c j := by
    simpa [suffixMixedTests,hj] using hF j
  let PT' : FullAnchorTests (SuffixAnchorIndex d) E := {
    good := fun n j=>if j.1.2.2 then univ else PT.good n j
    radius := suffixProjectionRadius R σ c
    radius_pos := fun j=>hT j ▸ T.radius_pos j
    antipodal := by
      intro n j w
      cases hj:j.1.2.2 <;> simp [hj,PT.antipodal]
    buffer := by
      intro n j w v hv hw
      cases hj:j.1.2.2
      · simp only [hj,Bool.false_eq_true,if_false] at hv ⊢
        exact PT.buffer n j w v hv (by simpa only [hP j hj] using hw)
      · simp [hj]
  }
  refine ⟨PT',fun _=>rfl,?_,?_⟩
  · apply fullAnchorTests_eq_of_fields
    · funext n j
      cases hj:j.1.2.2 <;> simp [PT',suffixMixedTests,hj]
    · funext j
      rw [hF]
      exact suffixMixed_radius_actual PT' T R σ c (fun _=>rfl) hT j
  · intro n j hj
    simp [PT',hj]
end
end Falconer
