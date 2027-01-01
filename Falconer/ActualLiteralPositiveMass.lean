import Falconer.ActualLiteralNamedFullCarrier
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Actual named angular energy vanishes identically if either
original parent has zero measure, regardless of symbol or phase. -/
theorem shellNamedH_zero_of_parent_zero (μ ν : Measure E) (X Y : Set E)
    (M₁ M₂ : ℝ) (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (d : ℕ) (P R : ℝ) (h : μ X=0 ∨ ν Y=0) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R=0 := by
  rcases h with h|h
  · simp [shellNamedH,nearShellTransform,Measure.restrict_eq_zero.mpr h]
  · simp [shellNamedH,nearShellTransform,Measure.restrict_eq_zero.mpr h]

/-- Every strictly positive actual lifted energy has strictly positive
original parent masses, so the actual local B rule can continue.
A zero selected child already terminates its charge with the error. -/
theorem actualLiteralLifted_positive_parent_masses
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (u w : ActualLiteralLiftedEndpoint E V)
    (hH : 0<ctx.fullEnergy (.lifted a₀ t₀ a v i P Q u w)) :
    0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P) ∧
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q) := by
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  have hne : ¬(ctx.measure X=0 ∨ ctx.measure Y=0) := by
    intro h
    have H := shellNamedH_zero_of_parent_zero ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a)
      ctx.phase ctx.phase (u.symbol ctx a₀ t₀ a i) (w.symbol ctx a₀ t₀ a i) d ((2:ℝ)^a) ((2:ℝ)^v) h
    change 0<(shellNamedH ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a)
      ctx.phase ctx.phase (u.symbol ctx a₀ t₀ a i) (w.symbol ctx a₀ t₀ a i) d ((2:ℝ)^a) ((2:ℝ)^v)).toReal at hH
    rw [H,ENNReal.toReal_zero] at hH
    exact (lt_irrefl (0:ℝ)) hH
  have hX : ctx.measure.real X≠0 := fun h=>hne (Or.inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h))
  have hY : ctx.measure.real Y≠0 := fun h=>hne (Or.inr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h))
  exact ⟨lt_of_le_of_ne measureReal_nonneg hX.symm,lt_of_le_of_ne measureReal_nonneg hY.symm⟩


/-- The genuine positive distance state also vanishes when either
original physical parent has zero measure. The comapped original
endpoint measure, hence its whole tested collision law, is zero. -/
theorem suffixNamedD_zero_of_parent_zero
    (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (D : E×E→ℝ) (ρ : Measure E) (Cf M : ℝ)
    (h : ρ (SuffixParent b o C P)=0 ∨ ρ (SuffixParent b o C Q)=0) :
    suffixNamedD (N:=N) A q a t i b o C P Q F w D ρ Cf M=0 := by
  unfold suffixNamedD
  dsimp only
  rcases h with hp|hq
  · have H : ρ.comap ((↑):SuffixParent b o C P→E)=0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]
      simpa using hp
    simp [H,Measure.zero_prod]
  · have H : ρ.comap ((↑):SuffixParent b o C Q→E)=0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]
      simpa using hq
    simp [H,Measure.prod_zero]

/-- Any literal positive, raw angular, or persistent lifted state
whose original parent mass vanishes has exactly zero real energy. -/
theorem actualLiteralFull_zero_of_parent_zero
    (ctx : ActualLiteralNamedContext E d N) (x : ActualLiteralFullState E V d)
    (h : ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.1)=0 ∨
      ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.2)=0) :
    ctx.fullEnergy x=0 := by
  cases x with
  | raw x =>
    cases x with
    | positive a t i P Q =>
      exact suffixNamedD_zero_of_parent_zero (N:=N) ctx.profile ctx.q a t i ctx.basis ctx.origin ctx.cube P Q
        ctx.tests (ctx.directionOn P Q) ctx.distance ctx.measure ctx.cutoff (ctx.mass a) h
    | angular a₀ t₀ a v i P Q m₁ m₂ =>
      exact (congrArg ENNReal.toReal (shellNamedH_zero_of_parent_zero ctx.measure ctx.measure
        (SuffixParent ctx.basis ctx.origin ctx.cube P) (SuffixParent ctx.basis ctx.origin ctx.cube Q)
        (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase (ctx.angularSymbol a₀ t₀ a i m₁)
        (ctx.angularSymbol a₀ t₀ a i m₂) d ((2:ℝ)^a) ((2:ℝ)^v) h)).trans ENNReal.toReal_zero
  | lifted a₀ t₀ a v i P Q u w =>
    exact (congrArg ENNReal.toReal (shellNamedH_zero_of_parent_zero ctx.measure ctx.measure
      (SuffixParent ctx.basis ctx.origin ctx.cube P) (SuffixParent ctx.basis ctx.origin ctx.cube Q)
      (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase (u.symbol ctx a₀ t₀ a i) (w.symbol ctx a₀ t₀ a i)
       d ((2:ℝ)^a) ((2:ℝ)^v) h)).trans ENNReal.toReal_zero

theorem actualLiteralFull_positive_parent_masses
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (x : ActualLiteralFullState E V d) (hH : 0<ctx.fullEnergy x) :
    0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.1) ∧
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.2) := by
  have hne : ¬(ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.1)=0 ∨
      ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.2)=0) := by
    intro h
    rw [actualLiteralFull_zero_of_parent_zero ctx x h] at hH
    exact (lt_irrefl (0:ℝ)) hH
  have hX : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.1)≠0 :=
    fun h=>hne (Or.inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h))
  have hY : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.2)≠0 :=
    fun h=>hne (Or.inr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h))
  exact ⟨lt_of_le_of_ne measureReal_nonneg hX.symm,lt_of_le_of_ne measureReal_nonneg hY.symm⟩

end
end Falconer
