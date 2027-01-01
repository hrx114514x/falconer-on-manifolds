import Falconer.ActualShellNamedNear
import Falconer.ActualFarAngularInternalPairs

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- The exact raw four-transform edge inside the named far term,
with original physical child measures and no model division. -/
def shellNamedFarRawEdge (S : Set E) (F G : E≃ᵐ E) (μ ν : Measure E)
    (X Y : Set E) (Ψ : ℝ×(E×E)→ℝ) (a R : ℝ)
    (b₁ b₂ : E×E→ℂ) (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (i j : NearShellGridPair d) : ℂ :=
  actualGraphFourTransforms Ψ a R (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
    (shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i.1))
    (shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i.2))
    (shellGraphCellMeasure S F μ (nearShellCell b o₁ h X j.1))
    (shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y j.2))
    (fun _=>1)
    (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂)
    (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂)

/-- The actual named far term is exactly a finite sum of raw
four-transform edges divided by m², not an arbitrary assumed
oscillatory remainder. -/
theorem shellNamedFar_eq_raw_edges {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (a R m : ℝ) (hm : 0 < m)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) (h : ℝ) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ)) :
    let α := ((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)
    let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R
      (shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i.1))
      (shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i.2))
      (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/(m:ℂ)
    (∫ z, farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z) ∂actualGraphParameterMeasure α) =
      (∑ i∈s₁×ˢs₂, ∑ j∈(s₁×ˢs₂).filter (fun j=>¬ nearShellAdj b o₁ o₂ h k i j),
        shellNamedFarRawEdge S F G μ ν X Y Ψ a R b₁ b₂ b o₁ o₂ h i j)/(m:ℂ)^2 := by
  dsimp only
  let α := ((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)
  let σ := actualGraphParameterMeasure α
  letI : IsFiniteMeasure σ := actualGraphParameterMeasure_finite α
  let μi := fun i => shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i)
  let νi := fun i => shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i)
  let u := shellGraphCellSymbol S F b₁
  let v := shellGraphCellSymbol S G b₂
  have hu := shellGraphCellSymbol_measurable S F b₁ hb₁
  have hv := shellGraphCellSymbol_measurable S G b₂ hb₂
  have huB : ∀ q x, ‖u q x‖≤1 := fun q x => hB₁ (F.symm x) q
  have hvB : ∀ q x, ‖v q x‖≤1 := fun q x => hB₂ (G.symm x) q
  let T := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R (μi i.1) (νi i.2) u v z
  have hT (i : NearShellGridPair d) : Measurable (T i) := by
    letI : IsFiniteMeasure (μi i.1) := shellGraphCellMeasure_finite S hS F μ _
    letI : IsFiniteMeasure (νi i.2) := shellGraphCellMeasure_finite S hS G ν _
    exact actualGraphChild_measurable hU hΨ a R hdom _ _ _ _ hu hv
  have hnorm (i : NearShellGridPair d) (z) : ‖T i z‖≤(μi i.1).real univ*(νi i.2).real univ := by
    letI : IsFiniteMeasure (μi i.1) := shellGraphCellMeasure_finite S hS F μ _
    letI : IsFiniteMeasure (νi i.2) := shellGraphCellMeasure_finite S hS G ν _
    exact actualGraphChild_norm_le Ψ a R _ _ _ _ huB hvB z
  have hInt (i j : NearShellGridPair d) : Integrable (fun z=>T i z*conj (T j z)) σ := by
    apply (integrable_const ((μi i.1).real univ*(νi i.2).real univ*
      ((μi j.1).real univ*(νi j.2).real univ))).mono'
      (((hT i).mul (Complex.continuous_conj.measurable.comp (hT j))).aestronglyMeasurable)
    filter_upwards [] with z
    change ‖T i z*conj (T j z)‖ ≤ _
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hnorm i z) (hnorm j z) (norm_nonneg _) (by positivity)
  have hEq : (fun z=>farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>T i z/(m:ℂ))) =
      fun z=>(∑ i∈s₁×ˢs₂,∑ j∈(s₁×ˢs₂).filter (fun j=>¬nearShellAdj b o₁ o₂ h k i j),
        T i z*conj (T j z))/(m:ℂ)^2 := by
    funext z
    unfold farShellTerm
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    change T i z/(m:ℂ)*conj (T j z/(m:ℂ)) = _
    simp only [div_eq_mul_inv,map_mul,map_inv₀,Complex.conj_ofReal]
    ring
  change (∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>T i z/(m:ℂ)) ∂σ) = _
  rw [hEq,integral_div]
  congr 1
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hInt i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _=>hInt i j)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold shellNamedFarRawEdge
  rw [actualGraphFourTransforms_eq_graph_edge]
  simp [T,μi,νi,u,v,σ,α]

end
end Falconer
