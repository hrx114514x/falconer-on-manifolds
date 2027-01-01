import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic

/-! Exact finite-coordinate realization of the bundled mixed derivative,
compatible with the maximum-coordinate selection in the frozen kernel. -/
open scoped BigOperators
namespace Falconer

noncomputable def patchFrequencyBasis (k : ℕ) : Fin (k+1) → (Fin k → ℝ) × ℝ :=
  Fin.cases (0,1) (fun i => (Pi.single i 1,0))

noncomputable def patchFrequencyCoords (k : ℕ) :
    ((((Fin k → ℝ) × ℝ) →L[ℝ] ℝ)) →L[ℝ] (Fin (k+1) → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (patchFrequencyBasis k i))

theorem patchFrequencyCoords_apply (k : ℕ)
    (L : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ) (i : Fin (k+1)) :
    patchFrequencyCoords k L i = L (patchFrequencyBasis k i) := rfl

theorem patchFrequencyBasis_reconstruct (k : ℕ) (v : (Fin k → ℝ) × ℝ) :
    v = v.2 • patchFrequencyBasis k 0 +
      ∑ i : Fin k, v.1 i • patchFrequencyBasis k i.succ := by
  classical
  apply Prod.ext
  · funext j
    simp only [patchFrequencyBasis, Fin.cases_zero, Fin.cases_succ, Prod.smul_fst,
      Prod.fst_add, smul_zero, zero_add]
    have hm := map_sum (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ)
      (fun i : Fin k => (v.1 i • (Pi.single i (1:ℝ) : Fin k → ℝ), (0:ℝ))) Finset.univ
    change (∑ i : Fin k, (v.1 i • (Pi.single i (1:ℝ) : Fin k → ℝ), (0:ℝ))).1 =
      (∑ i : Fin k, v.1 i • (Pi.single i (1:ℝ) : Fin k → ℝ)) at hm
    have hpair (i : Fin k) : v.1 i • ((Pi.single i (1:ℝ) : Fin k → ℝ), (0:ℝ)) =
        (v.1 i • (Pi.single i (1:ℝ) : Fin k → ℝ), 0) := by simp
    simp only [hpair]
    rw [hm]
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  · simp only [patchFrequencyBasis, Fin.cases_zero, Fin.cases_succ, Prod.smul_snd,
      smul_eq_mul, mul_one, mul_zero, Prod.snd_add]
    have hm := map_sum (ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      (fun i : Fin k => (v.1 i • (Pi.single i (1:ℝ) : Fin k → ℝ), (0:ℝ))) Finset.univ
    change (∑ i : Fin k, (v.1 i • (Pi.single i (1:ℝ) : Fin k → ℝ), (0:ℝ))).2 =
      (∑ _i : Fin k, (0:ℝ)) at hm
    have hpair (i : Fin k) : v.1 i • ((Pi.single i (1:ℝ) : Fin k → ℝ), (0:ℝ)) =
        (v.1 i • (Pi.single i (1:ℝ) : Fin k → ℝ), 0) := by simp
    simp only [hpair,hm,Finset.sum_const_zero,add_zero]

theorem patchFrequencyCoords_injective (k : ℕ) :
    Function.Injective (patchFrequencyCoords k) := by
  intro L M he
  apply ContinuousLinearMap.ext
  intro v
  rw [patchFrequencyBasis_reconstruct k v]
  simp only [map_add, map_smul, map_sum]
  have he' (i : Fin (k+1)) : L (patchFrequencyBasis k i) = M (patchFrequencyBasis k i) :=
    congrFun he i
  rw [he' 0]
  simp only [he']

/-- The coordinate realization preserves injectivity of the true bundled
mixed map and is continuous in this mixed map. Thus quantitative
window selection may be applied directly in the finite sup norm. -/
theorem patchFrequencyCoords_mixed (k : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Type*} [TopologicalSpace P]
    (A : P → V →L[ℝ] (((Fin k → ℝ) × ℝ) →L[ℝ] ℝ)) (p : P)
    (hA : ContinuousAt A p) (hrank : Function.Injective (A p)) :
    ContinuousAt (fun q => (patchFrequencyCoords k).comp (A q)) p ∧
      Function.Injective ((patchFrequencyCoords k).comp (A p)) := by
  constructor
  · exact ((ContinuousLinearMap.compL ℝ V (((Fin k → ℝ) × ℝ) →L[ℝ] ℝ)
      (Fin (k+1) → ℝ)) (patchFrequencyCoords k)).continuous.continuousAt.comp hA
  · exact (patchFrequencyCoords_injective k).comp hrank

end Falconer
