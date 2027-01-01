import Falconer.FrozenWordInverse
import Falconer.DirectionalWordTable
import Mathlib.Analysis.Distribution.SchwartzSpace

open scoped SchwartzMap
namespace Falconer

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant coordinate directions act complex-linearly on Schwartz symbols. -/
noncomputable def frozenSchwartzAxis (axis : ι → E) (i : ι) : Module.End ℂ 𝓢(E, ℂ) :=
  (SchwartzMap.pderivCLM ℂ (axis i)).toLinearMap

theorem frozenSchwartz_lift_word (axis : ι → E) (w : List ι) (f : 𝓢(E, ℂ)) (x : E) :
    (FreeMonoid.lift (frozenSchwartzAxis axis) (FreeMonoid.ofList w) f) x =
      DirectionalWordTable.word axis w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [FreeMonoid.lift_ofList, List.map_cons, List.prod_cons]
    change SchwartzMap.pderivCLM ℂ (axis i)
      (((List.map (frozenSchwartzAxis axis) w).prod) f) x = _
    rw [SchwartzMap.pderivCLM_apply]
    have he : (fun y => (((List.map (frozenSchwartzAxis axis) w).prod) f) y) =
        DirectionalWordTable.word axis w f := by
      funext y
      simpa only [FreeMonoid.lift_ofList] using ih y
    change fderiv ℝ (fun y => (((List.map (frozenSchwartzAxis axis) w).prod) f) y)
      x (axis i) = _
    rw [he]
    rfl

/-- Freeze the real geometric coefficient functions at the moving center.
The resulting complex word table acts on the original symbol. -/
noncomputable def freezeDirectionalTable (t : DirectionalWordTable.Table E ι) (x : E) :
    FrozenWord ι :=
  (t.map fun (k,w) => Finsupp.single (FreeMonoid.ofList w) ((k x : ℝ) : ℂ)).sum

theorem freezeDirectionalTable_order (t : DirectionalWordTable.Table E ι) (x : E)
    {n : ℕ} (ht : DirectionalWordTable.BoundedSmooth n t) :
    freezeDirectionalTable t x ∈ frozenWordOrder ι n := by
  classical
  induction t with
  | nil => exact (frozenWordOrder ι n).zero_mem
  | cons p t ih =>
    change @Add.add (FrozenWord ι) inferInstance
      (Finsupp.single (FreeMonoid.ofList p.2) ((p.1 x : ℝ) : ℂ))
      (freezeDirectionalTable t x) ∈ frozenWordOrder ι n
    apply (frozenWordOrder ι n).add_mem _ (ih fun q hq => ht q (by simp [hq]))
    intro w hw
    apply Finsupp.single_eq_of_ne
    intro e
    rw [← e] at hw
    exact (not_le_of_lt hw) (ht p (by simp)).2

theorem freezeDirectionalTable_eval (axis : ι → E) (f : 𝓢(E, ℂ))
    (t : DirectionalWordTable.Table E ι) (x : E) :
    (frozenWordEval (frozenSchwartzAxis axis) (freezeDirectionalTable t x) f) x =
      DirectionalWordTable.evaluate axis f t x := by
  induction t with
  | nil => simp [freezeDirectionalTable, DirectionalWordTable.evaluate]
  | cons p t ih =>
    let single : FrozenWord ι := Finsupp.single (FreeMonoid.ofList p.2) ((p.1 x : ℝ) : ℂ)
    change (frozenWordEval (frozenSchwartzAxis axis) (single + freezeDirectionalTable t x) f) x = _
    rw [map_add, LinearMap.add_apply, SchwartzMap.add_apply]
    unfold single
    rw [frozenWordEval_single]
    rw [LinearMap.smul_apply, SchwartzMap.smul_apply, frozenSchwartz_lift_word, ih]
    simp [DirectionalWordTable.evaluate, Complex.real_smul]

end Falconer
