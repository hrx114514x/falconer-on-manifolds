import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped ContDiff BigOperators

namespace Falconer
namespace DirectionalWordTable

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def direction (V : E → E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x (V x)

theorem direction_smooth {V : E → E} {f : E → F}
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (direction V f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply hV

noncomputable def word (axis : I → E) : List I → (E → F) → E → F
  | [], f => f
  | i :: w, f => direction (fun _ => axis i) (word axis w f)

theorem word_smooth (axis : I → E) (w : List I) {f : E → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (word axis w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact direction_smooth contDiff_const ih

abbrev Table (E I : Type*) := List ((E → ℝ) × List I)

noncomputable def evaluate (axis : I → E) (f : E → F) (t : Table E I) (x : E) : F :=
  (t.map fun (c,w) => c x • word axis w f x).sum

def BoundedSmooth (n : ℕ) (t : Table E I) : Prop :=
  ∀ p ∈ t, ContDiff ℝ ∞ p.1 ∧ p.2.length ≤ n

theorem evaluate_smooth (axis : I → E) {f : E → F} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} {t : Table E I} (ht : BoundedSmooth n t) :
    ContDiff ℝ ∞ (evaluate axis f t) := by
  induction t with
  | nil => exact contDiff_const
  | cons p t ih =>
    exact (ht p (by simp)).1.smul (word_smooth axis p.2 hf) |>.add
      (ih fun q hq => ht q (by simp [hq]))

noncomputable def step [Fintype I] (axis : I → E) (v : I → E → ℝ) :
    Table E I → Table E I
  | [] => []
  | (c,w) :: t =>
    (fun x => fderiv ℝ c x (∑ i, v i x • axis i), w) ::
      ((Finset.univ.toList.map fun i => (fun x => c x * v i x, i :: w)) ++ step axis v t)

theorem step_smooth [Fintype I] (axis : I → E) {v : I → E → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) {n : ℕ} {t : Table E I}
    (ht : BoundedSmooth n t) : BoundedSmooth (n+1) (step axis v t) := by
  induction t with
  | nil => simp [step, BoundedSmooth]
  | cons p t ih =>
    obtain ⟨c,w⟩ := p
    obtain ⟨hc, hw⟩ := ht (c,w) (by simp)
    have hV : ContDiff ℝ ∞ (fun x => ∑ i, v i x • axis i) :=
      ContDiff.sum (fun i _ => (hv i).smul contDiff_const)
    intro p hp
    simp only [step, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨i,rfl⟩ | hp
    · exact ⟨direction_smooth hV hc, hw.trans (Nat.le_succ _)⟩
    · exact ⟨hc.mul (hv i), Nat.succ_le_succ hw⟩
    · exact ih (fun q hq => ht q (by simp [hq])) p hp

theorem evaluate_append (axis : I → E) (f : E → F) (a b : Table E I) (x : E) :
    evaluate axis f (a ++ b) x = evaluate axis f a x + evaluate axis f b x := by
  simp [evaluate, List.sum_append]

theorem evaluate_step [Fintype I] (axis : I → E) (v : I → E → ℝ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) {n : ℕ} {t : Table E I}
    (ht : BoundedSmooth n t) (x : E) :
    evaluate axis f (step axis v t) x =
      direction (fun y => ∑ i, v i y • axis i) (evaluate axis f t) x := by
  induction t with
  | nil => simp [step, evaluate, direction, show evaluate axis f [] = 0 by rfl]
  | cons p t ih =>
    obtain ⟨c,w⟩ := p
    have ht' : BoundedSmooth n t := fun q hq => ht q (by simp [hq])
    have hc : DifferentiableAt ℝ c x := (ht (c,w) (by simp)).1.differentiable (by simp) x
    have hw : DifferentiableAt ℝ (word axis w f) x :=
      (word_smooth axis w hf).differentiable (by simp) x
    have hr : DifferentiableAt ℝ (evaluate axis f t) x :=
      (evaluate_smooth axis hf ht').differentiable (by simp) x
    let V : E := ∑ i, v i x • axis i
    change evaluate axis f (step axis v ((c,w)::t)) x =
      fderiv ℝ (fun y => c y • word axis w f y + evaluate axis f t y) x V
    rw [fderiv_add (hc.smul hw) hr, ContinuousLinearMap.add_apply,
      fderiv_smul hc hw]
    simp only [step, evaluate, List.map_cons, List.sum_cons]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_apply]
    rw [← evaluate, ih ht']
    simp only [direction, word, V, map_sum, map_smul, Finset.smul_sum, mul_smul]
    have he : ((Finset.univ : Finset I).toList.map
        (fun i => c x • (v i x • fderiv ℝ (word axis w f) x (axis i)))).sum =
        ∑ i, c x • (v i x • fderiv ℝ (word axis w f) x (axis i)) :=
      Finset.sum_map_toList _ _
    simp only [Function.comp_def, word, direction, mul_smul]
    rw [he]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [Finset.sum_congr rfl (fun i _ => (smul_comm (v i x) (c x) _))]
    rw [Finset.sum_smul]
    simp_rw [smul_assoc]
    abel

noncomputable def build [Fintype I] (axis : I → E) {J : Type*}
    (v : J → I → E → ℝ) : List J → Table E I
  | [] => [(fun _ => 1, [])]
  | j :: w => step axis (v j) (build axis v w)

noncomputable def applyWord [Fintype I] (axis : I → E) {J : Type*}
    (v : J → I → E → ℝ) : List J → (E → F) → E → F
  | [], f => f
  | j :: w, f => direction (fun x => ∑ i, v j i x • axis i) (applyWord axis v w f)

theorem build_smooth [Fintype I] (axis : I → E) {J : Type*}
    (v : J → I → E → ℝ) (hv : ∀ j i, ContDiff ℝ ∞ (v j i)) (w : List J) :
    BoundedSmooth w.length (build axis v w) := by
  induction w with
  | nil => simp [build, BoundedSmooth, contDiff_const]
  | cons j w ih => exact step_smooth axis (hv j) ih

theorem evaluate_build [Fintype I] (axis : I → E) {J : Type*}
    (v : J → I → E → ℝ) (hv : ∀ j i, ContDiff ℝ ∞ (v j i))
    (w : List J) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    evaluate axis f (build axis v w) = applyWord axis v w f := by
  induction w with
  | nil => funext x; simp [build, evaluate, word, applyWord]
  | cons j w ih =>
    funext x
    change evaluate axis f (step axis (v j) (build axis v w)) x = _
    rw [evaluate_step axis (v j) hf (build_smooth axis v hv w), ih]
    rfl

/-- Start the table with a smooth angular weight, so Leibniz expands all
derivatives of the weighted symbol into coefficients on the original symbol. -/
noncomputable def buildWeighted [Fintype I] (axis : I → E) {J : Type*}
    (v : J → I → E → ℝ) (k : E → ℝ) : List J → Table E I
  | [] => [(k, [])]
  | j :: w => step axis (v j) (buildWeighted axis v k w)

theorem buildWeighted_smooth [Fintype I] (axis : I → E) {J : Type*}
    (v : J → I → E → ℝ) (hv : ∀ j i, ContDiff ℝ ∞ (v j i))
    {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (w : List J) :
    BoundedSmooth w.length (buildWeighted axis v k w) := by
  induction w with
  | nil => simp [buildWeighted, BoundedSmooth, hk]
  | cons j w ih => exact step_smooth axis (hv j) ih

theorem evaluate_buildWeighted [Fintype I] (axis : I → E) {J : Type*}
    (v : J → I → E → ℝ) (hv : ∀ j i, ContDiff ℝ ∞ (v j i))
    {k : E → ℝ} (hk : ContDiff ℝ ∞ k)
    (w : List J) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    evaluate axis f (buildWeighted axis v k w) =
      applyWord axis v w (fun x => k x • f x) := by
  induction w with
  | nil => funext x; simp [buildWeighted, evaluate, word, applyWord]
  | cons j w ih =>
    funext x
    change evaluate axis f (step axis (v j) (buildWeighted axis v k w)) x = _
    rw [evaluate_step axis (v j) hf (buildWeighted_smooth axis v hv hk w), ih]
    rfl

theorem freeze_at (axis : I → E) (f : E → F) (t : Table E I) (x : E) :
    evaluate axis f (t.map fun (c,w) => (fun _ => c x, w)) x = evaluate axis f t x := by
  simp [evaluate, List.map_map, Function.comp_def]

end DirectionalWordTable
end Falconer
