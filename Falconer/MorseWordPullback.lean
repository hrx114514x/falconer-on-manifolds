import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter
open scoped Topology ContDiff

namespace Falconer

variable {E V F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordered directional derivatives, with the head applied last. -/
noncomputable def directionalWord (A : I → E → E) : List I → (E → F) → E → F
  | [], f => f
  | i :: w, f => fun x => fderiv ℝ (directionalWord A w f) x (A i x)

theorem contDiff_directionalWord (A : I → E → E) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (w : List I) (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directionalWord A w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply (hA i)

theorem contDiffOn_directionalWord (A : I → E → E) {D : Set E}
    (hD : IsOpen D) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) D)
    (w : List I) (f : E → F) (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (directionalWord A w f) D := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (ih.fderiv_of_isOpen hD (by simp)).clm_apply (hA i)

/-- Conjugation by a smooth inverse chart on an open set. Only the chart
germs are required to be smooth. -/
theorem directionalWord_pullback
    (A : I → E → E) (B : I → V → V) (Q : V → E)
    {D : Set E} {U : Set V} (hD : IsOpen D) (hU : IsOpen U)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) D) (hQ : ContDiffOn ℝ ∞ Q U) (hmap : MapsTo Q U D)
    (hrel : ∀ i v, v ∈ U → fderiv ℝ Q v (B i v) = A i (Q v))
    (w : List I) (f : E → F) (hf : ContDiffOn ℝ ∞ f D) :
    EqOn (directionalWord B w (f ∘ Q)) ((directionalWord A w f) ∘ Q) U := by
  induction w with
  | nil => intro v _; rfl
  | cons i w ih =>
    intro v hv
    change fderiv ℝ (directionalWord B w (f ∘ Q)) v (B i v) =
      fderiv ℝ (directionalWord A w f) (Q v) (A i (Q v))
    have he : directionalWord B w (f ∘ Q) =ᶠ[𝓝 v] directionalWord A w f ∘ Q :=
      mem_of_superset (hU.mem_nhds hv) (fun _ hx => ih hx)
    rw [he.fderiv_eq]
    have h1 : DifferentiableAt ℝ (directionalWord A w f) (Q v) :=
      ((contDiffOn_directionalWord A hD hA w f hf).contDiffAt
        (hD.mem_nhds (hmap hv))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ Q v :=
      (hQ.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
    rw [fderiv_comp v h1 h2, ContinuousLinearMap.comp_apply, hrel i v hv]

/-- For constant Gaussian axes use the derivative of the inverse at the
forward coordinate of the angular point. -/
theorem directionalWord_pullback_inverse
    (axis : I → V) (Q : V → E) (P : E → V)
    {D : Set E} {U : Set V} (hD : IsOpen D) (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P D) (hQ : ContDiffOn ℝ ∞ Q U)
    (hPU : MapsTo P D U) (hQD : MapsTo Q U D)
    (hinv : ∀ v ∈ U, P (Q v) = v)
    (w : List I) (f : E → F) (hf : ContDiffOn ℝ ∞ f D) :
    EqOn (directionalWord (fun i _ => axis i) w (f ∘ Q))
      ((directionalWord (fun i u => fderiv ℝ Q (P u) (axis i)) w f) ∘ Q) U := by
  apply directionalWord_pullback _ _ Q hD hU _ hQ hQD _ w f hf
  · intro i
    exact (((hQ.fderiv_of_isOpen hU (by simp)).comp hP hPU).clm_apply contDiffOn_const)
  · intro i v hv
    change fderiv ℝ Q v (axis i) = fderiv ℝ Q (P (Q v)) (axis i)
    rw [hinv v hv]

/-- Ordered directional differentiation preserves equality of germs. -/
theorem EqOn_directionalWord (A : I → E → E) (w : List I) {D : Set E}
    (hD : IsOpen D) {f g : E → F} (hfg : EqOn f g D) :
    EqOn (directionalWord A w f) (directionalWord A w g) D := by
  induction w with
  | nil => exact hfg
  | cons i w ih =>
    intro x hx
    have he : directionalWord A w f =ᶠ[𝓝 x] directionalWord A w g :=
      mem_of_superset (hD.mem_nhds hx) (fun _ hy => ih hy)
    change fderiv ℝ (directionalWord A w f) x (A i x) =
      fderiv ℝ (directionalWord A w g) x (A i x)
    rw [he.fderiv_eq]

/-- Weighted amplitude pullback; the weight is differentiated in the
angular coordinates along with the symbol. -/
theorem directionalWord_pullback_weighted
    (axis : I → V) (Q : V → E) (P : E → V)
    {D : Set E} {U : Set V} (hD : IsOpen D) (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P D) (hQ : ContDiffOn ℝ ∞ Q U)
    (hPU : MapsTo P D U) (hQD : MapsTo Q U D)
    (hinv : ∀ v ∈ U, P (Q v) = v)
    (w : List I) (b : E → ℂ) (k : V → ℂ)
    (hb : ContDiffOn ℝ ∞ b D) (hk : ContDiffOn ℝ ∞ k U) :
    EqOn (directionalWord (fun i _ => axis i) w (fun v => k v * b (Q v)))
      ((directionalWord (fun i u => fderiv ℝ Q (P u) (axis i)) w
        (fun u => k (P u) * b u)) ∘ Q) U := by
  let f : E → ℂ := fun u => k (P u) * b u
  have hf : ContDiffOn ℝ ∞ f D := (hk.comp hP hPU).mul hb
  have he : EqOn (fun v => k v * b (Q v)) (f ∘ Q) U := by
    intro v hv
    simp [f, hinv v hv]
  exact (EqOn_directionalWord _ w hU he).trans
    (directionalWord_pullback_inverse axis Q P hD hU hP hQ hPU hQD hinv w f hf)

end Falconer
