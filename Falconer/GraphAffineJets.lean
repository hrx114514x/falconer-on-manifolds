import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The affine-axis restriction in a graph cap consumes only the norm
of the fixed axis to the order of the ambient derivative. -/
namespace Falconer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem graphAffine_iteratedDeriv_le (f : E → F) (j : ℕ) (hf : ContDiff ℝ j f)
    (z : E) (L : ℝ →L[ℝ] E) (t : ℝ) :
    ‖iteratedDeriv j (fun u => f (z + L u)) t‖ ≤
      ‖iteratedFDeriv ℝ j f (z + L t)‖ * ‖L‖^j := by
  let g : E → F := fun x => f (z + x)
  have hg : ContDiff ℝ j g := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedDeriv j (g ∘ L) t‖ ≤ _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    L.iteratedFDeriv_comp_right hg t le_rfl]
  have he : iteratedFDeriv ℝ j g (L t) = iteratedFDeriv ℝ j f (z + L t) :=
    iteratedFDeriv_comp_add_left j z (L t)
  rw [he]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j f (z + L t)) (fun _ => L)

theorem graphAffine_slopeJet_le (f : E → ℝ) (j : ℕ) (hf : ContDiff ℝ (j+1 : ℕ) f)
    (z : E) (L : ℝ →L[ℝ] E) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (deriv (fun u => f (z + L u))) t‖ ≤
      ‖iteratedFDeriv ℝ (j+1) f (z + L t)‖ * ‖L‖^(j+1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ']
  exact graphAffine_iteratedDeriv_le f (j+1) hf z L t

/-- For a pair of spatial points, express the actual slice slope budget
directly by the difference of angular jets at the same angle. -/
theorem graphAffine_difference_slopeJet_le (f g : E → ℝ) (j : ℕ)
    (hf : ContDiff ℝ (j+1 : ℕ) f) (hg : ContDiff ℝ (j+1 : ℕ) g)
    (z : E) (L : ℝ →L[ℝ] E) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (deriv (fun u => f (z + L u) - g (z + L u))) t‖ ≤
      ‖iteratedFDeriv ℝ (j+1) f (z + L t) -
        iteratedFDeriv ℝ (j+1) g (z + L t)‖ * ‖L‖^(j+1) := by
  have h := graphAffine_slopeJet_le (fun x => f x - g x) j (hf.sub hg) z L t
  have he : (fun x => f x - g x) = f + (-g) := by
    funext x
    simp [sub_eq_add_neg]
  have hd : iteratedFDeriv ℝ (j+1) (fun x => f x - g x) (z + L t) =
      iteratedFDeriv ℝ (j+1) f (z + L t) - iteratedFDeriv ℝ (j+1) g (z + L t) := by
    have hn : ContDiffAt ℝ (j+1 : ℕ) (-g) (z + L t) := hg.neg.contDiffAt
    rw [he, iteratedFDeriv_add_apply hf.contDiffAt hn,
      iteratedFDeriv_neg_apply, sub_eq_add_neg]
  rwa [hd] at h

end Falconer
