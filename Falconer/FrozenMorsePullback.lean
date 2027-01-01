import Falconer.FrozenMorseSymbol
import Falconer.MorseWordPullback

/-! Assemble the exact weighted pullback with the frozen table. Extension
data need only agree on an open angular neighborhood: differentiation
never depends on how those representatives were extended elsewhere. -/
open Set
open scoped SchwartzMap ContDiff Topology BigOperators
namespace Falconer

variable {E V I J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

theorem directionalWord_eqOn_of_fields {A B : J → E → E} (w : List J)
    {D : Set E} (hD : IsOpen D) (h : ∀ j, EqOn (A j) (B j) D) (f : E → ℂ) :
    EqOn (directionalWord A w f) (directionalWord B w f) D := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons j w ih =>
    intro u hu
    change fderiv ℝ (directionalWord A w f) u (A j u) =
      fderiv ℝ (directionalWord B w f) u (B j u)
    have he : directionalWord A w f =ᶠ[𝓝 u] directionalWord B w f :=
      Filter.mem_of_superset (hD.mem_nhds hu) (fun _ hx => ih hx)
    rw [he.fderiv_eq, h j hu]

theorem tableApplyWord_eq_directionalWord (axis : I → E) (a : J → I → E → ℝ)
    (w : List J) (f : E → ℂ) :
    DirectionalWordTable.applyWord axis a w f =
      directionalWord (fun j u => ∑ i, a j i u • axis i) w f := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext u
    change fderiv ℝ (DirectionalWordTable.applyWord axis a w f) u _ =
      fderiv ℝ (directionalWord (fun j u => ∑ i, a j i u • axis i) w f) u _
    rw [ih]

/-- A Gaussian word of the transported, weighted symbol at the stationary
origin equals the frozen coefficient table acting on the original Schwartz
symbol at the moving point. The table can be inverted in the word algebra. -/
theorem frozenMorse_weighted_word (axis : I → E) (gauss : J → V)
    (Q : V → E) (P : E → V) {D : Set E} {U : Set V}
    (hD : IsOpen D) (hU : IsOpen U) (hzero : (0 : V) ∈ U)
    (hP : ContDiffOn ℝ ∞ P D) (hQ : ContDiffOn ℝ ∞ Q U)
    (hPU : MapsTo P D U) (hQD : MapsTo Q U D)
    (hinv : ∀ v ∈ U, P (Q v) = v)
    (a : J → I → E → ℝ) (ha : ∀ j i, ContDiff ℝ ∞ (a j i))
    (hA : ∀ j, EqOn (fun u => fderiv ℝ Q (P u) (gauss j))
      (fun u => ∑ i, a j i u • axis i) D)
    (k : V → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    (k' : E → ℝ) (hk' : ContDiff ℝ ∞ k') (hweight : EqOn (k ∘ P) k' D)
    (w : List J) (b : 𝓢(E, ℂ)) :
    directionalWord (fun j _ => gauss j) w (fun v => k v • b (Q v)) 0 =
      (frozenWordEval (frozenSchwartzAxis axis)
        (freezeDirectionalTable (DirectionalWordTable.buildWeighted axis a k' w) (Q 0)) b) (Q 0) := by
  have hf : ContDiffOn ℝ ∞ (fun u => k (P u) • b u) D :=
    (hk.comp hP hPU).smul ((b.smooth ⊤).contDiffOn)
  have hp := directionalWord_pullback_inverse gauss Q P hD hU hP hQ hPU hQD hinv
    w (fun u => k (P u) • b u) hf
  have he : EqOn (fun v => k v • b (Q v))
      ((fun u => k (P u) • b u) ∘ Q) U := fun v hv => by simp [hinv v hv]
  have hf' : EqOn (fun u => k (P u) • b u) (fun u => k' u • b u) D :=
    fun u hu => congrArg (fun s : ℝ => s • b u) (hweight hu)
  rw [EqOn_directionalWord _ w hU he hzero, hp hzero,
      freezeDirectionalTable_eval]
  change directionalWord (fun j u => fderiv ℝ Q (P u) (gauss j)) w
    (fun u => k (P u) • b u) (Q 0) = _
  rw [EqOn_directionalWord _ w hD hf' (hQD hzero),
    directionalWord_eqOn_of_fields w hD hA _ (hQD hzero)]
  rw [DirectionalWordTable.evaluate_buildWeighted axis a ha hk' w (b.smooth ⊤),
    tableApplyWord_eq_directionalWord]

end Falconer
