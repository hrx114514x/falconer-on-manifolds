import Falconer.CompactPartialJet
import Falconer.UniformChosenInverse

open Set Metric
open scoped ContDiff NNReal
namespace Falconer

/-- A chart flat at scale zero has one smooth inverse over the whole open
parameter family, with a strict margin between source and preimage balls. -/
theorem exists_compact_local_inverse
    {Q X : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [ProperSpace X]
    (F : ℝ × (Q × X) → X) {U : Set (ℝ × (Q × X))} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U)
    {K : Set Q} (hK : IsCompact K) {O : Set Q} (hO : IsOpen O) (hOK : O ⊆ K)
    {r S : ℝ} (hr : 0 < r) (hS : 0 < S)
    (hcollar : Icc (-r) r ×ˢ (K ×ˢ closedBall (0 : X) S) ⊆ U)
    (hflat : ∀ p : Q × X, (0,p) ∈ U → F (0,p) = p.2)
    (hcenter : ∀ e q, (e,(q,0)) ∈ U → F (e,(q,0)) = 0)
    (hnonzero : ∃ x : X, ‖x‖ ≠ 0) :
    ∃ δ > 0, ∃ g : (ℝ × Q) × X → X,
      let P := Ioo (-δ) δ ×ˢ O
      ContDiffOn ℝ ∞ g (P ×ˢ ball (0 : X) (S/4)) ∧
      (∀ p ∈ P, ∀ z ∈ ball (0 : X) (S/4), g (p,z) ∈ closedBall (0 : X) (S/2) ∧
        F (p.1,(p.2,g (p,z))) = z) ∧
      (∀ p ∈ P, ∀ z ∈ ball (0 : X) (S/4), ∀ x ∈ ball (0 : X) S,
        F (p.1,(p.2,x)) = z → x = g (p,z)) := by
  obtain ⟨d,hd,hbound⟩ := compact_uniform_spatial_fderiv_close_id hU hF
    (hK.prod (isCompact_closedBall (0 : X) S)) hr hcollar hflat (by norm_num : (0 : ℝ) < 1/4)
  let δ := min d r
  let P := Ioo (-δ) δ ×ˢ O
  let A : (ℝ × Q) × X → ℝ × (Q × X) := fun u => (u.1.1,(u.1.2,u.2))
  let f := F ∘ A
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hAt (p : ℝ × Q) (hp : p ∈ P) (x : X) (hx : x ∈ closedBall (0 : X) S) :
      A (p,x) ∈ U := by
    apply hcollar
    exact ⟨abs_le.mp ((abs_lt.mpr hp.1).le.trans (min_le_right _ _)), hOK hp.2, hx⟩
  have hsm (p : ℝ × Q) (hp : p ∈ P) (x : X) (hx : x ∈ ball (0 : X) S) :
      ContDiffAt ℝ ∞ f (p,x) :=
    (hF.contDiffAt (hU.mem_nhds (hAt p hp x (ball_subset_closedBall hx)))).comp
      (p,x) hA.contDiffAt
  have hder (p : ℝ × Q) (hp : p ∈ P) (x : X) (hx : x ∈ ball (0 : X) S) :
      HasFDerivAt f (fderiv ℝ f (p,x)) (p,x) :=
    ((hsm p hp x hx).differentiableAt (by simp)).hasFDerivAt
  let L := ContinuousLinearEquiv.refl ℝ X
  have hL : ‖(L.symm : X →L[ℝ] X)‖₊ = 1 := by
    apply Subtype.ext
    exact ContinuousLinearMap.norm_id_of_nontrivial_seminorm hnonzero
  have hc (p : ℝ × Q) (hp : p ∈ P) (x : X) (hx : x ∈ ball (0 : X) S) :
      ‖(fderiv ℝ f (p,x)).comp (ContinuousLinearMap.inr ℝ (ℝ × Q) X) -
          (L : X →L[ℝ] X)‖ ≤ ((1/4 : ℝ≥0) : ℝ) := by
    have heq := (((hder p hp x hx).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x))).fderiv
    rw [← heq]
    exact (hbound p.1 ((abs_lt.mpr hp.1).trans_le (min_le_left _ _)) (p.2,x)
      ⟨hOK hp.2,ball_subset_closedBall hx⟩).le
  refine ⟨δ,lt_min hd hr,?_⟩
  exact exists_contDiffOn_common_quantitative_inverse f L (fderiv ℝ f)
    (isOpen_Ioo.prod hO) isOpen_ball (convex_ball _ _) (by linarith)
    (closedBall_subset_ball (by linarith)) (by rw [hL, inv_one]; exact_mod_cast (by norm_num : (1/4 : ℝ) < 1))
    (by rw [hL]; norm_num; linarith) (by simp)
    (fun p hp => hcenter _ _ (hAt p hp 0 (mem_closedBall_self hS.le))) hsm hder hc

end Falconer
