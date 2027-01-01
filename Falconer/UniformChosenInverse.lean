import Falconer.QuantitativeChart
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A common open target for the chosen inverse, using actual strict
source margins rather than smoothness of pointwise inverse choices. -/

namespace Falconer

open Set Metric
open scoped NNReal Topology

theorem exists_contDiffOn_common_quantitative_inverse
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : P × E → F) (L : E ≃L[ℝ] F)
    (D : P × E → (P × E) →L[ℝ] F)
    {Q : Set P} {S : Set E} (hQ : IsOpen Q) (hS : IsOpen S) (hconv : Convex ℝ S)
    {b : E} {z₀ : F} {R r : ℝ} {c : ℝ≥0}
    (hR : 0 ≤ R) (hball : closedBall b R ⊆ S)
    (hsmall : c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹)
    (hr : r ≤ ((‖(L.symm : F →L[ℝ] E)‖₊ : ℝ)⁻¹ - c) * R)
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hcenter : ∀ p ∈ Q, f (p,b) = z₀)
    (hsmooth : ∀ p ∈ Q, ∀ x ∈ S, ContDiffAt ℝ n f (p,x))
    (hd : ∀ p ∈ Q, ∀ x ∈ S, HasFDerivAt f (D (p,x)) (p,x))
    (hc : ∀ p ∈ Q, ∀ x ∈ S,
      ‖(D (p,x)).comp (ContinuousLinearMap.inr ℝ P E) - (L : E →L[ℝ] F)‖ ≤ (c : ℝ)) :
    ∃ g : P × F → E, ContDiffOn ℝ n g (Q ×ˢ ball z₀ r) ∧
      (∀ p ∈ Q, ∀ z ∈ ball z₀ r, g (p,z) ∈ closedBall b R ∧ f (p,g (p,z)) = z) ∧
      (∀ p ∈ Q, ∀ z ∈ ball z₀ r, ∀ x ∈ S, f (p,x) = z → x = g (p,z)) := by
  classical
  have hdFiber (p : P) (hp : p ∈ Q) (x : E) (hx : x ∈ S) :
      HasFDerivAt (fun w => f (p,w))
        ((D (p,x)).comp (ContinuousLinearMap.inr ℝ P E)) x := by
    have hi : HasFDerivAt (fun w : E => (p,w)) (ContinuousLinearMap.inr ℝ P E) x := by
      simpa only [ContinuousLinearMap.inr] using
        (hasFDerivAt_const (p : P) x).prodMk (hasFDerivAt_id x)
    exact (hd p hp x hx).comp x hi
  have hi (p : P) (hp : p ∈ Q) : InjOn (fun x => f (p,x)) S := by
    have ha := approximatesLinearOn_of_fderiv_close hconv
      (fun x hx => (hdFiber p hp x hx).differentiableAt)
      (fun x hx => by rw [(hdFiber p hp x hx).fderiv]; exact hc p hp x hx)
    exact ha.injOn (f' := L) (Or.inr hsmall)
  have hex (p : P) (hp : p ∈ Q) (z : F) (hz : z ∈ ball z₀ r) :
      ∃ x, x ∈ closedBall b R ∧ f (p,x) = z := by
    have hz' : z ∈ closedBall z₀ (((‖(L.symm : F →L[ℝ] E)‖₊ : ℝ)⁻¹ - c) * R) :=
      mem_closedBall.mpr ((mem_ball.mp hz).le.trans hr)
    exact (family_chart_unique_preimage (fun (p : Q) x => f ((p : P),x)) L hconv hR hball
      (fun p x hx => (hdFiber p p.property x hx).differentiableAt)
      (fun p x hx => by rw [(hdFiber p p.property x hx).fderiv]; exact hc p p.property x hx)
      hsmall (fun p => hcenter p p.property) ⟨p,hp⟩ hz').exists
  let U := Q ×ˢ ball z₀ r
  let g (y : P × F) : E := if hy : y ∈ U then (hex y.1 hy.1 y.2 hy.2).choose else b
  have hg (y : P × F) (hy : y ∈ U) :
      g y ∈ closedBall b R ∧ f (y.1,g y) = y.2 := by
    simpa only [g, dif_pos hy] using (hex y.1 hy.1 y.2 hy.2).choose_spec
  let G (y : P × F) : P × E := (y.1, g y)
  have hui : IsOpen U := hQ.prod isOpen_ball
  have hG : ContDiffOn ℝ n G U := by
    -- Restrict injectivity to Q in the proof of smoothness. Outside Q the
    -- family is replaced by the fixed fiber at a parameter already in Q.
    by_cases he : Q.Nonempty
    · obtain ⟨p₀,hp₀⟩ := he
      let f' (v : P × E) := if v.1 ∈ Q then f v else f (p₀,v.2)
      have hf' : ∀ y ∈ U, f' =ᶠ[𝓝 (G y)] f := by
        intro y hy
        have hmem : ∀ᶠ v : P × E in 𝓝 (G y), v.1 ∈ Q :=
          continuous_fst.continuousAt (hQ.mem_nhds hy.1)
        filter_upwards [hmem] with v hv
        simp [f', hv]
      apply contDiffOn_chosen_joint_inverse f' G hS hui hn
      · intro y hy
        have h := hg y hy
        exact ⟨rfl, hball h.1, by simpa [G,f',hy.1] using h.2⟩
      · intro p
        by_cases hp : p ∈ Q
        · simpa [f', hp] using hi p hp
        · simpa [f', hp] using hi p₀ hp₀
      · intro y hy
        exact (hsmooth y.1 hy.1 (g y) (hball (hg y hy).1)).congr_of_eventuallyEq (hf' y hy)
      · intro y hy
        have hyx := hball (hg y hy).1
        obtain ⟨T,hT⟩ := exists_continuousLinearEquiv_of_norm_sub_le L
          ((D (G y)).comp (ContinuousLinearMap.inr ℝ P E)) (hc y.1 hy.1 (g y) hyx) hsmall
        refine ⟨D (G y),T,(hd y.1 hy.1 (g y) hyx).congr_of_eventuallyEq (hf' y hy),?_⟩
        intro u
        exact (congrArg (fun a : E →L[ℝ] F => a u) hT).symm
    · intro y hy
      exact (he ⟨y.1,hy.1⟩).elim
  exact ⟨g,hG.snd, fun p hp z hz => hg (p,z) ⟨hp,hz⟩,
    fun p hp z hz x hx he => hi p hp hx (hball (hg (p,z) ⟨hp,hz⟩).1)
      (he.trans (hg (p,z) ⟨hp,hz⟩).2.symm)⟩

end Falconer
