import Falconer.CompactFiberJets
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Compact-uniform comparison of the Hessian endomorphisms of the
fiber functions of a jointly smooth family. This also applies after
composing with a jointly smooth family of local angular charts. -/
open Set Filter Metric
open scoped ContDiff Topology
namespace Falconer

variable {Y V : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

noncomputable def fiberGradient (F : Y × V → ℝ) (w : Y × V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    ((fderiv ℝ F w).comp (ContinuousLinearMap.inr ℝ Y V))

theorem contDiffOn_fiberGradient {F : Y × V → ℝ} {U : Set (Y × V)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fiberGradient F) U :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (((ContinuousLinearMap.compL ℝ V (Y × V) ℝ).flip
      (ContinuousLinearMap.inr ℝ Y V)).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen hU (by simp)))

theorem fiberGradient_eq_slice {F : Y × V → ℝ} {w : Y × V}
    (hF : DifferentiableAt ℝ F w) :
    fiberGradient F w =
      (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fun v ↦ F (w.1,v)) w.2) := by
  change fiberGradient F w = (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (F ∘ fun v ↦ (w.1,v)) w.2)
  rw [(hF.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).fderiv]
  rfl

/-- On a compact collar, the fiber Hessian after adding a zoom parameter
converges in operator norm to the Hessian at zoom zero. -/
theorem compact_uniform_fiber_hessian {F : ℝ × Y × V → ℝ} {U : Set (ℝ × Y × V)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {K : Set (Y × V)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hcollar : Icc (-r) r ×ˢ K ⊆ U) {η : ℝ} (hη : 0 < η) :
    let G := fun e (p : Y × V) ↦ (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ (fun v ↦ F (e,p.1,v)) p.2)
    ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ p ∈ K,
      ‖fderiv ℝ (fun v ↦ G e (p.1,v)) p.2 -
        fderiv ℝ (fun v ↦ G 0 (p.1,v)) p.2‖ < η := by
  let L : (ℝ × Y) × V → ℝ × Y × V := fun x ↦ (x.1.1,x.1.2,x.2)
  let F' := F ∘ L
  let U' := L ⁻¹' U
  let S : ℝ × Y × V → (ℝ × Y) × V := fun x ↦ ((x.1,x.2.1),x.2.2)
  let G' : ℝ × Y × V → V := fiberGradient F' ∘ S
  have hL : ContDiff ℝ ∞ L := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hS : ContDiff ℝ ∞ S := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hU' : IsOpen U' := hU.preimage hL.continuous
  have hF' : ContDiffOn ℝ ∞ F' U' := hF.comp hL.contDiffOn (fun _ h ↦ h)
  have hG' : ContDiffOn ℝ ∞ G' U :=
    (contDiffOn_fiberGradient hU' hF').comp hS.contDiffOn (fun _ h ↦ h)
  let G := fun e (p : Y × V) ↦ (InnerProductSpace.toDual ℝ V).symm
    (fderiv ℝ (fun v ↦ F (e,p.1,v)) p.2)
  have heq (e : ℝ) (p : Y × V) (hp : (e,p) ∈ U) : G' (e,p) = G e p :=
    fiberGradient_eq_slice ((hF'.contDiffAt (hU'.mem_nhds (show S (e,p) ∈ U' from hp))).differentiableAt (by simp))
  let J := (ContinuousLinearMap.inr ℝ ℝ (Y × V)).comp (ContinuousLinearMap.inr ℝ Y V)
  let D : ((ℝ × Y × V) →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ V (ℝ × Y × V) V).flip J
  have hD : ContinuousOn (fun w ↦ D (fderiv ℝ G' w)) U :=
    D.continuous.comp_continuousOn (hG'.continuousOn_fderiv_of_isOpen hU (by simp))
  have hdeq (e : ℝ) (p : Y × V) (hw : (e,p) ∈ U) :
      D (fderiv ℝ G' (e,p)) = fderiv ℝ (fun v ↦ G e (p.1,v)) p.2 := by
    let C : V → ℝ × Y × V := fun v ↦ (e,p.1,v)
    have hc : HasFDerivAt C J p.2 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) e p).comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    have hloc : G' ∘ C =ᶠ[𝓝 p.2] (fun v ↦ G e (p.1,v)) := by
      filter_upwards [hc.continuousAt.eventually_mem (hU.mem_nhds hw)] with v hv
      exact heq e (p.1,v) hv
    rw [← hloc.fderiv_eq (𝕜 := ℝ)]
    exact (((hG'.contDiffAt (hU.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt.comp p.2 hc).fderiv.symm
  obtain ⟨ε,hε,H⟩ := compact_uniform_parameter_zero_on_collar hK hr (hD.mono hcollar) hη
  refine ⟨min ε r,lt_min hε hr,?_⟩
  intro e he p hp
  have heU : (e,p) ∈ U := @hcollar (e,p) ⟨abs_le.mp (he.le.trans (min_le_right _ _)),hp⟩
  have h0U : ((0:ℝ),p) ∈ U := @hcollar (0,p) ⟨⟨neg_nonpos.mpr hr.le,hr.le⟩,hp⟩
  have h := H e (he.trans_le (min_le_left _ _)) p hp
  rwa [dist_eq_norm,hdeq e p heU,hdeq 0 p h0U] at h

end Falconer
