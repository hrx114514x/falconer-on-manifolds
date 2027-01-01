import Falconer.MetricPhaseVariation
import Falconer.MetricInverseRayFamily

/-! The first differential of the signed inverse ray phase on its common
open domain. Neither an inverse matrix derivative nor a smooth metric log
is used in this identity. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

abbrev MetricPhaseInput (E : Type) := (ℝ × E) × E

theorem metricPhase_fderiv_from_smooth_ray_data
    {G : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {A : Set (MetricPhaseInput E)} (hA : IsOpen A)
    {a p n : MetricPhaseInput E → E} {τ : MetricPhaseInput E → ℝ}
    (ha : ContDiffOn ℝ ∞ a A) (hpc : ContDiffOn ℝ ∞ p A)
    (hn : ContDiffOn ℝ ∞ n A) (hτ : ContDiffOn ℝ ∞ τ A)
    {R : ℝ × (E × E) → E × E} {ρ : ℝ} (hρ : 0 < ρ)
    {B : Set (E × E)}
    (hR : ContDiffOn ℝ ∞ R (Ioo (-2*ρ) (2*ρ) ×ˢ B))
    (hdata : ∀ w ∈ A,
      let c := fun t : ℝ ↦ R (t,(p w,n w))
      (p w,n w) ∈ B ∧ |τ w| ≤ ρ ∧ c 0 = (p w,n w) ∧ (c (τ w)).1 = w.1.1 • w.2 ∧
      ⟪a w,p w⟫_ℝ = 0 ∧ n w = movingMetricNormal (G (p w)).inverse (a w) ∧
      ∀ t ∈ Ioo (-2*ρ) (2*ρ), (c t).1 ∈ U ∧
        HasDerivAt (fun r ↦ (c r).1) (c t).2 t ∧
        HasDerivAt (fun r ↦ (c r).2)
          (-metricSprayCoefficient G (c t).1 (c t).2 (c t).2) t ∧
        ⟪G (c t).1 (c t).2,(c t).2⟫_ℝ = 1)
    {w : MetricPhaseInput E} (hw : w ∈ A) (h : MetricPhaseInput E) :
    let x := w.1.1 • w.2
    let T := (R (τ w,(p w,n w))).2
    fderiv ℝ τ w h = ⟪G x T,w.1.1 • h.2 + h.1.1 • w.2⟫_ℝ +
      (Real.sqrt ⟪a w,(G (p w)).inverse (a w)⟫_ℝ)⁻¹ * ⟪p w,fderiv ℝ a w h⟫_ℝ := by
  dsimp only
  let L : ℝ → MetricPhaseInput E := fun s ↦ w + s • h
  have hL : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hL0 : L 0 = w := by simp [L]
  let O := L ⁻¹' A
  let I := Ioo (-2*ρ) (2*ρ)
  have hO : IsOpen O := hA.preimage hL.continuous
  have hO0 : (0:ℝ) ∈ O := by change L 0 ∈ A; rwa [hL0]
  have hI0 : (0:ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have hLt : HasDerivAt L h 0 := by
    simpa [L] using (((hasDerivAt_id (0:ℝ)).smul_const h).const_add w)
  let args : ℝ × ℝ → ℝ × (E × E) :=
    fun b ↦ (b.2,(p (L b.1),n (L b.1)))
  let Q : ℝ × ℝ → E × E := R ∘ args
  let q : ℝ × ℝ → E := fun b ↦ (Q b).1
  let V : ℝ × ℝ → E := fun b ↦ (Q b).2
  have hlc : ContDiffOn ℝ ∞ (fun b : ℝ × ℝ ↦ L b.1) (O ×ˢ I) :=
    (hL.comp contDiff_fst).contDiffOn
  have hlm : MapsTo (fun b : ℝ × ℝ ↦ L b.1) (O ×ˢ I) A := fun _ h ↦ h.1
  have hac : ContDiffOn ℝ ∞ args (O ×ˢ I) :=
    contDiff_snd.contDiffOn.prodMk ((hpc.comp hlc hlm).prodMk (hn.comp hlc hlm))
  have hqm : MapsTo args (O ×ˢ I) (I ×ˢ B) := fun b hb ↦
    ⟨hb.2,(hdata (L b.1) hb.1).1⟩
  have hqc : ContDiffOn ℝ ∞ q (O ×ˢ I) := (hR.comp hac hqm).fst
  have hq (s : ℝ) (hs : s ∈ O) (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ 2 q (s,t) :=
    (hqc.contDiffAt ((hO.prod isOpen_Ioo).mem_nhds ⟨hs,ht⟩)).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hT0 (s : ℝ) (hs : s ∈ O) : Q (s,0) = (p (L s),n (L s)) :=
    (hdata _ hs).2.2.1
  have hn0 (s : ℝ) (hs : s ∈ O) :
      V (s,0) = movingMetricNormal (G (q (s,0))).inverse (a (L s)) := by
    change (Q (s,0)).2 = movingMetricNormal (G (Q (s,0)).1).inverse (a (L s))
    rw [hT0 s hs]
    exact (hdata _ hs).2.2.2.2.2.1
  have hp0 (s : ℝ) (hs : s ∈ O) : ⟪a (L s),q (s,0)⟫_ℝ = 0 := by
    change ⟪a (L s),(Q (s,0)).1⟫_ℝ = 0
    rw [hT0 s hs]
    exact (hdata _ hs).2.2.2.2.1
  have hF (s : ℝ) (hs : s ∈ O) (t : ℝ) (ht : t ∈ I) :=
    (hdata (L s) hs).2.2.2.2.2.2 t ht
  have hτd : HasDerivAt (fun s ↦ τ (L s)) (fderiv ℝ τ w h) 0 := by
    have hh := ((hτ.contDiffAt (hA.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    rw [← hL0] at hh
    simpa only [Function.comp_def,hL0] using hh.comp_hasDerivAt 0 hLt
  have had : HasDerivAt (fun s ↦ a (L s)) (fderiv ℝ a w h) 0 := by
    have hh := ((ha.contDiffAt (hA.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    rw [← hL0] at hh
    simpa only [Function.comp_def,hL0] using hh.comp_hasDerivAt 0 hLt
  have ht : τ (L 0) ∈ I := by
    have hb := (hdata _ hO0).2.1
    have hz := abs_lt.mp (hb.trans_lt (by linarith : ρ < 2*ρ))
    exact ⟨by linarith [hz.1],hz.2⟩
  have he (s : ℝ) (hs : s ∈ O) : q (s,τ (L s)) = (L s).1.1 • (L s).2 :=
    (hdata _ hs).2.2.2.1
  have hd₀ := (ContinuousLinearMap.fst ℝ (ℝ × E) E).hasFDerivAt.comp_hasDerivAt 0 hLt
  have hd₁ : HasDerivAt (fun s ↦ (L s).1.1) h.1.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 hd₀
  have hd₂ : HasDerivAt (fun s ↦ (L s).2) h.2 0 :=
    (ContinuousLinearMap.snd ℝ (ℝ × E) E).hasFDerivAt.comp_hasDerivAt 0 hLt
  have hd : HasDerivAt (fun s ↦ q (s,τ (L s)))
      (w.1.1 • h.2 + h.1.1 • w.2) 0 := by
    have hh := hd₁.smul hd₂
    rw [hL0] at hh
    exact hh.congr_of_eventuallyEq ((show ∀ᶠ s in 𝓝 (0:ℝ), s ∈ O from hO.mem_nhds hO0).mono fun s hs ↦ he s hs)
  have H := metricPhase_deriv_of_ray_variation hU hG hp hsym isOpen_Ioo (convex_Ioo _ _)
    hO hO0 hI0 had hτd ht hq hn0 hp0 hF hd
  have hx := he 0 hO0
  have hv : V (0,τ (L 0)) = (R (τ w,(p w,n w))).2 := by simp [V,Q,args,hL0]
  have hp' : q (0,0) = p w := by
    change (Q (0,0)).1 = p w
    rw [hT0 0 hO0,hL0]
  rwa [hx,hv,hp',hL0] at H

end Falconer
