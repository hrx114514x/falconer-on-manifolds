import Falconer.ActualMetricPhase
import Falconer.CompactFiberJets

/-! The signed inverse time divided by the coordinate zoom is smooth
through zoom zero. Its joint angular and spatial jets converge uniformly
on compact subsets to the jets of the flat linear phase. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_actual_metricPhase_zoom_jets {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C)
    {S : ℝ} (hS : 0 < S) (hnz : ∃ x : E, ‖x‖ ≠ 0) :
    ∃ δ > (0:ℝ), ∃ Ψ : ℝ × (E × E) → ℝ,
      let V := O ×ˢ ball (0:E) (S/4)
      ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ V) ∧
      (∀ p ∈ V, Ψ (0,p) = ⟪p.2,radialNormalize p.1⟫_ℝ) ∧
      (∀ e q z, (e,(q,z)) ∈ Ioo (-δ) δ ×ˢ V →
        (e,(-q,z)) ∈ Ioo (-δ) δ ×ˢ V → Ψ (e,(-q,z)) = -Ψ (e,(q,z))) ∧
      ∀ (k : ℕ) (K : Set (E × E)), IsCompact K → K ⊆ V → ∀ η > (0:ℝ),
        ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ p ∈ K,
          dist (iteratedFDeriv ℝ k (fun v ↦ Ψ (e,v)) p)
            (iteratedFDeriv ℝ k (fun v : E × E ↦ ⟪v.2,radialNormalize v.1⟫_ℝ) p) < η := by
  obtain ⟨δ,hδ,ρ,hρ,φ,P,T,R,_,_,_,_,_,⟨ψ,hψ,_,hflat,_,hodd⟩,_⟩ :=
    exists_actual_metricPhase hU hG hp hsym h0 hG0 hC hC₀ hO hOC hS hnz
  let V := O ×ˢ ball (0:E) (S/4)
  let A := Ioo (-δ) δ ×ˢ V
  let F : ℝ × (E × E) → (ℝ × E) × E := fun w ↦ ((w.1,w.2.1),w.2.2)
  let Ψ := ψ ∘ F
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hA : IsOpen A := isOpen_Ioo.prod (hO.prod isOpen_ball)
  have hΨ : ContDiffOn ℝ ∞ Ψ A :=
    hψ.comp hF.contDiffOn (fun _ hw ↦ ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩)
  have hflat' (p : E × E) (hp : p ∈ V) : Ψ (0,p) = ⟪p.2,radialNormalize p.1⟫_ℝ :=
    hflat p.1 p.2 ⟨⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hp.1⟩,hp.2⟩
  refine ⟨δ,hδ,Ψ,hΨ,hflat',?_,?_⟩
  · intro e q z he he'
    exact hodd e q z ⟨⟨he.1,he.2.1⟩,he.2.2⟩ ⟨⟨he'.1,he'.2.1⟩,he'.2.2⟩
  · intro k K hK hKV η hη
    have hcollar : Icc (-(δ/2)) (δ/2) ×ˢ K ⊆ A := by
      intro w hw
      have hmem : w.1 ∈ Icc (-(δ/2)) (δ/2) := hw.1
      exact ⟨⟨by linarith [hmem.1],by linarith [hmem.2]⟩,hKV hw.2⟩
    obtain ⟨ε,hε,H⟩ := compact_uniform_iteratedFDeriv_parameter_zero_open hA hΨ k hK
      (half_pos hδ) hcollar hη
    refine ⟨ε,hε,fun e he p hp ↦ ?_⟩
    have hloc : (fun v ↦ Ψ (0,v)) =ᶠ[𝓝 p]
        (fun v : E × E ↦ ⟪v.2,radialNormalize v.1⟫_ℝ) := by
      filter_upwards [(hO.prod isOpen_ball).mem_nhds (hKV hp)] with q hq
      exact hflat' q hq
    have hl : (fun v ↦ Ψ (0,v)) =ᶠ[𝓝[(univ : Set (E × E))] p]
        (fun v : E × E ↦ ⟪v.2,radialNormalize v.1⟫_ℝ) := by simpa using hloc
    have hz := hl.iteratedFDerivWithin_eq (𝕜 := ℝ) (hflat' p (hKV hp)) k
    rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at hz
    simpa only [hz] using H e he p hp

end Falconer
