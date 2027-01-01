import Falconer.ActualZoomJets
import Falconer.NormalizedSegmentPhase

/-! Uniform angular/spatial jets of the displacement-normalized zoomed
phase. The proof does not differentiate an as-yet unknown distance. -/
open Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

abbrev AngularSegmentInput (E : Type) := (E × E) × (ℝ × E)

def angularSegmentDomain (O B : Set E) : Set (AngularSegmentInput E) :=
  {p | p.1.1 ∈ O ∧ p.1.2 ∈ B ∧ p.1.2 + p.2.1 • p.2.2 ∈ B}

noncomputable def zoomSegmentPhase (Ψ : ℝ × (E × E) → ℝ)
    (w : ℝ × AngularSegmentInput E) : ℝ :=
  normalizedSegmentPhase
    (spatialPhaseDifferential (fun p : (ℝ × E) × (ℝ × E) ↦ Ψ (p.1.1,p.1.2,p.2.2)))
    (w.1,w.2.1.1) (0,w.2.1.2) w.2.2.1 (0,w.2.2.2)

omit [CompleteSpace E] in
theorem zoomSegmentPhase_data {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ) :
    let V := angularSegmentDomain O B
    IsOpen V ∧ ContDiffOn ℝ ∞ (zoomSegmentPhase Ψ) (Ioo (-δ) δ ×ˢ V) ∧
    (∀ p ∈ V, zoomSegmentPhase Ψ (0,p) = ⟪p.2.2,radialNormalize p.1.1⟫_ℝ) ∧
    ∀ e p, (e,p) ∈ Ioo (-δ) δ ×ˢ V →
      Ψ (e,(p.1.1,p.1.2 + p.2.1 • p.2.2)) - Ψ (e,p.1) =
        p.2.1 * zoomSegmentPhase Ψ (e,p) := by
  let V := angularSegmentDomain O B
  let L : (ℝ × E) × (ℝ × E) → ℝ × (E × E) := fun p ↦ (p.1.1,p.1.2,p.2.2)
  let A := L ⁻¹' (Ioo (-δ) δ ×ˢ (O ×ˢ B))
  let φ := Ψ ∘ L
  let J : ℝ × AngularSegmentInput E → ((ℝ × E) × (ℝ × E)) × (ℝ × (ℝ × E)) :=
    fun w ↦ (((w.1,w.2.1.1),(0,w.2.1.2)),(w.2.2.1,(0,w.2.2.2)))
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
  have hJ : ContDiff ℝ ∞ J :=
    ((contDiff_fst.prodMk (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_const.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  have hA : IsOpen A := (isOpen_Ioo.prod (hO.prod hB)).preimage hL.continuous
  have hφ : ContDiffOn ℝ ∞ φ A := hΨ.comp hL.contDiffOn (fun _ h ↦ h)
  have hV : IsOpen V :=
    ((hO.preimage (continuous_fst.comp continuous_fst)).inter
      ((hB.preimage (continuous_snd.comp continuous_fst)).inter
        (hB.preimage ((continuous_snd.comp continuous_fst).add
          ((continuous_fst.comp continuous_snd).smul (continuous_snd.comp continuous_snd))))))
  have hseg (e : ℝ) (p : AngularSegmentInput E) (h : (e,p) ∈ Ioo (-δ) δ ×ˢ V) :
      ∀ t ∈ Icc (0:ℝ) 1,
        ((e,p.1.1),(0,p.1.2) + (t*p.2.1) • ((0:ℝ),p.2.2)) ∈ A := by
    intro t ht
    have hB₁ := h.2.2.1
    have hB₂ := h.2.2.2
    have hx := hcB hB₁ hB₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1-t) • p.1.2 + t • (p.1.2 + p.2.1 • p.2.2) =
        p.1.2 + (t*p.2.1) • p.2.2 := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, mul_smul]
    rw [heq] at hx
    exact ⟨h.1,h.2.1,hx⟩
  refine ⟨hV,?_,?_,?_⟩
  · rintro ⟨e,p⟩ h
    have H := contDiffAt_normalizedSegmentPhase_of_smooth_phase hA hφ
      (e,p.1.1) (0,p.1.2) (0,p.2.2) p.2.1 (hseg e p h)
    exact (H.comp (e,p) hJ.contDiffAt).contDiffWithinAt
  · intro p hp
    have hz : ((0:ℝ),p) ∈ Ioo (-δ) δ ×ˢ V := ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hp⟩
    unfold zoomSegmentPhase
    rw [real_inner_comm (radialNormalize p.1.1) p.2.2]
    apply normalizedSegmentPhase_constant_spatial _ _ _ _ _ ((innerSL ℝ (radialNormalize p.1.1)).comp (ContinuousLinearMap.snd ℝ ℝ E))
    intro t ht
    let x := p.1.2 + (t*p.2.1) • p.2.2
    have hx : x ∈ B := (hseg 0 p hz t ht).2.2
    have hpA : (((0:ℝ),p.1.1),((0:ℝ),x)) ∈ A :=
      ⟨hz.1,hp.1,hx⟩
    have hd := ((hφ.contDiffAt (hA.mem_nhds hpA)).differentiableAt (by simp)).hasFDerivAt
    let path : ℝ → (ℝ × E) × (ℝ × E) :=
      fun u ↦ ((0,p.1.1),(0,x + u • p.2.2))
    have hline : HasDerivAt path (0,(0,p.2.2)) 0 := by
      have hh := (((hasDerivAt_id (0:ℝ)).smul_const p.2.2).const_add x)
      exact (hasDerivAt_const (0:ℝ) ((0:ℝ),p.1.1)).prodMk
        ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (by simpa using hh))
    have hpath0 : path 0 = ((0,p.1.1),(0,x)) := by simp [path]
    have hder := (hpath0.symm ▸ hd).comp_hasDerivAt 0 hline
    have hflatloc : (φ ∘ path) =ᶠ[𝓝 0]
        (fun u : ℝ ↦ ⟪x,radialNormalize p.1.1⟫_ℝ + u * ⟪p.2.2,radialNormalize p.1.1⟫_ℝ) := by
      have hlin : Continuous (fun u : ℝ ↦ x + u • p.2.2) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hloc : ∀ᶠ u in 𝓝 (0:ℝ), x + u • p.2.2 ∈ B :=
        hlin.continuousAt.eventually_mem (hB.mem_nhds (by simpa using hx))
      filter_upwards [hloc] with u hxu
      change Ψ (0,p.1.1,x+u • p.2.2) = _
      rw [hflat _ hp.1 _ hxu,inner_add_left,real_inner_smul_left]
    have hlin' := ((hasDerivAt_id (0:ℝ)).mul_const ⟪p.2.2,radialNormalize p.1.1⟫_ℝ).const_add
      ⟪x,radialNormalize p.1.1⟫_ℝ
    have he := hflatloc.deriv_eq (𝕜 := ℝ)
    have hlin'' : HasDerivAt (fun u : ℝ ↦ ⟪x,radialNormalize p.1.1⟫_ℝ +
        u * ⟪p.2.2,radialNormalize p.1.1⟫_ℝ)
        ⟪p.2.2,radialNormalize p.1.1⟫_ℝ 0 := by
      simpa only [id_eq,one_mul] using hlin'
    rw [hder.deriv,hlin''.deriv,hpath0] at he
    simpa [spatialPhaseDifferential,φ,L,x,real_inner_comm] using he
  · intro e p hp
    exact phaseGap_eq_mul_normalizedSegmentPhase_of_contDiffOn hA hφ
      (e,p.1.1) (0,p.1.2) (0,p.2.2) p.2.1 (hseg e p hp)

omit [CompleteSpace E] in
/-- Uniform convergence of every fixed-order joint jet on compact
segment parameters, including zero signed displacement. -/
theorem zoomSegmentPhase_uniform_jets {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (k : ℕ) {K : Set (AngularSegmentInput E)} (hK : IsCompact K)
    (hKV : K ⊆ angularSegmentDomain O B) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ p ∈ K,
      dist (iteratedFDeriv ℝ k (fun v ↦ zoomSegmentPhase Ψ (e,v)) p)
        (iteratedFDeriv ℝ k
          (fun v : AngularSegmentInput E ↦ ⟪v.2.2,radialNormalize v.1.1⟫_ℝ) p) < η := by
  obtain ⟨hV,hH,hf,_⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  have hcollar : Icc (-(δ/2)) (δ/2) ×ˢ K ⊆
      Ioo (-δ) δ ×ˢ angularSegmentDomain O B := by
    intro w hw
    have hmem : w.1 ∈ Icc (-(δ/2)) (δ/2) := hw.1
    exact ⟨⟨by linarith [hmem.1],by linarith [hmem.2]⟩,hKV hw.2⟩
  obtain ⟨ε,hε,H⟩ := compact_uniform_iteratedFDeriv_parameter_zero_open
    (isOpen_Ioo.prod hV) hH k hK (half_pos hδ) hcollar hη
  refine ⟨ε,hε,fun e he p hp ↦ ?_⟩
  have hloc : (fun v ↦ zoomSegmentPhase Ψ (0,v)) =ᶠ[𝓝 p]
      (fun v : AngularSegmentInput E ↦ ⟪v.2.2,radialNormalize v.1.1⟫_ℝ) := by
    filter_upwards [hV.mem_nhds (hKV hp)] with q hq
    exact hf q hq
  have hl : (fun v ↦ zoomSegmentPhase Ψ (0,v)) =ᶠ[𝓝[(univ : Set (AngularSegmentInput E))] p]
      (fun v : AngularSegmentInput E ↦ ⟪v.2.2,radialNormalize v.1.1⟫_ℝ) := by simpa using hloc
  have hz := hl.iteratedFDerivWithin_eq (𝕜 := ℝ) (hf p (hKV hp)) k
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at hz
  simpa only [hz] using H e he p hp

end Falconer
