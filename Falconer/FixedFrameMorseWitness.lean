import Falconer.ZoomMorseWitness
import Falconer.FixedFrameZoom

/-! The positive stationary Morse chart with independently varying displacement
and fixed angular frame. The parameter collar is open in the full product. -/
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace Falconer

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [CompleteSpace P] [ProperSpace P] [HasContDiffBump P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [ProperSpace V] [HasContDiffBump (P × V)]

/-- A near-negative-identity Hessian throughout an open convex cap makes
the local positive critical value uniquely defined there and yields its
parameter-preserving, jointly smooth Morse collar. -/
theorem exists_positive_stationaryMorse_collar :
    ∃ η > (0 : ℝ), ∀ {F : P × V → ℝ}
      {A : Set P} {U : Set V} {p : P} {u : V},
    IsOpen A → IsOpen U → Convex ℝ U → p ∈ A → u ∈ U →
    ContDiffOn ℝ ∞ F (A ×ˢ U) →
    fderiv ℝ (fun v => F (p,v)) u = 0 → 0 < F (p,u) →
    (∀ q ∈ A, ∀ v ∈ U, ‖fderiv ℝ (fun w => stationaryFiberGradient F (q,w)) v + 1‖ ≤ η) →
    ∃ (B : Set P) (b : P → V)
      (e : PartialHomeomorph (P × V) (P × V)) (r : ℝ),
      IsOpen B ∧ p ∈ B ∧ B ⊆ A ∧ 0 < r ∧ b p = u ∧ ContDiffOn ℝ ∞ b B ∧
      ContDiffOn ℝ ∞ (fun q => F (q,b q)) B ∧
      (∀ q ∈ B, b q ∈ U ∧ 0 < F (q,b q) ∧
        ∀ v ∈ U, fderiv ℝ (fun w => F (q,w)) v = 0 ↔ v = b q) ∧
      let D := ball p r ×ˢ ball (0 : V) (3*r)
      let K := closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r)
      e.symm (p,0) = (p,0) ∧ (∀ q, e (q,0) = (q,0)) ∧
      D ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm D ∧
      (∃ O : Set (P × V), IsOpen O ∧ e.symm '' D ⊆ O ∧ ContDiffOn ℝ ∞ e O) ∧
      K ⊆ D ∧ IsCompact (e.symm '' K) ∧
      (∀ z ∈ D, (e.symm z).1 = z.1 ∧ z.1 ∈ B ∧ b z.1 + (e.symm z).2 ∈ U ∧
        F (z.1,b z.1 + (e.symm z).2) = F (z.1,b z.1) - (1/2) * ‖z.2‖^2) := by
  obtain ⟨ε,hε,hCollar⟩ := exists_positiveMorse_localGermCollar (P := P) (V := V)
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  refine ⟨η,hη,?_⟩
  intro F A U p u hA hU hcU hp hu hFO hz hpos hh
  obtain ⟨B,hBA,hB,hpB,b,hbp,hb,hVal,hstationary⟩ :=
    exists_smooth_stationary_branch_on_convex_cap hA hU hcU hp hu hFO hz
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1/2 : ℝ) < 1)) hh
  let B' := B ∩ (fun q => F (q,b q)) ⁻¹' Ioi 0
  have hB' : IsOpen B' := hVal.continuousOn.isOpen_inter_preimage hB isOpen_Ioi
  have hpB' : p ∈ B' := ⟨hpB,by simpa [hbp] using hpos⟩
  have hb' := hb.mono (show B' ⊆ B from inter_subset_left)
  have hstat : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun v => F (q,v)) (b q) = 0 := by
    filter_upwards [hB.mem_nhds hpB] with q hq
    exact ((hstationary q hq).2 (b q) (hstationary q hq).1).mpr rfl
  obtain ⟨H,hH,hHe,hHcrit,hHnorm⟩ :=
    exists_movingMorse_local_input F b p (hA.prod hU) hB' ⟨hp,hbp.symm ▸ hu⟩ hpB' hFO hb' hstat
  let C : P × V → ℝ := fun z => F (z.1,b z.1 + z.2)
  have hcenter : ∀ᶠ q in 𝓝 p, morseFiberD C (q,0) = 0 := by
    have hj : Tendsto (fun q : P => (q,(0 : V))) (𝓝 p) (𝓝 (p,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hj.eventually (morseFiberD_eventuallyEq hHe),hHcrit] with q he hq
    exact he.symm.trans hq
  have hnorm : ‖rieszOperator (morseFiberH (fun y => -C y) (p,0)) - 1‖ < ε := by
    have hneg : (fun y => -H y) =ᶠ[𝓝 (p,(0 : V))] (fun y => -C y) :=
      hHe.mono fun _ hy => congrArg Neg.neg hy
    rw [← morseFiberH_eq_of_eventuallyEq hneg, hHnorm, hbp]
    have hgrad : (fun v => fiberGradient F (p,v)) =ᶠ[𝓝 u]
        (fun v => stationaryFiberGradient F (p,v)) := by
      filter_upwards [hU.mem_nhds hu] with v hv
      have hd := (hFO.contDiffAt ((hA.prod hU).mem_nhds (show (p,v) ∈ A ×ˢ U from ⟨hp,hv⟩))).differentiableAt (by simp)
      unfold fiberGradient stationaryFiberGradient
      exact congrArg (InnerProductSpace.toDual ℝ V).symm
        (hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)).fderiv.symm
    rw [hgrad.fderiv_eq]
    exact (hh p hp u hu).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hLoc : ({z : P × V | H z = C z} ∩ Prod.fst ⁻¹' B') ∈ 𝓝 (p,(0 : V)) :=
    inter_mem hHe ((hB'.preimage continuous_fst).mem_nhds hpB')
  have hMap : ContinuousAt (fun z : P × V => b z.1 + z.2) (p,0) :=
    ((hb'.continuousOn.continuousAt (hB'.mem_nhds hpB')).comp continuousAt_fst).add continuousAt_snd
  have hLoc' : ({z : P × V | H z = C z} ∩ Prod.fst ⁻¹' B') ∩
      (fun z : P × V => b z.1 + z.2) ⁻¹' U ∈ 𝓝 (p,(0 : V)) := by
    exact inter_mem hLoc (hMap.preimage_mem_nhds (hU.mem_nhds (by simpa [hbp] using hu)))
  obtain ⟨W,hWsub,hW,hW0⟩ := _root_.mem_nhds_iff.mp hLoc'
  have hCW : ContDiffOn ℝ ∞ C W := hH.contDiffOn.congr fun z hz => (hWsub hz).1.1.symm
  obtain ⟨e,r,hr,_,hzero,hsection,hD,hinv,hfore,hphase,hK,hComp⟩ :=
    hCollar C p hW hW0 hCW hcenter hnorm
  refine ⟨B',b,e,r,hB',hpB',inter_subset_left.trans hBA,hr,hbp,hb',hVal.mono inter_subset_left,?_,
    hzero,hsection,hD,hinv,hfore,hK,hComp,?_⟩
  · intro q hq
    exact ⟨(hstationary q hq.1).1,hq.2,(hstationary q hq.1).2⟩
  · intro z hz
    obtain ⟨hparam,hzW,hzPhase⟩ := hphase z hz
    refine ⟨hparam, hparam ▸ (hWsub hzW).1.2, ?_,?_⟩
    · have hv := (hWsub hzW).2
      change b (e.symm z).1 + (e.symm z).2 ∈ U at hv
      rwa [hparam] at hv
    · simpa only [C,hparam,add_zero] using hzPhase


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

abbrev FixedFrameMorseParameter (E : Type) := ℝ × FixedFrameSegment E

/-- This map leaves the displacement direction independent of the fixed pole. -/
noncomputable def fixedFrameMorseInput (e : E) (T : V →ₗᵢ[ℝ] E)
    (z : FixedFrameMorseParameter E × V) : ℝ × AngularSegmentInput E :=
  (z.1.1,((gnomonicChart e T z.2,z.1.2.1),z.1.2.2))

theorem contDiff_fixedFrameMorseInput (e : E) (T : V →ₗᵢ[ℝ] E) :
    ContDiff ℝ ∞ (fixedFrameMorseInput e T) := by
  unfold fixedFrameMorseInput
  exact (contDiff_fst.comp contDiff_fst).prodMk
    ((((gnomonicChart_contDiff e T).comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))

/-- Actual smooth phase on a full parameter-fiber collar, arranged in the
product order used by the parameter-preserving Morse chart. -/
theorem fixedFrameMorseScalar_contDiffOn
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (e : E) (T : V →ₗᵢ[ℝ] E) {S : Set (FixedFrameMorseParameter E × V)}
    (hdom : MapsTo (fixedFrameMorseInput e T) S (Ioo (-δ) δ ×ˢ angularSegmentDomain O R)) :
    ContDiffOn ℝ ∞ (fun z : FixedFrameMorseParameter E × V =>
      fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,z.2)) S := by
  obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  exact hZ.comp (contDiff_fixedFrameMorseInput e T).contDiffOn hdom


/-- Positive exact quadratic collar for a stationary point in a fixed frame,
valid for independent displacement direction, supplied convex Hessian
budget and an actual positive critical witness. -/
theorem exists_fixedFrameZoom_positiveMorse_collar
    [ProperSpace (FixedFrameMorseParameter E)] [HasContDiffBump (FixedFrameMorseParameter E)]
    [HasContDiffBump (FixedFrameMorseParameter E × V)] :
    ∃ η > (0 : ℝ),
    ∀ {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ},
    0 < δ → IsOpen O → IsOpen R → Convex ℝ R →
    ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)) →
    (∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ) →
    ∀ (e : E) (T : V →ₗᵢ[ℝ] E)
      {A : Set (FixedFrameMorseParameter E)} {U : Set V}
      {p : FixedFrameMorseParameter E} {u : V},
    IsOpen A → IsOpen U → Convex ℝ U → p ∈ A → u ∈ U →
    MapsTo (fixedFrameMorseInput e T) (A ×ˢ U) (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) →
    fderiv ℝ (fun v => fixedFrameZoomScalar Ψ e T (p.1,p.2,v)) u = 0 →
    0 < fixedFrameZoomScalar Ψ e T (p.1,p.2,u) →
    (∀ q ∈ A, ∀ v ∈ U, ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T q.1 q.2) v + 1‖ ≤ η) →
    ∃ (B : Set (FixedFrameMorseParameter E)) (b : FixedFrameMorseParameter E → V)
      (m : PartialHomeomorph (FixedFrameMorseParameter E × V) (FixedFrameMorseParameter E × V))
      (r : ℝ),
      IsOpen B ∧ p ∈ B ∧ B ⊆ A ∧ 0 < r ∧ b p = u ∧ ContDiffOn ℝ ∞ b B ∧
      ContDiffOn ℝ ∞ (fun q => fixedFrameZoomScalar Ψ e T (q.1,q.2,b q)) B ∧
      (∀ q ∈ B, b q ∈ U ∧ 0 < fixedFrameZoomScalar Ψ e T (q.1,q.2,b q) ∧
        ∀ v ∈ U, fderiv ℝ (fun w => fixedFrameZoomScalar Ψ e T (q.1,q.2,w)) v = 0 ↔ v = b q) ∧
      let D := ball p r ×ˢ ball (0 : V) (3*r)
      let K := closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r)
      m.symm (p,0) = (p,0) ∧ (∀ q, m (q,0) = (q,0)) ∧
      D ⊆ m.target ∧ ContDiffOn ℝ ∞ m.symm D ∧
      (∃ W : Set (FixedFrameMorseParameter E × V), IsOpen W ∧
        m.symm '' D ⊆ W ∧ ContDiffOn ℝ ∞ m W) ∧
      K ⊆ D ∧ IsCompact (m.symm '' K) ∧
      (∀ z ∈ D, (m.symm z).1 = z.1 ∧ z.1 ∈ B ∧ b z.1 + (m.symm z).2 ∈ U ∧
        fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1 + (m.symm z).2) =
          fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1) - (1/2) * ‖z.2‖^2) := by
  obtain ⟨η,hη,hM⟩ := exists_positive_stationaryMorse_collar (P := FixedFrameMorseParameter E) (V := V)
  refine ⟨η,hη,?_⟩
  intro Ψ O R δ hδ hO hR hcR hΨ hflat e T A U p u hA hU hcU hp hu hdom hz hpos hh
  exact hM hA hU hcU hp hu
    (fixedFrameMorseScalar_contDiffOn hδ hO hR hcR hΨ hflat e T hdom) hz hpos hh


/-- The actual fiber Hessian norm is continuous on an open segment collar. -/
theorem fixedFrameMorse_hessianNorm_continuousOn
    {Ψ : ℝ × (E × E) → ℝ} (e : E) (T : V →ₗᵢ[ℝ] E)
    {S : Set (FixedFrameMorseParameter E × V)}
    (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (fun z : FixedFrameMorseParameter E × V =>
      fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,z.2)) S) :
    ContinuousOn (fun z : FixedFrameMorseParameter E × V =>
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T z.1.1 z.1.2) z.2 + 1‖) S := by
  let Q := FixedFrameMorseParameter E
  let F : Q × V → ℝ := fun z => fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,z.2)
  let G : Q × V → V := stationaryFiberGradient F
  have hG : ContDiffOn ℝ ∞ G S := fun z hz =>
    (contDiffAt_stationaryFiberGradient (hF.contDiffAt (hS.mem_nhds hz)) (by simp)).contDiffWithinAt
  let D := (ContinuousLinearMap.compL ℝ V (Q × V) V).flip (ContinuousLinearMap.inr ℝ Q V)
  have hD : ContinuousOn (fun z => D (fderiv ℝ G z)) S :=
    D.continuous.comp_continuousOn (hG.continuousOn_fderiv_of_isOpen hS (by simp))
  apply ((hD.add continuousOn_const).norm : ContinuousOn (fun z => ‖D (fderiv ℝ G z) + 1‖) S).congr
  intro z hz
  rcases z with ⟨p,v⟩
  have h := ((hG.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h' : fderiv ℝ (fixedFrameZoomGradient Ψ e T p.1 p.2) v = D (fderiv ℝ G (p,v)) :=
    (h.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) p v)).fderiv
  change ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T p.1 p.2) v + 1‖ = ‖D (fderiv ℝ G (p,v)) + 1‖
  rw [h']

/-- Only a compact closed chart ball at a single parameter needs a strict
Hessian bound; the tube lemma supplies one open parameter neighborhood
controlling the full ball without restricting parameter directions. -/
theorem exists_fixedFrameMorse_open_collar
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (e : E) (T : V →ₗᵢ[ℝ] E) {p : FixedFrameMorseParameter E} {s η : ℝ}
    (hdom : MapsTo (fixedFrameMorseInput e T) ({p} ×ˢ closedBall (0 : V) s)
      (Ioo (-δ) δ ×ˢ angularSegmentDomain O R))
    (hh : ∀ v ∈ closedBall (0 : V) s,
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T p.1 p.2) v + 1‖ < η) :
    ∃ A : Set (FixedFrameMorseParameter E), IsOpen A ∧ p ∈ A ∧
      MapsTo (fixedFrameMorseInput e T) (A ×ˢ closedBall (0 : V) s)
        (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) ∧
      ∀ q ∈ A, ∀ v ∈ closedBall (0 : V) s,
        ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T q.1 q.2) v + 1‖ < η := by
  let S := (fixedFrameMorseInput e T) ⁻¹' (Ioo (-δ) δ ×ˢ angularSegmentDomain O R)
  obtain ⟨hopen,_,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  have hS : IsOpen S := (isOpen_Ioo.prod hopen).preimage (contDiff_fixedFrameMorseInput e T).continuous
  have hFs := fixedFrameMorseScalar_contDiffOn hδ hO hR hcR hΨ hflat e T
    (S := S) (fun _ hz => hz)
  exact exists_open_parameter_of_compact_strict_bound hS (isCompact_closedBall _ _)
    (fixedFrameMorse_hessianNorm_continuousOn e T hS hFs) hdom hh


/-- Actual Morse collar from only closed-ball strict estimates at the base point. -/
theorem exists_fixedFrameZoom_positiveMorse_of_closedBall
    [ProperSpace (FixedFrameMorseParameter E)] [HasContDiffBump (FixedFrameMorseParameter E)]
    [HasContDiffBump (FixedFrameMorseParameter E × V)] :
    ∃ η > (0 : ℝ),
    ∀ {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ},
    0 < δ → IsOpen O → IsOpen R → Convex ℝ R →
    ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)) →
    (∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ) →
    ∀ (e : E) (T : V →ₗᵢ[ℝ] E)
      {p : FixedFrameMorseParameter E} {u : V} {s : ℝ},
    u ∈ ball (0 : V) s →
    MapsTo (fixedFrameMorseInput e T) ({p} ×ˢ closedBall (0 : V) s) (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) →
    fderiv ℝ (fun v => fixedFrameZoomScalar Ψ e T (p.1,p.2,v)) u = 0 →
    0 < fixedFrameZoomScalar Ψ e T (p.1,p.2,u) →
    (∀ v ∈ closedBall (0 : V) s, ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T p.1 p.2) v + 1‖ < η) →
    ∃ (B : Set (FixedFrameMorseParameter E)) (b : FixedFrameMorseParameter E → V)
      (m : PartialHomeomorph (FixedFrameMorseParameter E × V) (FixedFrameMorseParameter E × V))
      (r : ℝ),
      IsOpen B ∧ p ∈ B ∧  0 < r ∧ b p = u ∧ ContDiffOn ℝ ∞ b B ∧
      ContDiffOn ℝ ∞ (fun q => fixedFrameZoomScalar Ψ e T (q.1,q.2,b q)) B ∧
      (∀ q ∈ B, b q ∈ ball (0 : V) s ∧ 0 < fixedFrameZoomScalar Ψ e T (q.1,q.2,b q) ∧
        ∀ v ∈ ball (0 : V) s, fderiv ℝ (fun w => fixedFrameZoomScalar Ψ e T (q.1,q.2,w)) v = 0 ↔ v = b q) ∧
      let D := ball p r ×ˢ ball (0 : V) (3*r)
      let K := closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r)
      m.symm (p,0) = (p,0) ∧ (∀ q, m (q,0) = (q,0)) ∧
      D ⊆ m.target ∧ ContDiffOn ℝ ∞ m.symm D ∧
      (∃ W : Set (FixedFrameMorseParameter E × V), IsOpen W ∧
        m.symm '' D ⊆ W ∧ ContDiffOn ℝ ∞ m W) ∧
      K ⊆ D ∧ IsCompact (m.symm '' K) ∧
      (∀ z ∈ D, (m.symm z).1 = z.1 ∧ z.1 ∈ B ∧ b z.1 + (m.symm z).2 ∈ ball (0 : V) s ∧
        fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1 + (m.symm z).2) =
          fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1) - (1/2) * ‖z.2‖^2) := by
  obtain ⟨η,hη,hM⟩ := exists_fixedFrameZoom_positiveMorse_collar (E := E) (V := V)
  refine ⟨η,hη,?_⟩
  intro Ψ O R δ hδ hO hR hcR hΨ hflat e T p u s hu hdom hz hpos hh
  obtain ⟨A,hA,hp,hDA,hHA⟩ := exists_fixedFrameMorse_open_collar hδ hO hR hcR hΨ hflat e T hdom hh
  obtain ⟨B,b,m,r,hB,hpB,_,hrest⟩ :=
    hM hδ hO hR hcR hΨ hflat e T hA isOpen_ball (convex_ball _ _) hp hu
      (hDA.mono (Set.prod_mono Subset.rfl ball_subset_closedBall) Subset.rfl) hz hpos
      (fun q hq v hv => (hHA q hq v (ball_subset_closedBall hv)).le)
  exact ⟨B,b,m,r,hB,hpB,hrest⟩

end Falconer
