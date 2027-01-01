import Falconer.ActualMorseCritical
import Falconer.GnomonicCriticalWitness
import Falconer.MovingMorseData
import Falconer.ReflectedMorseCap

/-! Actual positive zoom witness: common critical branch plus one exact
Morse normalization. This is a local construction at an admitted cap. -/
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [ProperSpace V] [FiniteDimensional ℝ V]

abbrev ZoomMorseParameter (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := ℝ × GnomonicZoomParams E V

noncomputable def zoomMorseScalar (Ψ : ℝ × (E × E) → ℝ)
    (z : ZoomMorseParameter E V × V) : ℝ :=
  zoomSegmentPhase Ψ (zoomGnomonicInput (z.1.1,z.1.2,z.2))

theorem exists_zoomMorse_positive_collar
    [ProperSpace (ZoomMorseParameter E V)] [HasContDiffBump (ZoomMorseParameter E V)]
    [HasContDiffBump (ZoomMorseParameter E V × V)] :
    ∃ η > (0 : ℝ),
    ∀ {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ},
    0 < δ → IsOpen O → IsOpen R → Convex ℝ R →
    ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)) →
    (∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ) →
    ∀ {A : Set (ZoomMorseParameter E V)} {U : Set V}
      {p : ZoomMorseParameter E V} {u : V},
    IsOpen A → IsOpen U → Convex ℝ U → p ∈ A → u ∈ U →
    MapsTo (fun z : ZoomMorseParameter E V × V => zoomGnomonicInput (z.1.1,z.1.2,z.2))
      (A ×ˢ U) (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) →
    fderiv ℝ (fun v => zoomMorseScalar Ψ (p,v)) u = 0 →
    0 < zoomMorseScalar Ψ (p,u) →
    (∀ q ∈ A, ∀ v ∈ U, ‖fderiv ℝ (zoomGnomonicGradient Ψ q.1 q.2) v + 1‖ ≤ η) →
    ∃ (B : Set (ZoomMorseParameter E V)) (b : ZoomMorseParameter E V → V)
      (e : PartialHomeomorph (ZoomMorseParameter E V × V) (ZoomMorseParameter E V × V)) (r : ℝ),
      IsOpen B ∧ p ∈ B ∧ B ⊆ A ∧ 0 < r ∧ b p = u ∧ ContDiffOn ℝ ∞ b B ∧
      (∀ q ∈ B, b q ∈ U ∧ 0 < zoomMorseScalar Ψ (q,b q) ∧
        ∀ v ∈ U, fderiv ℝ (fun w => zoomMorseScalar Ψ (q,w)) v = 0 ↔ v = b q) ∧
      let D := ball p r ×ˢ ball (0 : V) (3*r)
      let K := closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r)
      e.symm (p,0) = (p,0) ∧ D ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm D ∧
      K ⊆ D ∧ IsCompact (e.symm '' K) ∧
      (∀ z ∈ D, (e.symm z).1 = z.1 ∧ z.1 ∈ B ∧
        zoomMorseScalar Ψ (z.1,b z.1 + (e.symm z).2) =
          zoomMorseScalar Ψ (z.1,b z.1) - (1/2) * ‖z.2‖^2) := by
  obtain ⟨ε,hε,hCollar⟩ := exists_positiveMorse_localGermCollar
    (P := ZoomMorseParameter E V) (V := V)
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  refine ⟨η,hη,?_⟩
  intro Ψ O R δ hδ hO hR hcR hΨ hflat A U p u hA hU hcU hp hu hdom hz hpos hh
  let F := zoomMorseScalar (V := V) Ψ
  have hFO : ContDiffOn ℝ ∞ F (A ×ˢ U) := by
    obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
    exact hZ.comp (contDiff_zoomGnomonicInput.comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).contDiffOn hdom
  obtain ⟨B,hBA,hB,hpB,b,hbp,hb,hVal,hstationary⟩ :=
    exists_zoomGnomonic_stationary_branch_on hδ hO hR hcR hΨ hflat hA hU hcU hp hu hdom hz
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1/2 : ℝ) < 1)) hh
  let B' := B ∩ (fun q => F (q,b q)) ⁻¹' Ioi 0
  have hB' : IsOpen B' := hVal.continuousOn.isOpen_inter_preimage hB isOpen_Ioi
  have hpB' : p ∈ B' := ⟨hpB,by simpa [F,hbp] using hpos⟩
  have hb' := hb.mono (show B' ⊆ B from inter_subset_left)
  have hstat : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun v => F (q,v)) (b q) = 0 := by
    filter_upwards [hB.mem_nhds hpB] with q hq
    exact ((hstationary q hq).2 (b q) (hstationary q hq).1).mpr rfl
  obtain ⟨H,hH,hHe,hHcrit,hHnorm⟩ :=
    exists_movingMorse_local_input F b p (hA.prod hU) hB' ⟨hp,hbp.symm ▸ hu⟩ hpB' hFO hb' hstat
  let C : ZoomMorseParameter E V × V → ℝ := fun z => F (z.1,b z.1 + z.2)
  have hcenter : ∀ᶠ q in 𝓝 p, morseFiberD C (q,0) = 0 := by
    have hj : Tendsto (fun q : ZoomMorseParameter E V => (q,(0 : V))) (𝓝 p) (𝓝 (p,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hj.eventually (morseFiberD_eventuallyEq hHe),hHcrit] with q he hq
    exact he.symm.trans hq
  have hnorm : ‖rieszOperator (morseFiberH (fun y => -C y) (p,0)) - 1‖ < ε := by
    have hneg : (fun y => -H y) =ᶠ[𝓝 (p,(0 : V))] (fun y => -C y) :=
      hHe.mono fun _ hy => congrArg Neg.neg hy
    rw [← morseFiberH_eq_of_eventuallyEq hneg, hHnorm, hbp]
    have hgrad : (fun v => fiberGradient F (p,v)) =ᶠ[𝓝 u] zoomGnomonicGradient Ψ p.1 p.2 := by
      filter_upwards [hU.mem_nhds hu] with v hv
      have hm : (p,v) ∈ A ×ˢ U := ⟨hp,hv⟩
      have hd := (hFO.contDiffAt ((hA.prod hU).mem_nhds hm)).differentiableAt (by simp)
      unfold fiberGradient zoomGnomonicGradient
      exact congrArg (InnerProductSpace.toDual ℝ V).symm
        (hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)).fderiv.symm
    rw [hgrad.fderiv_eq]
    exact (hh p hp u hu).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hLoc : ({z | H z = C z} ∩ Prod.fst ⁻¹' B') ∈ 𝓝 (p,(0 : V)) :=
    inter_mem hHe ((hB'.preimage continuous_fst).mem_nhds hpB')
  obtain ⟨W,hWsub,hW,hW0⟩ := _root_.mem_nhds_iff.mp hLoc
  have hCW : ContDiffOn ℝ ∞ C W := hH.contDiffOn.congr fun z hz => (hWsub hz).1.symm
  obtain ⟨e,r,hr,_,hzero,_,hD,hinv,_,hphase,hK,hComp⟩ :=
    hCollar C p hW hW0 hCW hcenter hnorm
  refine ⟨B',b,e,r,hB',hpB',inter_subset_left.trans hBA,hr,hbp,hb',?_,hzero,hD,hinv,hK,hComp,?_⟩
  · intro q hq
    exact ⟨(hstationary q hq.1).1,hq.2,(hstationary q hq.1).2⟩
  · intro z hz
    obtain ⟨hparam,hzW,hzPhase⟩ := hphase z hz
    refine ⟨hparam, hparam ▸ (hWsub hzW).2,?_⟩
    simpa only [C,hparam,add_zero] using hzPhase

/-- In the actual reflected chart negate the angular pole and frame, not
the spatial displacement direction in the segment phase. Negating both
would remove the sign change and give the wrong Gaussian. -/
theorem zoomSegmentPhase_reflected_frame {Ψ : ℝ × (E × E) → ℝ}
    {O R : Set E} {δ ε t : ℝ} (hO : IsOpen O) (hR : IsOpen R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (he : ε ∈ Ioo (-δ) δ) (e : E) (T : V →ₗᵢ[ℝ] E) (z : V) (y : E)
    (hp : gnomonicChart e T z ∈ O) (hm : -gnomonicChart e T z ∈ O)
    (ho : ∀ x ∈ R, Ψ (ε,(-gnomonicChart e T z,x)) = -Ψ (ε,(gnomonicChart e T z,x)))
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, y + (u*t) • e ∈ R) :
    zoomSegmentPhase Ψ (ε,((gnomonicChart (-e) (reflectedMorseFrame T) z,y),(t,e))) =
      -zoomMorseScalar Ψ (⟨ε,((e,T.toContinuousLinearMap),(y,t))⟩,z) := by
  have hneg : gnomonicChart (-e) (reflectedMorseFrame T) z = -gnomonicChart e T z := by
    simp only [gnomonicChart, reflectedMorseFrame_apply]
    rw [show -e + -T z = -(e + T z) by abel,smul_neg]
  rw [hneg]
  exact zoomSegmentPhase_neg_pole hO hR hΨ ho he hp hm hs

end Falconer
