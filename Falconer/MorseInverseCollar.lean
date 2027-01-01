import Falconer.RecenterMorse
import Falconer.FlowJointEquation
import Mathlib.Topology.MetricSpace.ProperSpace

/-! A single local Morse inverse supplies a product collar with fixed
Gaussian radius and compact inverse support. The collar is chosen after
fixing the finite derivative order, as required by `ContDiffAt` at order ∞. -/

open Set Filter Metric
open scoped Topology ContDiff

namespace Falconer

variable {P V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

theorem morseInverse_productCollar
    (e : PartialHomeomorph (P × V) (P × V)) (p : P) (N : ℕ)
    (ht : (p,0) ∈ e.target) (hs : ContDiffAt ℝ ∞ e.symm (p,0))
    (hp : ∀ y ∈ e.target, (e.symm y).1 = y.1)
    (G : P × V → Prop) (hG : ∀ᶠ y in 𝓝 (p,(0 : V)), G y) :
    ∃ r > 0,
      let D := ball p r ×ˢ ball (0 : V) (3*r)
      let K := closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r)
      D ⊆ e.target ∧ ContDiffOn ℝ N e.symm D ∧
      (∀ y ∈ D, (e.symm y).1 = y.1 ∧ G y) ∧
      K ⊆ D ∧ IsCompact (e.symm '' K) ∧ e.symm '' K ⊆ e.source := by
  obtain ⟨S,hS,hreg⟩ := hs.contDiffOn (m := (N : WithTop ℕ∞)) (WithTop.coe_le_coe.mpr le_top) (by simp)
  have hoth : (e.target ∩ S ∩ {y | G y}) ∈ 𝓝 (p,(0 : V)) :=
    inter_mem (inter_mem (e.open_target.mem_nhds ht) hS) hG
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp hoth
  let r := ρ/4
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,?_⟩
  dsimp only
  have hD : ball p r ×ˢ ball (0 : V) (3*r) ⊆ e.target ∩ S ∩ {y | G y} := by
    apply Subset.trans _ hsub
    rw [← ball_prod_same]
    intro y hy
    exact ⟨ball_subset_ball (by dsimp [r]; linarith) hy.1,
      ball_subset_ball (by dsimp [r]; linarith) hy.2⟩
  have hT : ball p r ×ˢ ball (0 : V) (3*r) ⊆ e.target :=
    fun y hy => (hD hy).1.1
  have hK : closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r) ⊆
      ball p r ×ˢ ball (0 : V) (3*r) := by
    intro y hy
    exact ⟨closedBall_subset_ball (by linarith) hy.1,
      closedBall_subset_ball (by linarith) hy.2⟩
  exact ⟨hT, hreg.mono (fun y hy => (hD hy).1.2),
    fun y hy => ⟨hp y (hT hy), (hD hy).2⟩, hK,
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (e.continuousOn_symm.mono (hK.trans hT)),
    fun z ⟨y,hy,hyz⟩ => hyz ▸ e.map_target (hT (hK hy))⟩


/-- A truly smooth forward chart with an invertible base derivative
gives one C∞ target collar. This is stronger than pointwise C∞ of the inverse
at the base and explicitly uses the open source regularity. -/
theorem morseInverse_smoothProductCollar
    (e : PartialHomeomorph (P × V) (P × V)) (p : P)
    (ht : (p,0) ∈ e.target)
    (L : (P × V) ≃L[ℝ] (P × V))
    (hL : HasFDerivAt e (L : (P × V) →L[ℝ] (P × V)) (e.symm (p,0)))
    {O : Set (P × V)} (hO : IsOpen O) (hzO : e.symm (p,0) ∈ O)
    (hsm : ContDiffOn ℝ ∞ e O)
    (hp : ∀ y ∈ e.target, (e.symm y).1 = y.1)
    (G : P × V → Prop) (hG : ∀ᶠ y in 𝓝 (p,(0 : V)), G y) :
    ∃ r > 0,
      let D := ball p r ×ˢ ball (0 : V) (3*r)
      let K := closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r)
      D ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm D ∧
      (∀ y ∈ D, (e.symm y).1 = y.1 ∧ G y ∧ e.symm y ∈ O) ∧
      K ⊆ D ∧ IsCompact (e.symm '' K) ∧ e.symm '' K ⊆ e.source := by
  obtain ⟨B,hB,hzB,hBO,hC⟩ := smooth_collar_from_inverse e (e.map_target ht) L hO hzO hL
    (fun x hx => hsm.contDiffAt (hO.mem_nhds hx))
  let S := e.target ∩ e.symm ⁻¹' B
  have hs : (p,(0 : V)) ∈ S := ⟨ht,hzB⟩
  have hSev : S ∈ 𝓝 (p,(0 : V)) := (e.isOpen_inter_preimage_symm hB).mem_nhds hs
  obtain ⟨r,hr,hD,_,hP,hK,hcomp,hsubset⟩ :=
    morseInverse_productCollar e p 0 ht (hC _ hs) hp
      (fun y => G y ∧ y ∈ S) (hG.and hSev)
  exact ⟨r,hr,hD, fun y hy => (hC y (hP y hy).2.2).contDiffWithinAt,
    fun y hy => ⟨(hP y hy).1,(hP y hy).2.1,(hBO (hP y hy).2.2.2).2⟩,hK,hcomp,hsubset⟩

section Centered
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] [ProperSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [ProperSpace E]

/-- Shrink the genuine centered Morse chart to a product, not a family
of unrelated inverses. The small parameter collar and Gaussian support
have a compact joint image in the chart source. -/
theorem exists_centeredMorse_productCollar :
    ∃ ε > (0 : ℝ), ∀ (h : X × E → ℝ) (p : X) (N : ℕ),
      ContDiff ℝ ∞ h →
      (∀ᶠ q in 𝓝 p, morseFiberD h (q,0) = 0) →
      ‖rieszOperator (morseFiberH h (p,0)) - 1‖ < ε →
      ∃ (e : PartialHomeomorph (X × E) (X × E)) (r : ℝ), 0 < r ∧
        let D := ball p r ×ˢ ball (0 : E) (3*r)
        let K := closedBall p (r/2) ×ˢ closedBall (0 : E) (2*r)
        (p,0) ∈ e.source ∧ D ⊆ e.target ∧ ContDiffOn ℝ N e.symm D ∧
          (∀ y ∈ D, (e.symm y).1 = y.1 ∧
            h (e.symm y) = h (y.1,0) + (1/2) * ‖y.2‖^2) ∧
          K ⊆ D ∧ IsCompact (e.symm '' K) ∧ e.symm '' K ⊆ e.source := by
  obtain ⟨ε,hε,hM⟩ := exists_morse_of_centered_family (P := X) (V := E)
  refine ⟨ε,hε,?_⟩
  intro h p N hs hc hn
  obtain ⟨e,hsrc,htar,_,hreg,hpres,hphase⟩ := hM h p hs hc hn
  obtain ⟨r,hr,hrules⟩ := morseInverse_productCollar e p N htar hreg hpres _ hphase
  exact ⟨e,r,hr,hsrc,hrules⟩


/-- The centered averaged-Hessian construction is genuinely smooth on
one open product, since the operator square root is smooth on an open set. -/
theorem exists_centeredMorse_smoothProductCollar :
    ∃ ε > (0 : ℝ), ∀ (h : X × E → ℝ) (p : X),
      ContDiff ℝ ∞ h →
      (∀ᶠ q in 𝓝 p, morseFiberD h (q,0) = 0) →
      ‖rieszOperator (morseFiberH h (p,0)) - 1‖ < ε →
      ∃ (e : PartialHomeomorph (X × E) (X × E)) (r : ℝ), 0 < r ∧
        let D := ball p r ×ˢ ball (0 : E) (3*r)
        let K := closedBall p (r/2) ×ˢ closedBall (0 : E) (2*r)
        (p,0) ∈ e.source ∧ e.symm (p,0) = (p,0) ∧
          (∀ q : X, e (q,0) = (q,0)) ∧
          D ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm D ∧
          (∃ O : Set (X × E), IsOpen O ∧ e.symm '' D ⊆ O ∧ ContDiffOn ℝ ∞ e O) ∧
          (∀ y ∈ D, (e.symm y).1 = y.1 ∧
            h (e.symm y) = h (y.1,0) + (1/2) * ‖y.2‖^2) ∧
          K ⊆ D ∧ IsCompact (e.symm '' K) ∧ e.symm '' K ⊆ e.source := by
  obtain ⟨U,hU,h1,S,hS,_,hroot⟩ := exists_local_selfAdjoint_squareRoot E
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU (1 : E →L[ℝ] E) h1
  refine ⟨ε,hε,?_⟩
  intro h p hh hc hn
  let B := morseAverage h
  have hB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.mpr fun z =>
    contDiff_morseAverage z.1 z.2 hh
  have hb : B (p,0) ∈ U := hball (by simpa [mem_ball,dist_eq_norm,B,morseAverage] using hn)
  let O := B ⁻¹' U
  have hO : IsOpen O := hU.preimage hB.continuous
  let R := S ∘ B
  have hR : ContDiffOn ℝ ∞ R O := by
    change ContDiffOn ℝ ∞ (S ∘ B) O
    exact hS.comp hB.contDiffOn (fun _ hx => hx)
  have hR0 := hR.contDiffAt (hO.mem_nhds hb)
  have hgood : ∀ᶠ z : X × E in 𝓝 (p,(0 : E)), morseFiberD h (z.1,0) = 0 :=
    (continuous_fst.continuousAt (x := (p, (0 : E)))).tendsto.eventually hc
  have hdata := hgood.mono fun z hz => morseAverage_data hh z.1 z.2 hz
  have hsq : ∀ᶠ z in 𝓝 (p,(0 : E)), R z * R z = B z :=
    Filter.mem_of_superset (hO.mem_nhds hb) fun z hz => (hroot _ hz).1
  have hsa : ∀ᶠ z in 𝓝 (p,(0 : E)), (R z).adjoint = R z := by
    filter_upwards [hO.mem_nhds hb,hdata] with z hz hd
    exact (hroot _ hz).2.1 hd.1
  obtain ⟨e,hsrc,htar,he,hi,hpres,hphase⟩ := exists_local_morse_chart_of_square R B h p (1/2)
    hR0 (hroot _ hb).2.2 (hdata.mono fun _ hz => hz.2) hsq hsa
  have hbase : e.symm (p,0) = (p,0) := by
    have hleft := e.left_inv hsrc
    simpa [he,R] using hleft
  have hF : ContDiffOn ℝ ∞ e O := by
    rw [he]
    exact contDiffOn_fst.prodMk (hR.clm_apply contDiffOn_snd)
  have hder := (hF.contDiffAt (hO.mem_nhds hb)).differentiableAt (by simp)
  have hinv := hi.differentiableAt (by simp)
  have hleft : (e.symm ∘ e) =ᶠ[𝓝 (p,(0 : E))] id := e.eventually_left_inverse hsrc
  have he0 : e (p,0) = (p,0) := by simp [he,R]
  have hleftD : (fderiv ℝ e.symm (p,0)).comp (fderiv ℝ e (p,0)) = 1 := by
    have hc := fderiv_comp _ (he0.symm ▸ hinv) hder
    rw [he0, hleft.fderiv_eq, fderiv_id] at hc
    exact hc.symm
  have hright : (e ∘ e.symm) =ᶠ[𝓝 (p,(0 : E))] id := e.eventually_right_inverse htar
  have hrightD : (fderiv ℝ e (p,0)).comp (fderiv ℝ e.symm (p,0)) = 1 := by
    have hc := fderiv_comp _ (hbase.symm ▸ hder) hinv
    rw [hbase, hright.fderiv_eq, fderiv_id] at hc
    exact hc.symm
  let u : ((X × E) →L[ℝ] (X × E))ˣ :=
    ⟨fderiv ℝ e (p,0), fderiv ℝ e.symm (p,0), hrightD, hleftD⟩
  have hD : HasFDerivAt e ((ContinuousLinearEquiv.ofUnit u : (X × E) ≃L[ℝ] (X × E)) :
      (X × E) →L[ℝ] (X × E)) (e.symm (p,0)) := by
    rw [hbase]
    exact hder.hasFDerivAt
  obtain ⟨r,hr,hrest⟩ := morseInverse_smoothProductCollar e p htar
    (ContinuousLinearEquiv.ofUnit u) hD hO (hbase.symm ▸ hb) hF hpres _ hphase
  obtain ⟨hDT, hIsm, hDP, hK, hComp, hSub⟩ := hrest
  refine ⟨e,r,hr,hsrc,hbase,fun q => by simp [he,R],hDT,hIsm,
    ⟨O,hO,?_ ,hF⟩,fun y hy => ⟨(hDP y hy).1,(hDP y hy).2.1⟩,hK,hComp,hSub⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hDP y hy).2.2

end Centered
end Falconer
