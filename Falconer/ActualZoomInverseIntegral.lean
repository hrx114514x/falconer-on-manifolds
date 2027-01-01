import Falconer.ActualFrameSphereInverse
import Falconer.ActualShellGeometryWord
import Falconer.UniformZoomMorse

/-! The actual zoom Morse frames give inverse angular integrals in fixed
gnomonic coordinates. The local parameter plateau and smooth compact
coefficient families are constructed, not assumed. -/
open Set Metric MeasureTheory Filter Classical
open scoped ContDiff BigOperators PowerSeries SchwartzMap InnerProductSpace Topology
namespace Falconer
noncomputable section

variable {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [HasContDiffBump V] [MeasurableSpace V] [BorelSpace V]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [HasContDiffBump (FixedFrameMorseParameter E × V)]

abbrev ZoomInverseWord (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  FreeMonoid (Fin (Module.finrank ℝ V))

def zoomInverseHeight (Ψ : ℝ × (E × E) → ℝ)
    (e : E) (T : V →ₗᵢ[ℝ] E) (b : FixedFrameMorseParameter E → V)
    (p : FixedFrameMorseParameter E) : ℝ :=
  fixedFrameZoomScalar Ψ e T (p.1,p.2,b p)

def zoomInversePhase (Ψ : ℝ × (E × E) → ℝ)
    (p : FixedFrameMorseParameter E) (w : E) : ℝ :=
  zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w

def zoomInverseG (n : ℕ) (lam : ℝ) : ℂ :=
  realPhaseExp lam 1 * ((lam^(-(n:ℝ)/2):ℝ):ℂ)

def zoomInverseFixedIntegral (Ψ : ℝ × (E × E) → ℝ)
    (e : E) (T : V →ₗᵢ[ℝ] E) (A : FixedFrameMorseParameter E × V → ℝ)
    (S : ℕ → Finset (ZoomInverseWord V))
    (g : ℕ → ZoomInverseWord V → FixedFrameMorseParameter E → ℂ)
    (p : FixedFrameMorseParameter E) (a : E → ℂ) (freq : ℝ) (t : ℕ) : ℂ :=
  ∫ z : V,
    ((((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ E)*A (p,z):ℝ):ℂ) *
      ((ambientWordApply (fun i => stdOrthonormalBasis ℝ V i) (S t)
        (fun w _ => g t w p) (fun v => a (gnomonicChart e T v)) z) *
        realPhaseExp freq (zoomInversePhase Ψ p (gnomonicChart e T z)))

omit [CompleteSpace E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace V] [HasContDiffBump V] [HasContDiffBump (FixedFrameMorseParameter E)]
  [HasContDiffBump (FixedFrameMorseParameter E × V)] in
theorem zoomInverseFixedIntegral_zero (Ψ : ℝ × (E × E) → ℝ)
    (e : E) (T : V →ₗᵢ[ℝ] E) (A : FixedFrameMorseParameter E × V → ℝ)
    (S : ℕ → Finset (ZoomInverseWord V))
    (g : ℕ → ZoomInverseWord V → FixedFrameMorseParameter E → ℂ)
    (p : FixedFrameMorseParameter E) (a : E → ℂ) (freq : ℝ) (t : ℕ)
    (hA : ∀ z, A (p,z) = 0) :
    zoomInverseFixedIntegral Ψ e T A S g p a freq t = 0 := by
  simp [zoomInverseFixedIntegral,hA]

theorem zoomInverseFrame_local
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ R,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {C : Set (FixedFrameMorseParameter E)}
    (hC : ∀ p ∈ C, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧
      p.2.1+p.2.2.1 • p.2.2.2 ∈ R)
    (x : FixedFrameMorseParameter E) {r : ℝ} (hr : 0 < r)
    (m : PartialHomeomorph (FixedFrameMorseParameter E × V) (FixedFrameMorseParameter E × V))
    (b : FixedFrameMorseParameter E → V)
    {B : Set (FixedFrameMorseParameter E)} (hB : IsOpen B)
    (hb : ContDiffOn ℝ ∞ b B)
    (hh : ContDiffOn ℝ ∞ (zoomInverseHeight Ψ e T b) B)
    (hpos : ∀ p ∈ B, 0 < zoomInverseHeight Ψ e T b p)
    (χ : FixedFrameMorseParameter E → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχsub : tsupport χ ⊆ ball x (r/2))
    (hbase : m.symm (x,0) = (x,0))
    (hsec : ∀ p, m (p,0) = (p,0))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hW : ∃ W, IsOpen W ∧ m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W ∧
      ContDiffOn ℝ ∞ m W)
    (hphase : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r),
      (m.symm z).1 = z.1 ∧ z.1 ∈ B ∧
      fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1+(m.symm z).2) =
        zoomInverseHeight Ψ e T b z.1-(1/2)*‖z.2‖^2) :
    ∃ (A : FixedFrameMorseParameter E × V → ℝ)
      (S : ℕ → Finset (ZoomInverseWord V))
      (g : ℕ → ZoomInverseWord V → FixedFrameMorseParameter E → ℂ),
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      (∀ p ∉ tsupport χ, ∀ z, A (p,z) = 0) ∧
      (∀ t w, ContDiff ℝ ∞ (g t w)) ∧
      (∀ t w, HasCompactSupport (g t w)) ∧
      (∀ t, ∀ w ∈ S t, w.length ≤ 2*t) ∧
      ∃ H ≥ (0:ℝ), ∀ p ∈ C, p ∈ tsupport χ →
        ∀ (a : E → ℂ), ContDiff ℝ ∞ a → ∀ {amp L freq : ℝ},
        0 ≤ amp → 1 ≤ L → 0 < freq →
        L^2/(freq*zoomInverseHeight Ψ e T b p) ≤ 1 →
        (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 4*(j+1)+(Module.finrank ℝ V+1),
          ‖iteratedFDeriv ℝ i a w‖ ≤ amp*L^i) →
        let lam := freq*zoomInverseHeight Ψ e T b p
        ‖(∑ t ∈ Finset.range (j+1), ((lam⁻¹:ℝ):ℂ)^t *
          (zoomInverseFixedIntegral Ψ e T A S g p a freq t /
            zoomInverseG (Module.finrank ℝ V) lam)) -
          χ p • a (gnomonicChart e T (b p))‖ ≤
          H*amp*(L^2/lam)^(j+1)*L^(Module.finrank ℝ V+2) := by
  let K := tsupport χ
  have hK : IsCompact K := hχc
  have hKr : K ⊆ ball x r := hχsub.trans (ball_subset_ball (by linarith))
  have hballB : ball x r ⊆ B := fun p hp =>
    (hphase (p,0) ⟨hp,mem_ball_self (by positivity)⟩).2.1
  have hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1 :=
    fun z hz => (hphase z hz).1
  have hQzero (p : FixedFrameMorseParameter E) (hp : p ∈ ball x r) :
      m.symm (p,0) = (p,0) := by
    let D := ball x r ×ˢ ball (0 : V) (3*r)
    let j : FixedFrameMorseParameter E → FixedFrameMorseParameter E × V := fun q => (q,0)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    let S := j ⁻¹' m.source ∩ ball x r
    have hSo : IsOpen S := (m.open_source.preimage hj).inter isOpen_ball
    have hxb : x ∈ ball x r := mem_ball_self hr
    have hxs : x ∈ S := by
      have hh := m.map_target (hD (show (x,(0:V)) ∈ D from
        ⟨hxb,mem_ball_self (by positivity)⟩))
      rw [hbase] at hh
      exact ⟨hh,hxb⟩
    have hEq : EqOn (m.symm ∘ j) j S := by
      intro q hq
      change m.symm (q,0) = (q,0)
      exact (congrArg m.symm (hsec q).symm).trans (m.left_inv hq.1)
    have hjD : MapsTo j (ball x r) D := fun q hq => ⟨hq,mem_ball_self (by positivity)⟩
    have hjc : ContinuousOn (m.symm ∘ j) (ball x r) := hm.continuousOn.comp hj.continuousOn hjD
    have hcl : closure S ∩ ball x r ⊆ S := by
      intro q hq
      have he := hEq.of_subset_closure (hjc.mono inter_subset_right)
        (hj.continuousOn) (fun y hy => ⟨subset_closure hy,hy.2⟩) inter_subset_left hq
      have hh := m.map_target (hD (hjD hq.2))
      change m.symm (j q) = j q at he
      rw [he] at hh
      exact ⟨hh,hq.2⟩
    exact hEq ((convex_ball x r).isPreconnected.subset_of_closure_inter_subset
      hSo ⟨x,hxb,hxs⟩ hcl hp)
  obtain ⟨β,A,plus,minus,hβin,hβout,hAs,hAc,hA,hplusS,hminusS,hplusC,hminusC,
    hreflect,hplus0,hminus0,hplus,hminus,hplat,hfactors,hp,hmi,hout⟩ :=
    actual_morse_two_angular_cutoffs_factor e T he ho x hr m χ hχ hχc hχsub hD hm hW
      hB b hb (fun z hz => ⟨hpres z hz,(hphase z hz).2.1⟩) hsec hbase
  let η : ContDiffBump x := ⟨r/2,3*r/4,by positivity,by linarith⟩
  have hηsub : tsupport (η : FixedFrameMorseParameter E → ℝ) ⊆ ball x r := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [η]; linarith)
  have hηplat : ∀ p ∈ K, η p = 1 := fun p hp =>
    η.one_of_mem_closedBall (ball_subset_closedBall (hχsub hp))
  let h := zoomInverseHeight Ψ e T b
  have hh' : ContDiffOn ℝ ∞ h (ball x r) := hh.mono hballB
  have hpos' : ∀ p ∈ ball x r, 0 < h p := fun p hp => hpos p (hballB hp)
  obtain ⟨M,hM⟩ := hK.bddAbove_image (hh'.continuousOn.mono hKr)
  obtain ⟨W,hWo,hmW,hforward⟩ := hW
  let n := Module.finrank ℝ V
  let basis := stdOrthonormalBasis ℝ V
  let Q := fun p v => (m.symm (p,v)).2
  let F := fun p u => (m (p,u)).2
  let k := fun p v => actualMorseChartDensity (Module.finrank ℝ E)
    (fun z : FixedFrameMorseParameter E × V => b z.1 + (m.symm z).2) (p,v)
  let c := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
  let LL := fun p => actualDistanceFrozenSeries basis (c p) (k p ∘ F p) (Q p 0) (h p)
  let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
  let BB := fun t p => PowerSeries.coeff (FrozenWord (Fin n)) t
    (ShellInverse.inverse (LL p) (frozenWordScalarUnit _ (u p)))
  have hcoeff (t : ℕ) := actualJointDistanceInverse_compact_extension
    (Module.finrank ℝ E) m b x hr (hb.mono hballB) hD hm hpres hWo hmW hforward
    hh' hpos' hKr η.contDiff η.hasCompactSupport hηsub hηplat t
  dsimp only at hcoeff
  choose S hS g hg hgsub hgzero hgA hgK using hcoeff
  have hMpos : 0 < |M|+1 := by positivity
  have hhM : ∀ p ∈ K, h p ≤ |M|+1 := fun p hp =>
    (hM ⟨p,hp,rfl⟩).trans (by linarith [le_abs_self M])
  obtain ⟨D,hDnonneg,HD⟩ := actualPositive_frameSphere_original_inverse_error
    j e T he ho hd (LinearIsometry.id) m b x hr (hb.mono hballB) hD hm hpres hWo hmW
    hforward hh' hpos' hK hKr η.contDiff η.hasCompactSupport hηsub hηplat
    A hAs plus (fun _ _ w hw => hplus0 (_,w) hw) (fun _ _ z => hplus _ z) hA χ
    (fun p hp v hv => by
      have h := hplat p (hKr hp) v hv
      dsimp only at h
      rw [hpres (p,v) ⟨hKr hp,closedBall_subset_ball (by linarith) hv⟩] at h
      exact h) hMpos hhM
  refine ⟨A,S,g,hAs,hAc,?_,hg,?_,hS,D,hDnonneg,?_⟩
  · intro p hp z
    rw [← hplus]
    exact (hout (p,gnomonicChart e T z) hp).1
  · intro t w
    exact η.hasCompactSupport.of_isClosed_subset isClosed_closure (hgsub t w)
  · intro p hpC hp a ha amp L freq hamp hL hf hq hjet
    let phase : sphere (0:E) 1 → ℝ := fun w => zoomInversePhase Ψ p w
    have hpB := hKr hp
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, p.2.1+(t*p.2.2.1) • p.2.2.2 ∈ R := by
      intro t ht
      have hseg' := hcR (hC p hpC).2.1 (hC p hpC).2.2
        (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
      convert hseg' using 1 <;> simp [smul_add,smul_smul,sub_smul] <;> abel
    have hphase' := actualNear_zoom_fiber_phase hO hR hΨ (hC p hpC).1 hSphere
      (hodd p.1 (hC p hpC).1) hseg e T he ho (fun v => b p+Q p v)
      (ball (0:V) (3*r)) (h p) (fun v hv => (hphase (p,v) ⟨hpB,hv⟩).2.2)
    let orig : ℕ → sphere (0:E) 1 → ℂ := fun t w =>
      ambientWordApply (fun i => basis i) (S t) (fun v _ => g t v p)
        (fun z => a (gnomonicChart e T z)) (gnomonicAmbientCoord e T w)
    have horig : ∀ t z, orig t (gnomonicSphereChart e T he ho z) =
        ambientWordApply (fun i => basis i) (BB t p).support (fun w _ => BB t p w)
          (fun y => a (LinearIsometry.id (R:=ℝ) (E:=E) (gnomonicChart e T (b p+y)))) (z-b p) := by
      intro t z
      dsimp [orig]
      rw [show gnomonicAmbientCoord e T (↑(gnomonicSphereChart e T he ho z):E) = z from
        gnomonicAmbientCoord_chart e T he ho z]
      rw [ambientWordApply_const_translate (fun i => basis i) (BB t p).support (fun w => BB t p w) (fun z => a (gnomonicChart e T z)) (b p) z]
      symm
      apply ambientWordApply_replace_support _ _ _ _
      · exact hgK t p hp
      · intro w hw
        exact congrFun (hgzero t w hw) p
    have H := HD p hp a ha hamp hL hf hq hjet phase hphase'.1 hphase'.2 orig horig
    dsimp only at H ⊢
    rw [hQzero p hpB] at H
    simp only [add_zero,LinearIsometry.id_apply] at H
    have hi (t : ℕ) :
        (∫ w : sphere (0:E) 1, (plus (p,w) • orig t w)*realPhaseExp freq (phase w)
            ∂(volume : Measure E).toSphere) =
          zoomInverseFixedIntegral Ψ e T A S g p a freq t := by
      have heq := positiveFrame_fixedAngular_integral e T he ho hd
        (fun w => plus (p,w)) (fun z => A (p,z))
        (fun w hw => hplus0 (p,w) hw) (hplus p)
        (fun w => orig t w * realPhaseExp freq (phase w))
      simp only [Complex.real_smul,mul_assoc] at heq ⊢
      rw [heq]
      unfold zoomInverseFixedIntegral
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [orig,phase]
      rw [show gnomonicAmbientCoord e T (↑(gnomonicSphereChart e T he ho z):E) = z from
        gnomonicAmbientCoord_chart e T he ho z]
      rfl
    simp_rw [hi] at H
    exact H

end
end Falconer
