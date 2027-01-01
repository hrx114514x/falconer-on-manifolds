import Falconer.SmoothPatchIntrinsicChargedAffinePhaseRay
import Falconer.SmoothPatchAffinePartitionTouching
import Falconer.SmoothPatchSameAngleFamily
open Set Metric MeasureTheory ChartedSpace Filter
open scoped Topology ContDiff InnerProductSpace Manifold NNReal ENNReal
namespace Falconer
noncomputable section
/-- The exact same A phase and affine intrinsic collar transport an
entire finite coarse family of Log-cap estimates, directly from the
shared real spray certificate. The opposite-side common angular
parameter is still the very same oriented w, not newly selected. -/
theorem actual_affine_certified_same_A_family
    {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    {G : E→E→L[ℝ] E} {U : Set E} {Q : M→E→ℝ} (z : M) (o:E) (Lnorm:E≃L[ℝ] E)
    {scale : ℝ} {δ : ℝ} (hδ : 0<δ) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x∈U,∀ v≠0,0<⟪G x v,v⟫_ℝ)
    (D : E×E→ℝ) (Exp Log : E×E→E) (S T : Set (E×E)) (Ray : ℝ×(E×E)→E×E)
    (hCert : ActualSharedSprayCertificate G U Exp Log S T Ray δ D)
    (hIntrinsic : ∀ p:E×E,p.1∈U→p.2∈U→
      D p=sInf ((fun P:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm p.2))
        ((chartAt E z).symm (o+Lnorm p.1))=>scale*P.length) '' univ))
    (ε a : ℝ) (ha : 0<a) (haε : a≤ε/2)
    (O : Set E) (hO : IsOpen O) (hSphere : ∀ q:E,‖q‖=1→q∈O)
    (Φ : E×E→ℝ) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢball (0:E) (9*(a/80))))
    (w₀ : FixedFrameMorseParameter E→E)
    (hExt : ∀ x∈closedBall (0:E) (a/80),∀ y∈closedBall (0:E) (a/80),
        let d := sInf ((fun path:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ)
        let f := fun w=>Φ (w,y)-Φ (w,x)
        ∃ w:E,‖w‖=1 ∧ f w=d ∧ f (-w)= -d ∧ ∀ w:E,‖w‖=1→ -d≤f w ∧ f w≤d)
    (hTouch : ∀ p∈Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      p.1=a → 0<p.2.2.1 → ‖w₀ p‖=1 ∧ Φ (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w₀ p,a • p.2.1)=
        actualAffineIntrinsicZoomDistance Q scale z o Lnorm p)
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B) (hdis : Disjoint A B)
    (hAr : A⊆ball (0:E) (min δ (a/80))) (hBr : B⊆ball (0:E) (min δ (a/80)))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ΓN : ℕ→Set (E×E)) (hΓ : ∀ N,ΓN N⊆A×ˢB) (q : ℝ) (hq : 0≤q)
    (hAvail : radialAvailableFamily (μ.prod ν)
      (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) ΓN q) :
    let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν w (fun y x=>w x y)) ΓN q := by
  let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
  let r₀ := min δ (a/80)
  have hr₀δ : r₀≤δ := min_le_left _ _
  have hr₀a : r₀≤a/80 := min_le_right _ _
  have hAU : A⊆U := hAr.trans ((ball_subset_ball hr₀δ).trans hCert.ball_U)
  have hBU : B⊆U := hBr.trans ((ball_subset_ball hr₀δ).trans hCert.ball_U)
  let Dforward := fun p:E×E=>sInf ((fun path:IntrinsicPiecewisePath Q
    ((chartAt E z).symm (o+Lnorm p.1)) ((chartAt E z).symm (o+Lnorm p.2))=>scale*path.length) '' univ)
  have hDforward (x y : E) (hx : x∈ball (0:E) r₀) (hy : y∈ball (0:E) r₀) :
      D (x,y)=Dforward (x,y) := by
    have hxδ := ball_subset_ball hr₀δ hx
    have hyδ := ball_subset_ball hr₀δ hy
    have hxy : (x,y)∈ball (0:E×E) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨mem_ball.mp hxδ,mem_ball.mp hyδ⟩
    exact (hCert.symmetric _ hxy).trans (hIntrinsic (y,x) (hCert.ball_U hyδ) (hCert.ball_U hxδ))
  have hmax := smoothPatch_affine_partition_touching Q scale z o Lnorm Dforward Φ w₀ ε a ha haε hTouch
    (fun x hx y hy=>rfl)
  let U' := U∩ball (0:E) (9*(a/80))
  have hU' : IsOpen U' := hU.inter isOpen_ball
  have hAphase : A⊆ball (0:E) (9*(a/80)) := hAr.trans (ball_subset_ball (hr₀a.trans (by linarith)))
  have hBphase : B⊆ball (0:E) (9*(a/80)) := hBr.trans (ball_subset_ball (hr₀a.trans (by linarith)))
  have hW : ∀ x∈A,∀ y∈B,
      ‖w x y‖=1 ∧ D (x,y)=Φ (w x y,y)-Φ (w x y,x) ∧
      (∀ᶠ u in 𝓝 x,Φ (w x y,y)-Φ (w x y,u)≤D (u,y)) ∧
      (∀ᶠ v in 𝓝 y,Φ (w x y,v)-Φ (w x y,x)≤D (x,v)) := by
    intro x hx y hy
    have hxr := hAr hx
    have hyr := hBr hy
    have hxcl : x∈closedBall (0:E) (a/80) := ball_subset_closedBall (ball_subset_ball hr₀a hxr)
    have hycl : y∈closedBall (0:E) (a/80) := ball_subset_closedBall (ball_subset_ball hr₀a hyr)
    have hne : x≠y := fun he=>Set.disjoint_left.mp hdis hx (he ▸ hy)
    obtain ⟨hw,heq⟩ := hmax x hxcl y hycl hne
    refine ⟨hw,(hDforward x y hxr hyr).trans heq,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hxr] with u hu
      obtain ⟨v,hv,he₁,he₂,hall⟩ := hExt u (ball_subset_closedBall (ball_subset_ball hr₀a hu)) y hycl
      exact (hall (w x y) hw).2.trans_eq (hDforward u y hu hyr).symm
    · filter_upwards [isOpen_ball.mem_nhds hyr] with v hv
      obtain ⟨q,hq,he₁,he₂,hall⟩ := hExt x hxcl v (ball_subset_closedBall (ball_subset_ball hr₀a hv))
      exact (hall (w x y) hw).2.trans_eq (hDforward x v hxr hv).symm
  have hpair : ∀ x∈A,∀ y∈B,(x,y)∈ball (0:E×E) δ ∧ (y,x)∈ball (0:E×E) δ ∧ x≠y := by
    intro x hx y hy
    have hxa := mem_ball.mp (ball_subset_ball hr₀δ (hAr hx))
    have hyb := mem_ball.mp (ball_subset_ball hr₀δ (hBr hy))
    refine ⟨?_,?_,fun he=>Set.disjoint_left.mp hdis hx (he ▸ hy)⟩
    · rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hxa,hyb⟩
    · rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hyb,hxa⟩
  have hrows : ∀ x∈A,∀ y∈B,
      HasFDerivAt (fun u=>D (u,y))
        (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x ∧
      HasFDerivAt (fun v=>D (x,v))
        (-(innerSL ℝ (G y (smoothPatchMetricDirection G Log (y,x))))) y := by
    intro x hx y hy
    obtain ⟨hxy,hyx,hne⟩ := hpair x hx y hy
    refine ⟨(hCert.initial_row x y hxy hne).2,?_⟩
    apply (hCert.initial_row y x hyx hne.symm).2.congr_of_eventuallyEq
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt :
      ContinuousAt (fun v:E=>(v,x)) y).eventually_mem (isOpen_ball.mem_nhds hyx)] with v hv
    exact (hCert.symmetric (v,x) hv).symm
  exact smoothPatch_actual_same_angle_pointwise_family_available G Log D Φ O U' hO hU'
    (hG.mono inter_subset_left) (fun x hx=>hp x hx.1) (hΦ.mono (Set.prod_mono Subset.rfl inter_subset_right))
    hSphere A B hA hB (fun x hx=>⟨hAU hx,hAphase hx⟩) (fun y hy=>⟨hBU hy,hBphase hy⟩)
    w hrows (fun x hx y hy=>⟨(hCert.initial_row x y (hpair x hx y hy).1 (hpair x hx y hy).2.2).1,
      (hCert.initial_row y x (hpair x hx y hy).2.1 (hpair x hx y hy).2.2.symm).1⟩)
    hW μ ν ΓN hΓ q hq hAvail
end
end Falconer
