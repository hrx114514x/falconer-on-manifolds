import Falconer.SmoothPatchIntrinsicChargedAffinePhaseRay
import Falconer.SmoothPatchAffinePartitionTouching
import Falconer.SmoothPatchActualPartitionTouching
import Falconer.SmoothPatchFiniteAvailability
import Falconer.SmoothPatchMetricEuclideanTransfer
import Falconer.SmoothPatchSameAngleBothPins
import Falconer.SmoothPatchTwoDirectionSpectralData

namespace Falconer
open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff InnerProductSpace Manifold NNReal ENNReal
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_charged_affine_same_A_positive_spectral_with_ray_small
    {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    {Gorig : E→E→L[ℝ] E} {U : Set E} {Q : M→E→ℝ} (z : M) (o : E) (Lnorm : E≃L[ℝ] E)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : (0:E)∈U)
    (hchart : (fun u:E=>o+Lnorm u) '' U ⊆ (chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x∈U,∀ v≠0,0<⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsy : ∀ x∈U,∀ v w,⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ =
      ⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (hpull : ∀ u∈(fun u:E=>o+Lnorm u) '' U,∀ v:E,
      ⟪Gorig u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (distLaw : E×E→ℝ) (hLaw : Measurable distLaw)
    (hIntrinsic : ∀ p:E×E,p.1∈U→p.2∈U→
      distLaw p=sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm p.2))
        ((chartAt E z).symm (o+Lnorm p.1))=>scale*P.length) '' univ)) :
    let G := actualMetricAffinePullback Gorig o Lnorm
    ∃ δ > 0, ∃ Log : E × E → E, ∃ Exp : E×E→E, ∃ S T : Set (E×E), ∃ Ray : ℝ×(E×E)→E×E,
      ActualSharedSprayCertificate G U Exp Log S T Ray δ distLaw ∧ IsOpen S ∧ IsOpen T ∧ ContDiffOn ℝ ∞ Exp S ∧ ContDiffOn ℝ ∞ Log T ∧
      (∀ p∈T,(p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2) ∧
      (∀ p∈S,(p.1,Exp p)∈T ∧ Log (p.1,Exp p)=p.2) ∧ ball (0:E×E) δ⊆T ∧
      (∀ {n : ℕ}
      (ψ φ : EuclideanSpace ℝ (Fin (n+1)) → E)
      (P Q : Set (EuclideanSpace ℝ (Fin (n+1))))
      (hP : IsOpen P) (hQ : IsOpen Q)
      (hψ : ContDiffOn ℝ ∞ ψ P) (hφ : ContDiffOn ℝ ∞ φ Q)
      (hiψ : InjOn ψ P) (hiφ : InjOn φ Q)
      (hcψ : ∀ u ∈ P, Function.Injective (fderiv ℝ ψ u))
      (hcφ : ∀ v ∈ Q, Function.Injective (fderiv ℝ φ v))
      (K L : Set (EuclideanSpace ℝ (Fin (n+1))))
      (hK : IsCompact K) (hL : IsCompact L)
      (hKP : K ⊆ P) (hLQ : L ⊆ Q)
      (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (s : ℝ≥0) (hss : ((n+1:ℕ):ℝ)*2-1 < 2*(s:ℝ))
      (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
      (hk : 2 ≤ n+1),
    let A := {p ∈ K ×ˢ L | (ψ p.1,φ p.2) ∈ ball (0:E × E) δ ∧ ψ p.1 ≠ φ p.2 ∧
      Log (φ p.2,ψ p.1) ∈ LinearMap.range (fderiv ℝ φ p.2).toLinearMap}
    (((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))).restrict
      ((fun p => (ψ p.1,φ p.2)) '' A)).map distLaw ≪ volume) ∧

      ∀ (ε a : ℝ) (ha : 0<a) (haε : a≤ε/2)
        (O : Set E) (hO : IsOpen O) (hSphere : ∀ q:E, ‖q‖=1 → q∈O)
        (Φraw : E×E→ℝ) (hΦ : ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*(a/80))))
        (w₀ : FixedFrameMorseParameter E→E) (hWm : Measurable w₀),
      (∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
        let d := sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y)) => scale * path.length) '' univ)
        let f := fun w => Φraw (w,y)-Φraw (w,x)
        ∃ w:E, ‖w‖=1 ∧ f w=d ∧ f (-w)= -d ∧ ∀ w:E, ‖w‖=1 → -d≤f w ∧ f w≤d) →
      (∀ p ∈ Icc (-(ε/2)) (ε/2) ×ˢ retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
        p.1=a → 0<p.2.2.1 →
        ‖w₀ p‖=1 ∧ Φraw (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φraw (w₀ p,a • p.2.1) =
          actualAffineIntrinsicZoomDistance Q scale z o Lnorm p) →
      ∀ (rShell:ℝ) (hrShell:0<rShell) (hShellA:rShell≤a/80),
      let w := fun x y : E => w₀ (smoothPatchPhysicalMorseParameter a (x,y))
      Measurable (fun p : E × E => w p.1 p.2) ∧
      ∀ {k : ℕ} (ψ : EuclideanSpace ℝ (Fin k) → E) (x₀ : E)
        (u₀ : EuclideanSpace ℝ (Fin k)) (R : ℝ) (hR : 0 < R),
      ContDiffOn ℝ ∞ ψ (ball u₀ R) → Function.Injective (fderiv ℝ ψ u₀) →
      x₀ ∈ ball (0:E) (min δ rShell) → ψ u₀ ∈ ball (0:E) (min δ rShell) → x₀ ≠ ψ u₀ →
      Log (ψ u₀,x₀) ∉ LinearMap.range (fderiv ℝ ψ u₀).toLinearMap →
      ∃ r > 0, r < R ∧
        let A := closedBall x₀ r
        let B := ψ '' closedBall u₀ r
        IsCompact A ∧ IsCompact B ∧ Disjoint A B ∧
        A ⊆ ball (0:E) (min δ rShell) ∧ B ⊆ ball (0:E) (min δ rShell) ∧
        ContinuousOn distLaw (A×ˢB) ∧ (∀ p∈A×ˢB,0<distLaw p) ∧
        ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
          μ Aᶜ = 0 → ν Bᶜ = 0 → ∀ s S : ℝ, 0 ≤ S → S < s →
          FrostmanBound μ s → FrostmanBound ν s → ∀ σ n : ℝ, 0 < σ → 0 ≤ n →
          ∃ l b : ℝ, 0 < l ∧ l ≤ b ∧
          ∃ e > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ Gs : ℕ → Set (E × E),
          ∃ α : Measure ℝ, ∃ hαf : IsFiniteMeasure α,
          ∃ β : ℕ → Measure ℝ, ∃ hβf : ∀ N, IsFiniteMeasure (β N),
            let wgt := fun p : E × E => ENNReal.ofReal ((distLaw p)^(-n/2))
            α = (((μ.prod ν).restrict (A ×ˢ B)).withDensity wgt).map distLaw ∧
            0 < α univ ∧ (∀ᵐ y ∂α, y ∈ Icc l b) ∧
            ∀ N, MeasurableSet (Gs N) ∧ Gs N ⊆ A ×ˢ B ∧
              radialCapEstimate (radialOriginalPinTest μ ν w (fun y x => w x y)) (Gs N) S σ N ∧
              β N = (((μ.prod ν).restrict (Gs N)).withDensity wgt).map distLaw ∧
              (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ ≤
                ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) := by
  intro G
  obtain ⟨δ,hδ,C,hC,Log,V,Exp,S,T,Ray,hCert,hS,hT,hExp,hLT,hr,hl,hVT,hVeq,hδU,hV,hπ,hLog,hSym,hrow,hLawEq,hTang,hGeom⟩ :=
    exists_intrinsic_charged_affine_phase_geometry_with_ray z o Lnorm hs hU h0 hchart hGorig hG hp hsy hpull distLaw hLaw hIntrinsic
  refine ⟨δ,hδ,Log,Exp,S,T,Ray,hCert,hS,hT,hExp,hLT,hr,hl,(by rw [←hVeq]; exact hVT),hTang,?_⟩
  intro ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA
  let w := fun x y : E => w₀ (smoothPatchPhysicalMorseParameter a (x,y))
  refine ⟨hWm.comp (smoothPatchPhysicalMorseParameter_measurable a),?_⟩
  intro k ψ x₀ u₀ R hR hψ hCψ hx hy hsep htrans
  let r₀ := min δ rShell
  have hr₀δ : r₀ ≤ δ := min_le_left _ _
  have hr₀a : r₀ ≤ a/80 := (min_le_right _ _).trans hShellA
  obtain ⟨r,hr,hrR,L,hL,hA,hB,hdisj,hAr,hBr,hAU,hBU,hDcont,hDpos,hpair,
    ⟨m,hm,M,hM,hcmp⟩,hInv,hcap⟩ := hGeom ψ x₀ u₀ R r₀ hR hr₀δ hψ hCψ hx hy hsep htrans
  let A := closedBall x₀ r
  let B := ψ '' closedBall u₀ r
  refine ⟨r,hr,hrR,hA,hB,hdisj,hAr,hBr,hDcont,hDpos,?_⟩
  intro μ ν _ _ hμ hν s S' hS hSs hFμ hFν σ n hσ hn
  let t := (S'+s)/2
  have hSt : S'<t := by dsimp [t]; linarith
  have hts : t<s := by dsimp [t]; linarith
  obtain ⟨Kx,hKx,hFx⟩ := hFμ
  obtain ⟨Ky,hKy,hFy⟩ := hFν
  have hmetric : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν
    (fun x y => smoothPatchBorelDirection G Log V (x,y)) (fun y x => smoothPatchBorelDirection G Log V (y,x))) (A ×ˢ B) S' := by
    apply smoothPatch_actual_metric_available G Log V μ ν A B hA.measurableSet hB.measurableSet hμ hν
      (fun x hx y hy => (hpair x hx y hy).1) (fun x hx y hy => (hpair x hx y hy).2.1)
      hdisj hπ s t S' (max 1 Kx) Ky L C hS hSt hts
      (zero_le_one.trans (le_max_left _ _)) hKy hL hC _ hFy hInv hcap
    apply smoothPatch_lower_exponent μ s t (max 1 Kx) (hS.trans hSt.le) hts.le (le_max_left _ _)
    intro x r hr hr1
    exact (hFx x r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have heuc := smoothPatch_actual_euclidean_available G Log V μ ν A B S' m M hS hm hM hcmp hpair hmetric
  let Dforward := fun p : E×E => sInf ((fun path : IntrinsicPiecewisePath Q
    ((chartAt E z).symm (o+Lnorm p.1)) ((chartAt E z).symm (o+Lnorm p.2)) => scale * path.length) '' univ)
  have hDforward (x y : E) (hx : x ∈ ball (0:E) r₀) (hy : y ∈ ball (0:E) r₀) :
      distLaw (x,y) = Dforward (x,y) := by
    have hxδ := ball_subset_ball hr₀δ hx
    have hyδ := ball_subset_ball hr₀δ hy
    have hxy : (x,y) ∈ V := by
      rw [hVeq,mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨mem_ball.mp hxδ,mem_ball.mp hyδ⟩
    exact (hSym _ hxy).trans (hIntrinsic (y,x) (hδU hyδ) (hδU hxδ))
  have hmax := smoothPatch_affine_partition_touching Q scale z o Lnorm Dforward Φraw w₀ ε a ha haε hTouch
    (fun x hx y hy => rfl)
  let U' := U ∩ ball (0:E) (9*(a/80))
  have hU' : IsOpen U' := hU.inter isOpen_ball
  have hAphase : A ⊆ ball (0:E) (9*(a/80)) :=
    hAr.trans (ball_subset_ball (hr₀a.trans (by linarith)))
  have hBphase : B ⊆ ball (0:E) (9*(a/80)) :=
    hBr.trans (ball_subset_ball (hr₀a.trans (by linarith)))
  have hW : ∀ x∈A, ∀ y∈B,
      ‖w x y‖ = 1 ∧ distLaw (x,y) = Φraw (w x y,y)-Φraw (w x y,x) ∧
      (∀ᶠ u in 𝓝 x, Φraw (w x y,y)-Φraw (w x y,u) ≤ distLaw (u,y)) ∧
      (∀ᶠ v in 𝓝 y, Φraw (w x y,v)-Φraw (w x y,x) ≤ distLaw (x,v)) := by
    intro x hx y hy
    have hxr := hAr hx
    have hyr := hBr hy
    have hxcl : x∈closedBall (0:E) (a/80) := ball_subset_closedBall (ball_subset_ball hr₀a hxr)
    have hycl : y∈closedBall (0:E) (a/80) := ball_subset_closedBall (ball_subset_ball hr₀a hyr)
    obtain ⟨hw,heq⟩ := hmax x hxcl y hycl (hpair x hx y hy).2.2.1
    refine ⟨hw,(hDforward x y hxr hyr).trans heq,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hxr] with u hu
      obtain ⟨q,hq,he₁,he₂,hall⟩ := hExt u (ball_subset_closedBall (ball_subset_ball hr₀a hu)) y hycl
      have hh := (hall (w x y) hw).2
      exact hh.trans_eq (hDforward u y hu hyr).symm
    · filter_upwards [isOpen_ball.mem_nhds hyr] with v hv
      obtain ⟨q,hq,he₁,he₂,hall⟩ := hExt x hxcl v (ball_subset_closedBall (ball_subset_ball hr₀a hv))
      have hh := (hall (w x y) hw).2
      exact hh.trans_eq (hDforward x v hxr hv).symm
  have hrows : ∀ x∈A, ∀ y∈B,
      HasFDerivAt (fun u => distLaw (u,y))
        (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x ∧
      HasFDerivAt (fun v => distLaw (x,v))
        (-(innerSL ℝ (G y (smoothPatchMetricDirection G Log (y,x))))) y := by
    intro x hx y hy
    obtain ⟨hxy,hyx,hne,_,_⟩ := hpair x hx y hy
    refine ⟨(hrow x y hxy hne).2,?_⟩
    apply (hrow y x hyx hne.symm).2.congr_of_eventuallyEq
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt :
      ContinuousAt (fun v : E => (v,x)) y).eventually_mem (hV.mem_nhds hyx)] with v hv
    exact (hSym (v,x) hv).symm
  have hwAvail := smoothPatch_actual_same_angle_available G Log distLaw Φraw O U' hO hU'
    (hG.mono inter_subset_left) (fun x hx => hp x hx.1) (hΦ.mono (Set.prod_mono Subset.rfl inter_subset_right))
    hSphere A B hA hB (fun x hx => ⟨hAU hx,hAphase hx⟩) (fun y hy => ⟨hBU hy,hBphase hy⟩)
    w hrows (fun x hx y hy => ⟨(hrow x y (hpair x hx y hy).1 (hpair x hx y hy).2.2.1).1,
      (hrow y x (hpair x hx y hy).2.1 (hpair x hx y hy).2.2.1.symm).1⟩)
    hW μ ν S' hS heuc
  exact smoothPatch_two_direction_spectral_data μ ν A B hA hB hμ hν distLaw hLaw hDcont hDpos
    w (fun y x => w x y) S' σ n hσ hn hwAvail

end Falconer
