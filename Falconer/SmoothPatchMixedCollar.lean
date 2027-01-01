import Falconer.SmoothPatchMixedActual
import Falconer.SmoothPatchInverseLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Instantiate the mixed-rank argument on the actual reversible and
Gauss collar of MetricLogShared. Tangent equality is expressed using
the image of the true exponential derivative. -/
open Set Filter Metric
open scoped InnerProductSpace ContDiff Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 2000000 in
/-- Use the common open inverse collar, the exact reverse endpoint
equation, and the Gauss unit terminal covector. The initial derivative
law follows locally, and all logarithmic derivative inverses arise
from the same chart. -/
theorem smoothPatch_mixed_rank_shared_collar
    (G : E → E →L[ℝ] E) (U : Set E) (hU : IsOpen U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (S T T₀ : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hT₀ : IsOpen T₀) (hsub : T₀ ⊆ T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hrev : ∀ p ∈ T₀, (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -(Ray (1,(p.1,Log p))).2)
    (hGauss : ∀ a b, (a,b) ∈ T → coordinateMetricSpeed G a (Log (a,b)) ≠ 0 →
      HasFDerivAt (fun q => coordinateMetricSpeed G a (Log (a,q)))
        (innerSL ℝ (G b ((coordinateMetricSpeed G a (Log (a,b)))⁻¹ •
          (Ray (1,(a,Log (a,b)))).2))) b ∧
      ⟪G b ((coordinateMetricSpeed G a (Log (a,b)))⁻¹ • (Ray (1,(a,Log (a,b)))).2),
        (coordinateMetricSpeed G a (Log (a,b)))⁻¹ • (Ray (1,(a,Log (a,b)))).2⟫_ℝ = 1)
    (x y : E) (hxy : (x,y) ∈ T₀) (hne : x ≠ y)
    (hxU : x ∈ U) (hyU : y ∈ U) (hxS : (x,0) ∈ S) (hyS : (y,0) ∈ S)
    (H : Submodule ℝ E) (τ : ℝ) (hτ : τ ≠ 0) :
    let D := fderiv ℝ (fun z => Exp (y,z)) (Log (y,x))
    ∀ h₁ ∈ H.map D.toLinearMap, ∀ h₂ ∈ H.map D.toLinearMap,
      fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x h₁ =
        fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x h₂ →
      (∀ η ∈ H,
        fderiv ℝ (fun z => τ * fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,z))) y η) x h₁ =
        fderiv ℝ (fun z => τ * fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,z))) y η) x h₂) →
        h₁ = h₂ := by
  let D := fderiv ℝ (fun z => Exp (y,z)) (Log (y,x))
  let B := fderiv ℝ (fun z => Log (y,z)) x
  let W : E × E → E := fun p => (Ray (1,(p.1,Log p))).2
  have hpos (a b : E) (hab : (a,b) ∈ T) (haU : a ∈ U) (haS : (a,0) ∈ S) (hab' : a ≠ b) :
      0 < ⟪G a (Log (a,b)),Log (a,b)⟫_ℝ := by
    apply hp a haU
    intro hz
    have he := (hright (a,b) hab).2
    rw [show (a,b).1 = a from rfl, hz,hzero a haS] at he
    exact hab' he
  let T' := ((T₀ ∩ Prod.fst ⁻¹' U) ∩ (fun p : E × E => (p.1,(0:E))) ⁻¹' S)
    ∩ {p : E × E | p.1 ≠ p.2}
  have hT' : IsOpen T' :=
    ((hT₀.inter (hU.preimage continuous_fst)).inter
      (hS.preimage (continuous_fst.prodMk continuous_const))).inter
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hxy' : (x,y) ∈ T' := ⟨⟨⟨hxy,hxU⟩,hxS⟩,hne⟩
  have hpos' (p : E × E) (h : p ∈ T') : 0 < coordinateMetricSpeed G p.1 (Log p) :=
    Real.sqrt_pos.2 (hpos p.1 p.2 (hsub h.1.1.1) h.1.1.2 h.1.2 h.2)
  have hgauss' (p : E × E) (h : p ∈ T') :=
    hGauss p.1 p.2 (hsub h.1.1.1) (hpos' p h).ne'
  have hinit := smoothPatch_initial_covector_eventually G Log W T' hT' x y hxy'
    hpos' (fun p h => (hrev p h.1.1.1).2)
    (fun p h => (hgauss' p h).1) (fun p h => (hgauss' p h).2)
  have hyx := (hrev (x,y) hxy).1
  have hvS := (hright (y,x) hyx).1
  have hpin : ContDiff ℝ ∞ (fun z : E => (y,z)) := contDiff_const.prodMk contDiff_id
  have hpinat (z : E) : ContDiffAt ℝ ∞ (fun w : E => (y,w)) z := hpin.contDiffAt
  have hdE : DifferentiableAt ℝ (fun z => Exp (y,z)) (Log (y,x)) :=
    ((hExp.contDiffAt (hS.mem_nhds hvS)).comp (Log (y,x)) (hpinat (Log (y,x)))).differentiableAt (by simp)
  have hdL : DifferentiableAt ℝ (fun z => Log (y,z)) x :=
    ((hLog.contDiffAt (hT.mem_nhds hyx)).comp x (hpinat x)).differentiableAt (by simp)
  have hE : HasFDerivAt (fun z => Exp (y,z)) D (Log (y,x)) := hdE.hasFDerivAt
  have hL : HasFDerivAt (fun z => Log (y,z)) B x := hdL.hasFDerivAt
  have hlocR : ∀ᶠ z in 𝓝 x, Exp (y,Log (y,z)) = z := by
    filter_upwards [hpin.continuous.continuousAt.eventually_mem (hT.mem_nhds hyx)] with z hz
    exact (hright (y,z) hz).2
  have hlocL : ∀ᶠ z in 𝓝 (Log (y,x)), Log (y,Exp (y,z)) = z := by
    filter_upwards [hpin.continuous.continuousAt.eventually_mem (hS.mem_nhds hvS)] with z hz
    exact (hleft (y,z) hz).2
  exact smoothPatch_actual_phase_mixed_rank G y x (fun z => Exp (y,z)) Log D B hE hL
    (hright (y,x) hyx).2 hlocR hlocL (hpos y x hyx hyU hyS hne.symm)
    (hsym y hyU) (hp y hyU) hinit H τ hτ

/-- Pull input chart derivative vectors into the actual Exp image and
test mixed output rows via a pin tangent parametrization onto H. -/
theorem smoothPatch_mixed_chart_rank
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : E → E →L[ℝ] E) (Log : E × E → E) (x y : E)
    (D : E →L[ℝ] E) (C : V →L[ℝ] E) (K : W →L[ℝ] E)
    (H : Submodule ℝ E) (τ : ℝ)
    (hC : Function.Injective C) (hCT : ∀ v, C v ∈ H.map D.toLinearMap)
    (hK : ∀ η ∈ H, ∃ w, K w = η)
    (hRank : ∀ h₁ ∈ H.map D.toLinearMap, ∀ h₂ ∈ H.map D.toLinearMap,
      fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x h₁ =
        fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x h₂ →
      (∀ η ∈ H,
        fderiv ℝ (fun z => τ * fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,z))) y η) x h₁ =
        fderiv ℝ (fun z => τ * fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,z))) y η) x h₂) →
        h₁ = h₂) :
    ∀ v₁ v₂ : V,
    fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x (C v₁) =
      fderiv ℝ (fun z => coordinateMetricSpeed G y (Log (y,z))) x (C v₂) →
    (∀ w : W,
      fderiv ℝ (fun z => τ * fderiv ℝ
        (fun q => coordinateMetricSpeed G q (Log (q,z))) y (K w)) x (C v₁) =
      fderiv ℝ (fun z => τ * fderiv ℝ
        (fun q => coordinateMetricSpeed G q (Log (q,z))) y (K w)) x (C v₂)) →
      v₁ = v₂ := by
  intro v₁ v₂ hr hm
  apply hC
  apply hRank _ (hCT _) _ (hCT _) hr
  intro η hη
  obtain ⟨w,rfl⟩ := hK η hη
  exact hm w

/-- A fixed quantitative mixed minor has a strictly positive lower
singular bound throughout an open parameter neighborhood. -/
theorem smoothPatch_mixed_rank_persistence
    {P V W : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : P → V →L[ℝ] W) (p : P) (hA : ContinuousAt A p)
    (hinj : Function.Injective (A p)) :
    ∃ c > 0, ∀ᶠ q in 𝓝 p, ∀ v, c*‖v‖ ≤ ‖A q v‖ := by
  obtain ⟨m,hm,hlow⟩ := smoothPatch_injective_lower (A p) hinj
  refine ⟨m/2,by positivity,?_⟩
  have he : ∀ᶠ q in 𝓝 p, dist (A q) (A p) < m/2 :=
    hA.eventually_mem (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [he] with q hq v
  have hbound : ‖(A q - A p) v‖ ≤ (m/2)*‖v‖ := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (by simpa only [dist_eq_norm] using hq.le)
  have heq : A p v = A q v - (A q - A p) v := by simp
  have ht := norm_sub_le (A q v) ((A q - A p) v)
  rw [←heq] at ht
  linarith [hlow v]

/-- For a smooth joint phase the second-coordinate partial differential
is itself smooth. This is the actual bundled covector field, not an
independently selected derivative. -/
theorem smoothPatch_partial_right_smooth
    {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V × W → F) {U : Set (V × W)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun p : V × W => fderiv ℝ (fun w => f (p.1,w)) p.2) U := by
  intro p hp
  have hmap : ContDiffAt ℝ ∞ (fun a : (V × W) × W => (a.1.1,a.2)) (p,p.2) :=
    ((contDiff_fst.fst).prodMk contDiff_snd).contDiffAt
  have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun p : V × W => fun w : W => f (p.1,w))) (p,p.2) :=
    (hf.contDiffAt (hU.mem_nhds hp)).comp (p,p.2) hmap
  exact (hc.fderiv contDiffAt_snd (by simp)).contDiffWithinAt

/-- A mixed derivative of a jointly smooth scalar phase, a map from
first-variable tangents to second-variable covectors, is continuous. -/
theorem smoothPatch_actual_mixed_continuous
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V × W → ℝ) {U : Set (V × W)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (fun p : V × W => fderiv ℝ (fun v : V =>
      fderiv ℝ (fun w : W => f (v,w)) p.2) p.1) U := by
  let g : V × W → (W →L[ℝ] ℝ) := fun p => fderiv ℝ (fun w => f (p.1,w)) p.2
  have hg : ContDiffOn ℝ ∞ g U := smoothPatch_partial_right_smooth f hU hf
  have hs : ContDiffOn ℝ ∞ (fun p : V × W => fderiv ℝ (fun v : V => g (v,p.2)) p.1) U := by
    intro p hp
    have hmap : ContDiffAt ℝ ∞ (fun a : (V × W) × V => (a.2,a.1.2)) (p,p.1) :=
      (contDiff_snd.prodMk contDiff_fst.snd).contDiffAt
    have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun p : V × W => fun v : V => g (v,p.2))) (p,p.1) :=
      (hg.contDiffAt (hU.mem_nhds hp)).comp (p,p.1) hmap
    exact (hc.fderiv contDiffAt_fst (by simp)).contDiffWithinAt
  exact hs.continuousOn

end Falconer
