import Falconer.MetricLocalExp
import Falconer.FlowUniqueness

/-! Reverse the very same signed geodesic family using ODE uniqueness.
The reverse initial point and velocity must belong to the exponential collar;
no independent choice of a connecting curve is made. -/
open Set
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem hasDerivAt_metricSpray_reverse
    (G : E → E →L[ℝ] E) {c : ℝ → E × E} {t : ℝ}
    (h : HasDerivAt c (metricSprayField G (c (1-t))) (1-t)) :
    HasDerivAt (fun s : ℝ => scaleSprayVelocity (-1) (c (1-s)))
      (metricSprayField G (scaleSprayVelocity (-1) (c (1-t)))) t := by
  have harg : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
    simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hd := h.scomp t harg
  have ha : HasDerivAt (fun s : ℝ => (c (1-s)).1) ((-1:ℝ) • (c (1-t)).2) t := by
    simpa [Function.comp_def,metricSprayField] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  have hb : HasDerivAt (fun s : ℝ => (c (1-s)).2)
      ((-1:ℝ) • (-metricSprayCoefficient G (c (1-t)).1 (c (1-t)).2 (c (1-t)).2)) t := by
    simpa [Function.comp_def,metricSprayField] using
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  have hk := HasDerivAt.prodMk ha (HasDerivAt.const_smul (-1:ℝ) hb)
  simpa only [Function.comp_def,metricSprayField,scaleSprayVelocity,map_smul,
    ContinuousLinearMap.smul_apply,smul_neg] using hk

theorem metricRay_reverse_family
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (W : Set (E × E))
    (hRay : ∀ p ∈ W, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (p : E × E) (hpW : p ∈ W)
    (hrev : scaleSprayVelocity (-1) (Ray (1,p)) ∈ W) :
    EqOn (fun t => scaleSprayVelocity (-1) (Ray (1-t,p)))
      (fun t => Ray (t,scaleSprayVelocity (-1) (Ray (1,p)))) (Ioo (-1:ℝ) 2) := by
  have hder (q : E × E) (hq : q ∈ W) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
      HasDerivAt (fun s : ℝ => Ray (s,q)) (metricSprayField G (Ray (t,q))) t := by
    simpa only [metricSprayField,Prod.eta] using
      (((hRay q hq).2 t ht).2.1.prodMk ((hRay q hq).2 t ht).2.2)
  apply eqOn_of_coordinate_ODE_solutions (hU.prod isOpen_univ)
    ((contDiffOn_metricSprayField hU hG hp).of_le (by simp)) isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (t₀ := 0) (by norm_num)
  · intro t ht
    have ht' : 1-t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    exact ⟨⟨((hRay p hpW).2 _ ht').1,mem_univ _⟩,
      hasDerivAt_metricSpray_reverse G (hder p hpW _ ht')⟩
  · intro t ht
    have ht' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.1], ht.2⟩
    exact ⟨⟨((hRay _ hrev).2 t ht').1,mem_univ _⟩,hder _ hrev t ht'⟩
  · simp [(hRay _ hrev).1]

/-- In particular, the reverse exponential endpoint is the original
initial point and its final velocity is the negative original velocity. -/
theorem metricRay_reverse_endpoint
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (W : Set (E × E))
    (hRay : ∀ p ∈ W, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (p : E × E) (hpW : p ∈ W)
    (hrev : scaleSprayVelocity (-1) (Ray (1,p)) ∈ W) :
    Ray (1,scaleSprayVelocity (-1) (Ray (1,p))) = scaleSprayVelocity (-1) p := by
  have h := metricRay_reverse_family hU hG hp Ray W hRay p hpW hrev
    (show (1:ℝ) ∈ Ioo (-1:ℝ) 2 by norm_num)
  simpa [(hRay p hpW).1] using h.symm

/-- The stationary ray is fixed throughout the collar. -/
theorem metricRay_zero_velocity
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (W : Set (E × E))
    (hRay : ∀ p ∈ W, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (x : E) (hx : (x,0) ∈ W) :
    EqOn (fun t : ℝ => Ray (t,(x,0))) (fun _ => (x,0)) (Ioo (-2:ℝ) 2) := by
  have hzero : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hxU := ((hRay (x,0) hx).2 0 hzero).1
  rw [(hRay (x,0) hx).1] at hxU
  apply eqOn_of_coordinate_ODE_solutions (hU.prod isOpen_univ)
    ((contDiffOn_metricSprayField hU hG hp).of_le (by simp)) isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (t₀ := 0) hzero
  · intro t ht
    obtain ⟨hmem,h1,h2⟩ := (hRay _ hx).2 t ht
    exact ⟨⟨hmem,mem_univ _⟩,by simpa only [metricSprayField,Prod.eta] using h1.prodMk h2⟩
  · intro t ht
    exact ⟨⟨hxU,mem_univ _⟩,by simpa [metricSprayField] using hasDerivAt_const t (x,(0:E))⟩
  · exact (hRay _ hx).1

/-- Shrinking to an open input collar enforces reverse membership.
This uses the same continuous flow at time one and its stationary ray. -/
theorem metricRay_reverse_open_collar
    (Ray : ℝ × (E × E) → E × E) {W : Set (E × E)} (hW : IsOpen W)
    (x : E) (hx : (x,0) ∈ W)
    (hcont : ContinuousOn (fun p => Ray (1,p)) W)
    (hzero : Ray (1,(x,0)) = (x,0)) :
    ∃ W' : Set (E × E), IsOpen W' ∧ (x,0) ∈ W' ∧
      W' ⊆ W ∧ ∀ p ∈ W', scaleSprayVelocity (-1) (Ray (1,p)) ∈ W := by
  let f : E × E → E × E := fun p => scaleSprayVelocity (-1) (Ray (1,p))
  have hscale : Continuous (scaleSprayVelocity (-1:ℝ) : E × E → E × E) :=
    continuous_fst.prodMk (continuous_const.smul continuous_snd)
  have hf : ContinuousOn f W := hscale.continuousOn.comp hcont (mapsTo_univ _ _)
  let W' := W ∩ f ⁻¹' W
  have ho : IsOpen W' := hf.isOpen_inter_preimage hW hW
  exact ⟨W',ho,⟨hx,by simp [f,hzero,scaleSprayVelocity,hx]⟩, inter_subset_left,
    fun p hp => hp.2⟩

/-- The existing smooth local metric exponential supplies an actual
reversible subfamily on a smaller open collar, constructed by intersection
with the time-one reverse initial-state preimage.  No reversibility
premise is added to the metric spray theorem. -/
theorem exists_metricLocalExp_reversible {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ W W' : Set (E × E), IsOpen W ∧ IsOpen W' ∧ (x₀,0) ∈ W' ∧ W' ⊆ W ∧
      ∃ Exp : E × E → E, ∃ Ray : ℝ × (E × E) → E × E,
      ContDiffOn ℝ ∞ Exp W ∧
      ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ W) ∧
      (∀ x : E, (x,0) ∈ W → Exp (x,0) = x ∧
        ∀ v : E, HasDerivAt (fun s : ℝ ↦ Exp (x,s • v)) v 0) ∧
      (∀ z ∈ W, Ray (0,z) = z ∧
        (∀ t : ℝ, |t| ≤ 1 → scaleSprayVelocity t z ∈ W ∧
          (Ray (t,z)).1 = Exp (scaleSprayVelocity t z)) ∧
        ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
          HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) ∧
      ∀ p ∈ W', scaleSprayVelocity (-1) (Ray (1,p)) ∈ W ∧
        Ray (1,scaleSprayVelocity (-1) (Ray (1,p))) = scaleSprayVelocity (-1) p ∧
        Exp (scaleSprayVelocity (-1) (Ray (1,p))) = p.1 := by
  obtain ⟨W,hW,hW0,Exp,Ray,hExp,hRay,hjet,hflow⟩ :=
    exists_smooth_metricLocalExp_signed hU hG hp hx
  have hF : ∀ p ∈ W, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t :=
    fun p h => ⟨(hflow p h).1,(hflow p h).2.2⟩
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hstat := metricRay_zero_velocity hU hG hp Ray W hF x₀ hW0 h1
  have hc : ContinuousOn (fun p => Ray (1,p)) W :=
    hRay.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p h => ⟨h1,h⟩)
  obtain ⟨W',hW',hW'0,hsub,hrev⟩ := metricRay_reverse_open_collar Ray hW x₀ hW0 hc hstat
  refine ⟨W,W',hW,hW',hW'0,hsub,Exp,Ray,hExp,hRay,hjet,hflow,?_⟩
  intro p h
  have hrevW := hrev p h
  have heq := metricRay_reverse_endpoint hU hG hp Ray W hF p (hsub h) hrevW
  refine ⟨hrevW,heq,?_⟩
  have hExp1 := ((hflow _ hrevW).2.1 1 (by norm_num)).2
  rw [heq] at hExp1
  simpa [scaleSprayVelocity] using hExp1.symm

end Falconer
