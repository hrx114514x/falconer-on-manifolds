import Falconer.MetricLogRayAssembly

/-! Affine reparameterization of one genuine signed metric ray.
A shifted initial state must lie in the same source collar; logarithm
identification then uses the actual inverse of its exponential. -/
open Set
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem hasDerivAt_metricSpray_affine_time
    (G : E → E →L[ℝ] E) {c : ℝ → E × E}
    {t a σ : ℝ} (h : HasDerivAt c (metricSprayField G (c (a+σ*t))) (a+σ*t)) :
    HasDerivAt (fun s : ℝ => scaleSprayVelocity σ (c (a+σ*s)))
      (metricSprayField G (scaleSprayVelocity σ (c (a+σ*t)))) t := by
  have harg : HasDerivAt (fun s : ℝ => a+σ*s) σ t := by
    simpa using ((hasDerivAt_id t).const_mul σ).const_add a
  have hd := h.scomp t harg
  have ha : HasDerivAt (fun s : ℝ => (c (a+σ*s)).1) (σ • (c (a+σ*t)).2) t := by
    simpa [Function.comp_def, metricSprayField] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  have hb : HasDerivAt (fun s : ℝ => (c (a+σ*s)).2)
      (σ • (-metricSprayCoefficient G (c (a+σ*t)).1 (c (a+σ*t)).2 (c (a+σ*t)).2)) t := by
    simpa [Function.comp_def, metricSprayField] using
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  have hk := HasDerivAt.prodMk ha (HasDerivAt.const_smul σ hb)
  simpa only [Function.comp_def,metricSprayField,scaleSprayVelocity,map_smul,
    ContinuousLinearMap.smul_apply,smul_neg] using hk

/-- Both positive and negative affine time shifts, including zero speed.
The connected common signed-time interval contains the initial point. -/
theorem metricRay_affine_shift
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (S : Set (E × E))
    (hRay : ∀ p ∈ S, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (p : E × E) (hpS : p ∈ S) (a σ : ℝ) (ha : a ∈ Ioo (-2:ℝ) 2)
    (hq : scaleSprayVelocity σ (Ray (a,p)) ∈ S) :
    EqOn (fun t => scaleSprayVelocity σ (Ray (a+σ*t,p)))
      (fun t => Ray (t,scaleSprayVelocity σ (Ray (a,p))))
      (Ioo (-2:ℝ) 2 ∩ (fun t : ℝ => a+σ*t) ⁻¹' Ioo (-2:ℝ) 2) := by
  let J := Ioo (-2:ℝ) 2 ∩ (fun t : ℝ => a+σ*t) ⁻¹' Ioo (-2:ℝ) 2
  have ho : IsOpen J := isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))
  have hc : Convex ℝ J := by
    refine (convex_Ioo _ _).inter ?_
    simpa only [preimage_preimage, Function.comp_def, smul_eq_mul] using
      (((convex_Ioo (-2:ℝ) 2).translate_preimage_right a).smul_preimage σ)
  have h0 : (0:ℝ) ∈ J := by
    refine ⟨by norm_num,?_⟩
    simpa using ha
  have hder (q : E × E) (hq' : q ∈ S) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
      HasDerivAt (fun s : ℝ => Ray (s,q)) (metricSprayField G (Ray (t,q))) t := by
    simpa only [metricSprayField,Prod.eta] using
      (((hRay q hq').2 t ht).2.1.prodMk ((hRay q hq').2 t ht).2.2)
  apply eqOn_of_coordinate_ODE_solutions (hU.prod isOpen_univ)
    ((contDiffOn_metricSprayField hU hG hp).of_le (by simp)) ho hc.isPreconnected
    (t₀ := 0) h0
  · intro t ht
    exact ⟨⟨((hRay p hpS).2 _ ht.2).1,mem_univ _⟩,
      hasDerivAt_metricSpray_affine_time G (hder p hpS _ ht.2)⟩
  · intro t ht
    exact ⟨⟨((hRay _ hq).2 _ ht.1).1,mem_univ _⟩,hder _ hq _ ht.1⟩
  · simp [(hRay _ hq).1]

/-- The same actual inverse chart identifies a displaced logarithm along
a single ray with the signed difference of its parameters times the
velocity at the earlier base.  No order or nonzero hypothesis on a,b. -/
theorem metricLog_same_ray_shift
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (S T : Set (E × E)) (Exp Log : E × E → E)
    (hRay : ∀ p ∈ S, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (hExp : ∀ p ∈ S, (Ray (1,p)).1 = Exp p)
    (hLog : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (p : E × E) (hpS : p ∈ S) (a b : ℝ) (ha : a ∈ Ioo (-2:ℝ) 2)
    (hb : b ∈ Ioo (-2:ℝ) 2)
    (hq : scaleSprayVelocity (b-a) (Ray (a,p)) ∈ S) :
    ((Ray (a,p)).1,(Ray (b,p)).1) ∈ T ∧
      Log ((Ray (a,p)).1,(Ray (b,p)).1) = (b-a) • (Ray (a,p)).2 := by
  have hmem : (1:ℝ) ∈ Ioo (-2:ℝ) 2 ∩ (fun t : ℝ => a+(b-a)*t) ⁻¹' Ioo (-2:ℝ) 2 := by
    refine ⟨by norm_num,?_⟩
    change a+(b-a)*1 ∈ Ioo (-2:ℝ) 2
    have hab : a+(b-a)*1 = b := by ring
    rwa [hab]
  have he := metricRay_affine_shift hU hG hp Ray S hRay p hpS a (b-a) ha hq hmem
  have he' : (Ray (b,p)).1 = Exp (scaleSprayVelocity (b-a) (Ray (a,p))) := by
    rw [← hExp _ hq]
    have hf := congrArg Prod.fst he
    have hab : a+(b-a)*1 = b := by ring
    simpa [scaleSprayVelocity,hab] using hf
  have hl := hLog _ hq
  rw [← he'] at hl
  exact hl

/-- Express the displaced logarithm directly in exponential coordinates,
and obtain the backwards logarithm at the very same pin. The unit-speed
hypothesis, when provided, concerns the original ray velocity; the
identities themselves need no normalization. -/
theorem metricLog_same_exp_ray_shift
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (S T : Set (E × E)) (Exp Log : E × E → E)
    (hRay : ∀ p ∈ S, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (hExp : ∀ p ∈ S, (Ray (1,p)).1 = Exp p)
    (hLog : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (p : E × E) (hpS : p ∈ S) (a b : ℝ)
    (ha : a ∈ Ioo (-2:ℝ) 2) (hb : b ∈ Ioo (-2:ℝ) 2)
    (haS : scaleSprayVelocity a p ∈ S) (hbS : scaleSprayVelocity b p ∈ S)
    (hq : scaleSprayVelocity (b-a) (Ray (a,p)) ∈ S)
    (hback : scaleSprayVelocity (-a) (Ray (a,p)) ∈ S) :
    let x := Exp (scaleSprayVelocity a p)
    let z := Exp (scaleSprayVelocity b p)
    let w := (Ray (a,p)).2
    (x,z) ∈ T ∧ Log (x,z) = (b-a) • w ∧
      (x,p.1) ∈ T ∧ Log (x,p.1) = (-a) • w := by
  have hzero : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hscale (c : ℝ) (hc : c ∈ Ioo (-2:ℝ) 2)
      (hcS : scaleSprayVelocity c p ∈ S) :
      (Ray (c,p)).1 = Exp (scaleSprayVelocity c p) := by
    have hq' : scaleSprayVelocity c (Ray (0,p)) ∈ S := by rwa [(hRay p hpS).1]
    have hm : (1:ℝ) ∈ Ioo (-2:ℝ) 2 ∩ (fun t : ℝ => 0+c*t) ⁻¹' Ioo (-2:ℝ) 2 :=
      ⟨by norm_num,by simpa using hc⟩
    have he := metricRay_affine_shift hU hG hp Ray S hRay p hpS 0 c hzero hq' hm
    have hf := congrArg Prod.fst he
    rw [← hExp _ hcS]
    simpa [scaleSprayVelocity,(hRay p hpS).1] using hf
  have h1 := metricLog_same_ray_shift hU hG hp Ray S T Exp Log hRay hExp hLog p hpS a b ha hb hq
  have hback' : scaleSprayVelocity (0-a) (Ray (a,p)) ∈ S := by simpa using hback
  have h2 := metricLog_same_ray_shift hU hG hp Ray S T Exp Log hRay hExp hLog p hpS a 0 ha hzero hback'
  rw [hscale a ha haS,hscale b hb hbS] at h1
  rw [hscale a ha haS,(hRay p hpS).1] at h2
  exact ⟨h1.1,h1.2,h2.1,by simpa using h2.2⟩

/-- One uniform small source ball controls every shifted initial state
for times a,b in [0,1]. This uses joint continuity on an actual signed
flow collar, compactness of the time interval and the stationary ray. -/
theorem metricRay_uniform_shift_source
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) {S : Set (E × E)}
    (hS : IsOpen S) (x₀ : E) (hx : (x₀,0) ∈ S)
    (hcont : ContinuousOn Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hRay : ∀ p ∈ S, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t) :
    ∃ r > (0:ℝ), Metric.ball (x₀,(0:E)) r ⊆ S ∧
      ∀ p ∈ Metric.ball (x₀,(0:E)) r, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
        scaleSprayVelocity (b-a) (Ray (a,p)) ∈ S := by
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hS (x₀,0) hx
  let N := (Ioo (-2:ℝ) 2 ×ˢ S) ∩ Ray ⁻¹' Metric.ball (x₀,(0:E)) ε
  have hN : IsOpen N := hcont.isOpen_inter_preimage (isOpen_Ioo.prod hS) Metric.isOpen_ball
  have hNS : Icc (0:ℝ) 1 ×ˢ {(x₀,(0:E))} ⊆ N := by
    rintro ⟨t,p⟩ ⟨ht,hp'⟩
    have ht' : t ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he : p = (x₀,0) := hp'
    subst p
    refine ⟨⟨ht',hx⟩,?_⟩
    change Ray (t,(x₀,0)) ∈ Metric.ball (x₀,(0:E)) ε
    have hstat : Ray (t,(x₀,0)) = (x₀,0) :=
      metricRay_zero_velocity hU hG hp Ray S hRay x₀ hx ht'
    rw [hstat]
    exact Metric.mem_ball_self hε
  obtain ⟨A,B,hA,hB,hIA,hxB,hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hN hNS
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp hB (x₀,0) (hxB (mem_singleton _))
  refine ⟨min r ε,lt_min hr hε,fun p hp' => hεS (Metric.ball_subset_ball (min_le_right _ _) hp'),?_⟩
  intro p hp' a ha b hb
  have hpB : p ∈ B := hrB (Metric.ball_subset_ball (min_le_left _ _) hp')
  have hmem : (a,p) ∈ N := hAB ⟨hIA ha,hpB⟩
  apply hεS
  apply metricLog_scale_ball x₀ ε _ hmem.2
  exact abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩

end Falconer
