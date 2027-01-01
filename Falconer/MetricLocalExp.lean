import Falconer.LocalExponentialExtension
import Falconer.MetricFlowScaling

/-! Fixed-small-time construction of the coordinate exponential;
time consistency supplies the first velocity jet with either sign. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_smooth_metricLocalExp_signed {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ W : Set (E × E), IsOpen W ∧ (x₀,0) ∈ W ∧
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
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) := by
  obtain ⟨r,hr,F,hF,H⟩ := exists_smooth_metricSprayFlow hU hG hp hx
  let τ := r/2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτr : τ < r := by dsimp [τ]; linarith
  have hτI : τ ∈ Ioo (-r) r := ⟨by linarith,hτr⟩
  have h0I : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  let V := ball (x₀,(0:E)) r
  let W := (scaleSprayVelocity (τ⁻¹)) ⁻¹' V
  have hW : IsOpen W := isOpen_ball.preimage (continuous_fst.prodMk (continuous_const.smul continuous_snd))
  let Exp : E × E → E := fun z ↦ (F (τ,scaleSprayVelocity (τ⁻¹) z)).1
  have hcd : ContDiff ℝ ∞ (fun z : E × E ↦ (τ,scaleSprayVelocity τ⁻¹ z)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.const_smul _))
  let arg : ℝ × (E × E) → ℝ × (E × E) :=
    fun w ↦ (τ * w.1, scaleSprayVelocity τ⁻¹ w.2)
  let Ray : ℝ × (E × E) → E × E := fun w ↦ scaleSprayVelocity τ (F (arg w))
  have hti (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) : τ*t ∈ Ioo (-r) r := by
    have ha : (-2:ℝ) < t := ht.1
    have hb : t < (2:ℝ) := ht.2
    have ha' := mul_lt_mul_of_pos_left ha hτ
    have hb' := mul_lt_mul_of_pos_left hb hτ
    dsimp [τ] at *
    constructor <;> linarith
  have harg : ContDiff ℝ ∞ arg :=
    (contDiff_const.mul contDiff_fst).prodMk
      (contDiff_snd.fst.prodMk (contDiff_snd.snd.const_smul _))
  have hR : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ W) := by
    have hh := hF.comp harg.contDiffOn (s := Ioo (-2:ℝ) 2 ×ˢ W)
      (fun w hw ↦ ⟨hti w.1 hw.1,hw.2⟩)
    exact hh.fst.prodMk (hh.snd.const_smul _)
  refine ⟨W,hW,?_,Exp,Ray,(hF.comp hcd.contDiffOn (fun _ h ↦ ⟨hτI,h⟩)).fst,hR,?_,?_⟩
  · change scaleSprayVelocity τ⁻¹ (x₀,0) ∈ V
    simpa [scaleSprayVelocity,V] using mem_ball_self (x := (x₀,(0:E))) hr
  · intro x hx'
    have hv₀ : (x,(0:E)) ∈ V := by
      change scaleSprayVelocity τ⁻¹ (x,0) ∈ V at hx'
      simpa [scaleSprayVelocity] using hx'
    have scale {w : E} (hw : (x,w) ∈ V) {s : ℝ} (hs : |s| ≤ τ) :
        Exp (x,s • w) = (F (s,(x,w))).1 := by
      have hσ : |s / τ| ≤ 1 := by
        rw [abs_div,abs_of_pos hτ,div_le_iff₀ hτ,one_mul]
        exact hs
      have he := congrArg Prod.fst ((metricSprayFlow_scale hU hG hp hr H hw hσ) hτI)
      change (F ((s/τ)*τ,(x,w))).1 = (F (τ,(x,(s/τ) • w))).1 at he
      rw [div_mul_cancel₀ s hτ.ne'] at he
      simpa [Exp,scaleSprayVelocity,smul_smul,div_eq_mul_inv,mul_comm] using he.symm
    refine ⟨?_,?_⟩
    · have he := scale (s := 0) hv₀ (by simpa using hτ.le)
      simpa [(H (x,0) hv₀).1] using he
    · intro v
      have hadm (w : E) (hw : (x,w) ∈ V) :
          HasDerivAt (fun s : ℝ ↦ Exp (x,s • w)) w 0 := by
        have hd := ((H (x,w) hw).2 0 h0I).2.1
        rw [(H (x,w) hw).1] at hd
        apply hd.congr_of_eventuallyEq
        have hnear : ∀ᶠ s in 𝓝 (0:ℝ), |s| < τ :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hτ)
        exact hnear.mono fun s hs ↦ scale hw hs.le
      have hc : Continuous (fun a : ℝ ↦ (x,a • v)) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      have hbase : (x,(0:ℝ) • v) ∈ V := by rwa [zero_smul]
      have hnear : ∀ᶠ a : ℝ in 𝓝 0, (x,a • v) ∈ V :=
        hc.continuousAt.eventually_mem ((show IsOpen V from isOpen_ball).mem_nhds hbase)
      obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp hnear
      let a := δ/2
      have ha : 0 < a := by dsimp [a]; linarith
      have hav : (x,a • v) ∈ V := hδV (by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]; dsimp [a]; linarith)
      have h1 := hadm (a • v) hav
      have h1' : HasDerivAt (fun s : ℝ ↦ Exp (x,s • (a • v))) (a • v) (a⁻¹ * 0) := by
        simpa using h1
      have hlin : HasDerivAt (fun t : ℝ ↦ a⁻¹*t) a⁻¹ 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_mul a⁻¹
      have hd := h1'.scomp (0:ℝ) hlin
      have he (t : ℝ) : (a⁻¹*t)*a = t := by
        rw [mul_assoc,mul_comm t a,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
      simpa [Function.comp_def,smul_smul,he,ha.ne'] using hd
  · rintro ⟨x,v⟩ hp'
    let p := scaleSprayVelocity τ⁻¹ (x,v)
    have hmem : p ∈ V := hp'
    have he := (H p hmem).1
    refine ⟨?_,?_,?_⟩
    · change scaleSprayVelocity τ (F (τ*0,p)) = (x,v)
      rw [mul_zero,he]
      simp [p,scaleSprayVelocity,smul_smul,hτ.ne']
    · intro t ht
      have hp'₂ : scaleSprayVelocity t p ∈ V := by
        have hh := mem_ball.mp hmem
        rw [Prod.dist_eq,max_lt_iff,dist_zero_right] at hh
        apply mem_ball.mpr
        rw [Prod.dist_eq,max_lt_iff,dist_zero_right]
        refine ⟨hh.1,?_⟩
        change ‖t • p.2‖ < r
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hh.2
      have hcomm : scaleSprayVelocity τ⁻¹ (scaleSprayVelocity t (x,v)) =
          scaleSprayVelocity t p := by
        simp [p,scaleSprayVelocity,smul_smul,mul_comm]
      refine ⟨?_,?_⟩
      · change scaleSprayVelocity τ⁻¹ (scaleSprayVelocity t (x,v)) ∈ V
        rwa [hcomm]
      · have hf := congrArg Prod.fst ((metricSprayFlow_scale hU hG hp hr H hmem ht) hτI)
        change (F (t*τ,p)).1 = (F (τ,scaleSprayVelocity t p)).1 at hf
        change (F (τ*t,p)).1 = (F (τ,scaleSprayVelocity τ⁻¹ (scaleSprayVelocity t (x,v)))).1
        rw [hcomm,mul_comm τ t]
        exact hf
    · intro t ht
      obtain ⟨hpos,h1,h2⟩ := (H p hmem).2 _ (hti t ht)
      have hlin : HasDerivAt (fun s : ℝ ↦ τ*s) τ t := by
        simpa using (hasDerivAt_id t).const_mul τ
      refine ⟨hpos,h1.scomp t hlin,?_⟩
      have hD := HasDerivAt.const_smul τ (h2.scomp t hlin)
      simpa only [Function.comp_def,Ray,arg,scaleSprayVelocity,map_smul,
        ContinuousLinearMap.smul_apply,smul_neg] using hD

theorem exists_smooth_metricLocalExp {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ W : Set (E × E), IsOpen W ∧ (x₀,0) ∈ W ∧ ∃ Exp : E × E → E,
      ContDiffOn ℝ ∞ Exp W ∧
      (∀ x : E, (x,0) ∈ W → Exp (x,0) = x ∧
        ∀ v : E, HasDerivAt (fun s : ℝ ↦ Exp (x,s • v)) v 0) ∧
      (∀ x v : E, (x,v) ∈ W → ∃ c d : ℝ → E,
        c 0 = x ∧ d 0 = v ∧ c 1 = Exp (x,v) ∧
        ∀ t ∈ Icc (0:ℝ) 1, c t ∈ U ∧ HasDerivAt c (d t) t ∧
          HasDerivAt d (-metricSprayCoefficient G (c t) (d t) (d t)) t) := by
  obtain ⟨W,hW,hW0,Exp,Ray,hExp,_,hjet,hRay⟩ :=
    exists_smooth_metricLocalExp_signed hU hG hp hx
  refine ⟨W,hW,hW0,Exp,hExp,hjet,?_⟩
  intro x v h
  obtain ⟨hzero,he,hflow⟩ := hRay (x,v) h
  refine ⟨fun t ↦ (Ray (t,(x,v))).1, fun t ↦ (Ray (t,(x,v))).2,
    congrArg Prod.fst hzero, congrArg Prod.snd hzero, ?_,?_⟩
  · simpa [scaleSprayVelocity] using (he 1 (by norm_num)).2
  · intro t ht
    exact hflow t ⟨by linarith [ht.1],by linarith [ht.2]⟩

section Extension
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

/-- A global smooth extension of the local exponential, retaining a single
smooth family of signed geodesics on an open neighborhood of a closed ball. -/
theorem exists_extended_metricLocalExp_signed [HasContDiffBump (V × V)]
    {G : V → V →L[ℝ] V} {U : Set V} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (h0 : (0 : V) ∈ U) :
    ∃ a > (0 : ℝ), ∃ Exp : V × V → V, ∃ Ray : ℝ × (V × V) → V × V,
      ContDiff ℝ ∞ Exp ∧ (∀ x : V, Exp (x,0) = x) ∧
      (∀ v : V, HasDerivAt (fun s : ℝ ↦ Exp (0,s • v)) v 0) ∧
      ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ closedBall (0 : V × V) a) ∧
      (∀ z ∈ closedBall (0 : V × V) a, Ray (0,z) = z ∧
        (∀ t : ℝ, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z)) ∧
        ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
          HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) := by
  obtain ⟨W,hW,hW0,E₀,Ray,hE₀,hRay,hjet,hgeo⟩ :=
    exists_smooth_metricLocalExp_signed hU hG hp h0
  obtain ⟨b,hb⟩ := exists_expInput_bump (V := V) hW hW0
  have ha : closedBall (0 : V × V) b.rIn ⊆ W := by
    intro z hz
    exact hb (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt b.rIn_lt_rOut))
  refine ⟨b.rIn,b.rIn_pos,extendLocalExp b E₀,Ray,contDiff_extendLocalExp b hE₀ hb,
    extendLocalExp_zero b (fun x hx ↦ (hjet x (hb hx)).1),
    fun v ↦ extendLocalExp_velocity_jet b ((hjet 0 hW0).2 v),
    hRay.mono (fun _ hz ↦ ⟨hz.1,ha hz.2⟩),?_⟩
  rintro ⟨x,v⟩ hz
  obtain ⟨hzero,hscale,hflow⟩ := hgeo _ (ha hz)
  refine ⟨hzero,?_,hflow⟩
  intro t ht
  have hz' : scaleSprayVelocity t (x,v) ∈ closedBall (0 : V × V) b.rIn := by
    have h := mem_closedBall.mp hz
    change dist (x,v) (0,0) ≤ b.rIn at h
    rw [Prod.dist_eq,max_le_iff] at h
    apply mem_closedBall.mpr
    change dist (scaleSprayVelocity t (x,v)) (0,0) ≤ b.rIn
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨h.1,?_⟩
    change dist (t • v) 0 ≤ b.rIn
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (by simpa [dist_zero_right] using h.2)
  rw [extendLocalExp_agrees b E₀ hz']
  exact (hscale t ht).2

theorem exists_extended_metricLocalExp [HasContDiffBump (V × V)]
    {G : V → V →L[ℝ] V} {U : Set V} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (h0 : (0 : V) ∈ U) :
    ∃ a > (0 : ℝ), ∃ Exp : V × V → V,
      ContDiff ℝ ∞ Exp ∧ (∀ x : V, Exp (x,0) = x) ∧
      (∀ v : V, HasDerivAt (fun s : ℝ ↦ Exp (0,s • v)) v 0) ∧
      (∀ x v : V, (x,v) ∈ closedBall (0 : V × V) a → ∃ c d : ℝ → V,
        c 0 = x ∧ d 0 = v ∧ c 1 = Exp (x,v) ∧
        ∀ t ∈ Icc (0:ℝ) 1, c t ∈ U ∧ HasDerivAt c (d t) t ∧
          HasDerivAt d (-metricSprayCoefficient G (c t) (d t) (d t)) t) := by
  obtain ⟨W,hW,hW0,E₀,hE₀,hjet,hgeo⟩ := exists_smooth_metricLocalExp hU hG hp h0
  obtain ⟨b,hb⟩ := exists_expInput_bump (V := V) hW hW0
  refine ⟨b.rIn,b.rIn_pos,extendLocalExp b E₀,contDiff_extendLocalExp b hE₀ hb,
    extendLocalExp_zero b (fun x hx ↦ (hjet x (hb hx)).1),?_ ,?_⟩
  · exact fun v ↦ extendLocalExp_velocity_jet b ((hjet 0 hW0).2 v)
  · intro x v hx
    rw [extendLocalExp_agrees b E₀ hx]
    exact hgeo x v (hb (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt b.rIn_lt_rOut)))

end Extension

end Falconer
