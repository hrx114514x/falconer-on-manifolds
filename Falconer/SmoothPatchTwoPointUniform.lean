import Falconer.SmoothPatchMetricBounds
import Falconer.SmoothPatchTwoPointCaps
import Falconer.MetricLogRayShift

/-! The genuine same-source log-chart gives uniform antipodal caps.
The longer radius is used as the initial signed spray velocity; both
evaluation times and all displacements are bounded by one. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
theorem smoothPatch_actual_uniform_twoPoint
    {G : E → E →L[ℝ] E} {S T : Set (E × E)} {W : Set E}
    (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    (hp : ∀ x ∈ W, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ W, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (x₀ : E) (hx₀ : x₀ ∈ W) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T)
    (hE : ContDiffOn ℝ ∞ Exp S) (hL : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hscale : ∀ z ∈ S, ∀ t, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z))
    (hF : ∀ z ∈ S, Ray (0,z) = z ∧
       ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ W ∧
          HasDerivAt (fun s => (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s => (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ > 0, ∃ K > 0,
      let ρ := fun x y => coordinateMetricSpeed G x (Log (x,y))
      let π := fun x y => (ρ x y)⁻¹ • Log (x,y)
      ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
        ‖π y x - π y x'‖ ≤ r →
          ‖π x x' - π x y‖ ≤ K*r/dist x x' ∨
          ‖π x x' - (-π x y)‖ ≤ K*r/dist x x' := by
  obtain ⟨R₀,hR₀,hR₀S,hshift⟩ := metricRay_uniform_shift_source hW hG hp Ray hS x₀ hS0
    hRay.continuousOn hF
  obtain ⟨ε,hε,δ,hδ,A,hA,B,hB,m,hm,M,hM,hεR,hδε,hSε,hTε,hWε,hLipE,hLipL,hcmp,hpos,hsmall⟩ :=
    smoothPatch_metric_local_bounds Exp Log x₀ hS hT hW hS0 hT0 hx₀ hE hL hG.continuousOn hp
      hzero (fun p h => (hr p h).2) (fun p h => (hl p h).2) hR₀
  let ρ := fun x y => coordinateMetricSpeed G x (Log (x,y))
  let π := fun x y => (ρ x y)⁻¹ • Log (x,y)
  let K := (1+M/m)*B*(A*(M*ε))/(m*A⁻¹)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨δ,hδ,K,hK,?_⟩
  change ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
    x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0, ‖π y x - π y x'‖ ≤ r →
      ‖π x x' - π x y‖ ≤ K*r/dist x x' ∨ ‖π x x' - (-π x y)‖ ≤ K*r/dist x x'
  intro x hx x' hx' y hy hxx' hyx hyx' r hr' hdir
  have hxe := closedBall_subset_closedBall hδε hx
  have hx'e := closedBall_subset_closedBall hδε hx'
  have hye := closedBall_subset_closedBall hδε hy
  have hpair (u v : E) (hu : u ∈ closedBall x₀ ε) (hv : v ∈ closedBall x₀ ε) : (u,v) ∈ T := by
    apply hTε
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨mem_closedBall.mp hu,mem_closedBall.mp hv⟩
  have hpairs (u v : E) (hu : u ∈ closedBall x₀ ε) (hv : v ∈ closedBall (0:E) ε) :
      (u,v) ∈ closedBall (x₀,(0:E)) ε := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨mem_closedBall.mp hu,mem_closedBall.mp hv⟩
  let a := ρ y x
  let b := ρ y x'
  let c := max a b
  have ha : 0 < a := hpos y hy x hx hyx
  have hb : 0 < b := hpos y hy x' hx' hyx'
  have hd : 0 < ρ x y := hpos x hx y hy hyx.symm
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  have hac : a ≤ c := le_max_left _ _
  have hbc : b ≤ c := le_max_right _ _
  have ha01 : a/c ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha.le hc.le,(div_le_one hc).mpr hac⟩
  have hb01 : b/c ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hb.le hc.le,(div_le_one hc).mpr hbc⟩
  have habs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t| ≤ 1 := by
    rw [abs_of_nonneg ht.1]; exact ht.2
  let p := (y,c • π y x)
  let z := Exp (y,b • π y x)
  have hsmall' := hsmall x hx y hy x' hx' ha
  have hpc : p ∈ closedBall (x₀,(0:E)) ε := by
    simpa [p,c,a,b,ρ,π] using (hsmall' 1 (by norm_num)).1
  have hpball : p ∈ ball (x₀,(0:E)) R₀ := closedBall_subset_ball hεR hpc
  have hpS : p ∈ S := hR₀S hpball
  have hscaleBall (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      scaleSprayVelocity t p ∈ closedBall (x₀,(0:E)) ε := by
    simpa [p,c,a,b,ρ,π,scaleSprayVelocity] using (hsmall' t (habs t ht)).1
  have hpa : scaleSprayVelocity (a/c) p = (y,Log (y,x)) := by
    simp only [p,scaleSprayVelocity,π,smul_smul]
    change (y,(a/c*(c*a⁻¹)) • Log (y,x)) = _
    rw [show a/c*(c*a⁻¹) = 1 by field_simp,one_smul]
  have hpb : scaleSprayVelocity (b/c) p = (y,b • π y x) := by
    simp only [p,scaleSprayVelocity,smul_smul]
    rw [show b/c*c = b by field_simp]
  have hzBall : z ∈ closedBall x₀ ε := by
    have h := (hsmall' (b/c) (habs _ hb01)).2
    change Exp (y,(b/c) • (c • π y x)) ∈ ball x₀ ε at h
    rw [smul_smul,show b/c*c=b by field_simp] at h
    exact ball_subset_closedBall h
  have hshift' := metricLog_same_exp_ray_shift hW hG hp Ray S T Exp Log hF
    (fun q hq => by simpa [scaleSprayVelocity] using hscale q hq 1 (by norm_num)) hl p hpS
    (a/c) (b/c) ⟨by linarith [ha01.1],by linarith [ha01.2]⟩
    ⟨by linarith [hb01.1],by linarith [hb01.2]⟩
    (hSε (hscaleBall _ ha01)) (hSε (hscaleBall _ hb01))
    (hshift p hpball _ ha01 _ hb01)
    (by simpa using hshift p hpball _ ha01 0 (by norm_num : (0:ℝ) ∈ Icc 0 1))
  have he : Exp (y,Log (y,x)) = x := (hr _ (hpair y x hye hxe)).2
  dsimp only at hshift'
  rw [hpa,hpb,he] at hshift'
  change (x,z) ∈ T ∧ Log (x,z) = (b/c-a/c) • (Ray (a/c,p)).2 ∧
    (x,y) ∈ T ∧ Log (x,y) = (-(a/c)) • (Ray (a/c,p)).2 at hshift'
  have hacpos : 0 < a/c := div_pos ha hc
  let t := ((b/c-a/c)/(-(a/c))) * ρ x y
  have hray : Log (x,z) = t • π x y := by
    rw [hshift'.2.1]
    dsimp only [t,π]
    rw [hshift'.2.2.2,smul_smul,smul_smul]
    congr 1
    field_simp; ring
  have hlogBall (u v : E) (hu : u ∈ closedBall x₀ δ) (hv : v ∈ closedBall x₀ δ)
      (hne : u ≠ v) : Log (u,v) ∈ closedBall (0:E) ε := by
    have hap := hpos u hu v hv hne
    have hsm := (hsmall v hv u hu v hv hap 1 (by norm_num)).1
    simp only [one_smul,max_self,smul_smul,mul_inv_cancel₀ hap.ne',one_smul] at hsm
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hsm
    exact mem_closedBall.mpr hsm.2
  have hlogyx' := hlogBall y x' hy hx' hyx'
  have hlogxx' := hlogBall x x' hx hx' hxx'
  have hbu' : b • π y x' = Log (y,x') := by
    dsimp only [π]
    rw [smul_smul,show b * (ρ y x')⁻¹ = 1 by exact mul_inv_cancel₀ hb.ne',one_smul]
  have hbu : b • π y x ∈ closedBall (0:E) ε := by
    have h := hscaleBall _ hb01
    rw [hpb,mem_closedBall,Prod.dist_eq,max_le_iff] at h
    exact mem_closedBall.mpr h.2
  have hbR : b ≤ M*ε := (hcmp y hye _).2.trans
    (mul_le_mul_of_nonneg_left (by simpa using hlogyx') hM.le)
  have hzero' := hzero x (hSε (hpairs x 0 hxe (mem_closedBall_self hε.le)))
  have hEx := hLipE x hxe (Log (x,x')) hlogxx' 0 (mem_closedBall_self hε.le)
  rw [dist_zero_right] at hEx
  have hEy := hLipE y hye (b • π y x) hbu (Log (y,x')) hlogyx'
  rw [← hbu',dist_eq_norm (b • π y x)] at hEy
  have hlog := hLipL x hxe x' hx'e z hzBall
  rw [dist_eq_norm (Log (x,x'))] at hlog
  exact smoothPatch_twoPoint_metric_expLog G x x' y Exp Log
    (hp x (hWε hxe)) (hsym x (hWε hxe)) m M hm hM.le (fun v => (hcmp x hxe v).1)
    (fun v => (hcmp x hxe v).2) r A B A (M*ε) t
    (dist_pos.mpr hxx') hr' hA.le hB.le hA ha hb hbR hd
    (hr _ (hpair y x' hye hx'e)).2 hzero' (hr _ (hpair x x' hxe hx'e)).2 hEx
    hdir hEy hlog hray

end Falconer
