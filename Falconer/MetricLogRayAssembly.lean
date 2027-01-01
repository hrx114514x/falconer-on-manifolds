import Falconer.MetricLogCollar
import Falconer.MetricRayReverse
import Falconer.MetricLogRadial

/-! A separated subcollar of the actual coordinate exponential: source
scaling and endpoint reversal both stay inside the same joint inverse
chart. The reversed radial direction identity is exact. Intrinsic
length minimization and unit normalization are separate. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem metricLog_scale_ball (x : E) (r : ℝ) (p : E × E)
    (hp : p ∈ ball (x,(0:E)) r) (t : ℝ) (ht : |t| ≤ 1) :
    scaleSprayVelocity t p ∈ ball (x,(0:E)) r := by
  rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at hp ⊢
  refine ⟨hp.1,?_⟩
  change ‖t • p.2‖ < r
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hp.2

/-- A single actual smooth metric flow and inverse chart, with one
uniform source ball on which all signed scalings and the reversed
time-one endpoint belong to the chart. -/
theorem exists_metricLog_reversible_collar {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ S T T₀ : Set (E × E), IsOpen S ∧ IsOpen T ∧ IsOpen T₀ ∧
       (x₀,0) ∈ S ∧ (x₀,x₀) ∈ T₀ ∧ T₀ ⊆ T ∧
      ∃ Exp Log : E × E → E, ∃ Ray : ℝ × (E × E) → E × E,
        ContDiffOn ℝ ∞ Exp S ∧ ContDiffOn ℝ ∞ Log T ∧
        ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S) ∧
        (∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2) ∧
        (∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2) ∧
        (∀ z ∈ S, Ray (0,z) = z ∧
          ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
          HasDerivAt (fun s => (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s => (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) ∧
        ∀ p ∈ T₀,
          let z := (p.1,Log p)
          let w := (Ray (1,z)).2
          (Ray (1,z)).1 = p.2 ∧
          (∀ t : ℝ, |t| ≤ 1 → (p.1,(Ray (t,z)).1) ∈ T ∧
            Log (p.1,(Ray (t,z)).1) = t • Log p) ∧
          (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -w ∧
          fderiv ℝ (fun y : E => Log (p.1,y)) p.2 w = Log p ∧
          ∀ ρ : ℝ, fderiv ℝ (fun y : E => Log (p.1,y)) p.2 ((-ρ⁻¹) • w) =
            (-ρ⁻¹) • Log p := by
  obtain ⟨W,W',hW,hW',hW'0,hsub,Exp,Ray,hExp,hRay,hjet,hflow,hrev⟩ :=
    exists_metricLocalExp_reversible hU hG hp hx
  have hW0 := hsub hW'0
  obtain ⟨S,T,hS,hT,hS0,hT0,hSW,Log,hL,hr,hl⟩ :=
    metricEndpoint_inverse_collar Exp W hW hExp hjet x₀ hW0
  have hF : ∀ p ∈ W, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t :=
    fun p h => ⟨(hflow p h).1,(hflow p h).2.2⟩
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by norm_num
  have hstat := metricRay_zero_velocity hU hG hp Ray W hF x₀ hW0 h1
  have hc : ContinuousOn (fun p => Ray (1,p)) S :=
    hRay.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p h => ⟨h1,hSW h⟩)
  obtain ⟨V,hV,hV0,hVS,hrevS⟩ := metricRay_reverse_open_collar Ray hS x₀ hS0 hc hstat
  obtain ⟨r,hrpos,hrsub⟩ := Metric.isOpen_iff.mp (hV.inter hW') (x₀,0) ⟨hV0,hW'0⟩
  let T₀ : Set (E × E) := T ∩ (fun p => (p.1,Log p)) ⁻¹' ball (x₀,0) r
  have hT₀ : IsOpen T₀ :=
    (continuous_fst.continuousOn.prodMk hL.continuousOn).isOpen_inter_preimage hT isOpen_ball
  have hLog0 : Log (x₀,x₀) = 0 := by
    simpa [(hjet x₀ hW0).1] using (hl (x₀,0) hS0).2
  have hT₀0 : (x₀,x₀) ∈ T₀ := by
    refine ⟨hT0,?_⟩
    change (x₀,Log (x₀,x₀)) ∈ ball (x₀,0) r
    rw [hLog0]
    exact mem_ball_self hrpos
  refine ⟨S,T,T₀,hS,hT,hT₀,hS0,hT₀0,inter_subset_left,Exp,Log,Ray,
    hExp.mono hSW,hL,hRay.mono (fun p h => ⟨h.1,hSW h.2⟩),hr,hl,
    fun p h => hF p (hSW h),?_⟩
  intro p hp'
  dsimp only
  let z := (p.1,Log p)
  have hzball : z ∈ ball (x₀,0) r := hp'.2
  have hzV := (hrsub hzball).1
  have hzS := hVS hzV
  have hzW := hSW hzS
  have hscaled (t : ℝ) (ht : |t| ≤ 1) :
      scaleSprayVelocity t z ∈ S :=
    hVS (hrsub (metricLog_scale_ball x₀ r z hzball t ht)).1
  have hend : (Ray (1,z)).1 = p.2 := by
    have he := ((hflow z hzW).2.1 1 (by norm_num)).2
    simpa [z,scaleSprayVelocity,(hr p hp'.1).2] using he
  have hscaledLog (t : ℝ) (ht : |t| ≤ 1) :
      (p.1,(Ray (t,z)).1) ∈ T ∧ Log (p.1,(Ray (t,z)).1) = t • Log p := by
    have he := ((hflow z hzW).2.1 t ht).2
    have hi := hl (scaleSprayVelocity t z) (hscaled t ht)
    simpa [scaleSprayVelocity,z,he] using hi
  have hrevMem : scaleSprayVelocity (-1) (Ray (1,z)) ∈ S := hrevS z hzV
  have hrevExp := (hrev z (hrsub hzball).2).2.2
  have hrevLog := hl _ hrevMem
  have hre : (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -(Ray (1,z)).2 := by
    rw [hrevExp] at hrevLog
    simpa [scaleSprayVelocity,z,hend] using hrevLog
  have hγ := ((hflow z hzW).2.2 1 h1).2.1
  have hpin : ContDiffAt ℝ ∞ (fun y : E => (p.1,y)) p.2 :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hdiff : DifferentiableAt ℝ (fun y : E => Log (p.1,y)) p.2 :=
    (((hL p hp'.1).contDiffAt (hT.mem_nhds hp'.1)).comp p.2 hpin).differentiableAt (by simp)
  have hD : HasFDerivAt (fun y : E => Log (p.1,y))
      (fderiv ℝ (fun y : E => Log (p.1,y)) p.2) (Ray (1,z)).1 := hend ▸ hdiff.hasFDerivAt
  have hrad := metricLog_radial_derivative (fun t => (Ray (t,z)).1)
    (fun y : E => Log (p.1,y)) _ (Log p) (Ray (1,z)).2 hγ hD
    (fun t ht => (hscaledLog t (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)).2)
  exact ⟨hend,hscaledLog,hre.1,hre.2,hrad,fun ρ => by rw [map_smul,hrad]⟩

end
end Falconer
