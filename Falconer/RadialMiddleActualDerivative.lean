import Falconer.RadialEuclideanTwoCap
import Falconer.SmoothPatchDirectionKernel
import Falconer.PlateActualTransverse
import Falconer.PlateReverseRay
import Falconer.RadialMiddleTaylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Exact derivative kernel of the Euclidean-normalized actual Log and
uniform transverse singular-value control on a compact separated
collar. Compactness is applied to a fixed unit sphere with a continuous
orthogonality penalty, so no choice of an orthogonal frame is needed. -/
namespace Falconer
noncomputable section
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]

theorem radialLogDirection_smooth (Log : E × E → E) {T : Set (E × E)}
    (hL : ContDiffOn ℝ ∞ Log T) (hn : ∀ p ∈ T, Log p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => radialLogDirection Log p.1 p.2) T := by
  have hnorm := hL.norm ℝ hn
  exact (hnorm.inv (fun p hp => norm_ne_zero_iff.mpr (hn p hp))).smul hL

/-- The squared norm derivative proves that the Euclidean radius
differential has the actual radial value on a terminal vector. -/
theorem radialLog_euclid_radius_radial {Log : E → E} {y w : E}
    {D : E →L[ℝ] E} (hLog : HasFDerivAt Log D y) (hn : Log y ≠ 0)
    (hrad : D w = Log y) :
    fderiv ℝ (fun z => ‖Log z‖) y w = ‖Log y‖ := by
  let ρ := fun z => ‖Log z‖
  have hρ : DifferentiableAt ℝ ρ y := hLog.differentiableAt.norm ℝ hn
  have hsq : HasFDerivAt (fun z => ρ z * ρ z)
      (2 • (innerSL ℝ (Log y)).comp D) y := by
    simpa [ρ,pow_two] using hLog.norm_sq
  have he := (hρ.hasFDerivAt.mul hρ.hasFDerivAt).unique hsq
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L w) he
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,ρ,hrad,innerSL_apply,
    real_inner_self_eq_norm_sq] at hh
  change ‖Log y‖ * fderiv ℝ (fun z => ‖Log z‖) y w +
    ‖Log y‖ * fderiv ℝ (fun z => ‖Log z‖) y w = _ at hh
  rw [two_smul] at hh
  have hpos := norm_pos_iff.mpr hn
  have hmul : ‖Log y‖*(fderiv ℝ (fun z => ‖Log z‖) y w - ‖Log y‖) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos.ne')

/-- Exact Euclidean-normalized direction kernel, from true differentiated
inverse, actual terminal radial identity, not hypothesized rank. -/
theorem radialLog_euclid_kernel
    (Exp Log : E × E → E) {S T : Set (E × E)}
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (x y w : E) (hxy : (x,y) ∈ T) (hn : Log (x,y) ≠ 0)
    (hrad : fderiv ℝ (fun z => Log (x,z)) y w = Log (x,y)) :
    LinearMap.ker (fderiv ℝ (radialLogDirection Log x) y).toLinearMap = ℝ ∙ w := by
  let L := fun z => Log (x,z)
  let F := fun z => Exp (x,z)
  have hp : ContDiff ℝ ∞ (fun z : E => (x,z)) := contDiff_const.prodMk contDiff_id
  have hLd : DifferentiableAt ℝ L y :=
    ((hLog.contDiffAt (hT.mem_nhds hxy)).comp y hp.contDiffAt).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F (L y) :=
    ((hExp.contDiffAt (hS.mem_nhds (hr _ hxy).1)).comp (L y) hp.contDiffAt).differentiableAt (by simp)
  have hloc : ∀ᶠ z in 𝓝 y, F (L z) = z := by
    have hh : ∀ᶠ z in 𝓝 y, (x,z) ∈ T := hp.continuous.continuousAt (hT.mem_nhds hxy)
    filter_upwards [hh] with z hz
    exact (hr _ hz).2
  have hd := (hFd.hasFDerivAt.comp y hLd.hasFDerivAt).congr_of_eventuallyEq
    (hloc.mono (fun z hz => hz.symm) : (fun z : E => z) =ᶠ[𝓝 y] F ∘ L)
  have he := hd.unique (hasFDerivAt_id y)
  have hi : Function.Injective (fderiv ℝ L y) := by
    intro u v huv
    have hu := congrArg (fun A : E →L[ℝ] E => A u) he
    have hv := congrArg (fun A : E →L[ℝ] E => A v) he
    change fderiv ℝ F (L y) (fderiv ℝ L y u) = u at hu
    change fderiv ℝ F (L y) (fderiv ℝ L y v) = v at hv
    rw [huv] at hu
    exact hu.symm.trans hv
  have hρ := hLd.norm ℝ hn
  exact smoothPatch_direction_kernel hLd.hasFDerivAt hρ.hasFDerivAt
    (norm_ne_zero_iff.mpr hn) hi hrad (radialLog_euclid_radius_radial hLd.hasFDerivAt hn hrad)

/-- The actual reverse normalized vector spans exactly the same kernel
as the terminal velocity. The radial equation is supplied by shared
Exp/Log/Ray reversal. -/
theorem radialLog_reverse_kernel
    (Exp Log : E × E → E) {S T : Set (E × E)}
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (x y w : E) (hxy : (x,y) ∈ T) (hn : Log (x,y) ≠ 0)
    (hn' : Log (y,x) ≠ 0) (hrev : Log (y,x) = -w)
    (hrad : fderiv ℝ (fun z => Log (x,z)) y w = Log (x,y)) :
    LinearMap.ker (fderiv ℝ (radialLogDirection Log x) y).toLinearMap =
      ℝ ∙ radialLogDirection Log y x := by
  rw [radialLog_euclid_kernel Exp Log hS hT hExp hLog hr x y w hxy hn hrad]
  unfold radialLogDirection
  rw [hrev,norm_neg,smul_neg,← neg_smul]
  have hw : w ≠ 0 := by intro h; simp [h,hrev] at hn'
  exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw)))) w).symm

/-- Compact uniform transverse lower bound. A continuous penalty
||D v||+|<e,v>| cannot vanish on the full compact unit sphere. -/
theorem radial_uniform_transverse {P : Type*} [TopologicalSpace P]
    {K : Set P} (hK : IsCompact K)
    (D : P → E →L[ℝ] E) (e : P → E)
    (hD : ContinuousOn D K) (he : ContinuousOn e K)
    (hunit : ∀ p ∈ K, ‖e p‖ = 1)
    (hker : ∀ p ∈ K, LinearMap.ker (D p).toLinearMap = ℝ ∙ e p) :
    ∃ k > (0:ℝ), ∀ p ∈ K, ∀ v : E, ⟪e p,v⟫_ℝ = 0 → k*‖v‖ ≤ ‖D p v‖ := by
  let A := K ×ˢ sphere (0:E) 1
  let f := fun pv : P × E => ‖D pv.1 pv.2‖+|⟪e pv.1,pv.2⟫_ℝ|
  have hAc : IsCompact A := hK.prod (isCompact_sphere _ _)
  have hf : ContinuousOn f A :=
    (((hD.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
      continuous_snd.continuousOn).norm).add
      (((he.comp continuous_fst.continuousOn (fun _ h => h.1)).inner
        continuous_snd.continuousOn).abs)
  have hpos : ∀ pv ∈ A, 0 < f pv := by
    intro ⟨p,v⟩ hpv
    have hv : ‖v‖ = 1 := by simpa [mem_sphere,dist_zero_right] using hpv.2
    by_contra! h
    change ‖D p v‖+|⟪e p,v⟫_ℝ| ≤ 0 at h
    have hz : D p v = 0 := norm_le_zero_iff.mp (by linarith [abs_nonneg ⟪e p,v⟫_ℝ])
    have hi : ⟪e p,v⟫_ℝ = 0 := abs_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (D p v)]) (abs_nonneg _))
    have hmem : v ∈ LinearMap.ker (D p).toLinearMap := hz
    rw [hker p hpv.1] at hmem
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hmem
    rw [← ha,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit p hpv.1] at hi
    have ha0 : a = 0 := by simpa using hi
    rw [← ha,ha0,zero_smul,norm_zero] at hv
    norm_num at hv
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨pv,hpv,hmin⟩ := hAc.exists_isMinOn hne hf
    refine ⟨f pv,hpos pv hpv,?_⟩
    intro p hp v hv
    by_cases hz : v = 0
    · simp [hz]
    have hvp := norm_pos_iff.mpr hz
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [show u = radialEuclidNorm v from rfl]; unfold radialEuclidNorm
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),inv_mul_cancel₀ hvp.ne']
    have hu' : (p,u) ∈ A := ⟨hp,by simpa [mem_sphere,dist_zero_right] using hu⟩
    have hh := hmin hu'
    change f pv ≤ ‖D p u‖+|⟪e p,u⟫_ℝ| at hh
    have hz' : ⟪e p,u⟫_ℝ = 0 := by simp [u,real_inner_smul_right,hv]
    rw [hz',abs_zero,add_zero,show u=‖v‖⁻¹ • v from rfl,map_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),← div_eq_inv_mul] at hh
    exact (le_div_iff₀ hvp).mp hh
  · refine ⟨1,by norm_num,?_⟩
    intro p hp v hv
    by_cases hz : v = 0
    · simp [hz]
    have hpos := norm_pos_iff.mpr hz
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
    exact False.elim (hne ⟨(p,‖v‖⁻¹ • v),hp,by simpa [mem_sphere,dist_zero_right] using hu⟩)

end
end Falconer
