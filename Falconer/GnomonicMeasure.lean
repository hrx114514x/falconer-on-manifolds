import Falconer.ConeDensity
import Falconer.GnomonicJets
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory Metric
open scoped ENNReal Pointwise InnerProductSpace

namespace Falconer
set_option linter.unusedSectionVars false

variable {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- The positive pole coordinate recovers the scale of the normalized vector. -/
theorem inner_gnomonicChart_pole (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) (z : E) :
    ⟪e, gnomonicChart e T z⟫_ℝ = (Real.sqrt (1 + ‖z‖^2))⁻¹ := by
  rw [gnomonicChart, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    he, horth]
  ring

theorem gnomonicChart_injective (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) :
    Function.Injective (gnomonicChart e T) := by
  intro x y heq
  have hp := congrArg (fun w : V => ⟪e,w⟫_ℝ) heq
  dsimp only at hp
  rw [inner_gnomonicChart_pole e T he horth, inner_gnomonicChart_pole e T he horth] at hp
  have hs : (Real.sqrt (1 + ‖y‖^2))⁻¹ ≠ 0 := by positivity
  apply T.injective
  apply add_left_cancel (a := e)
  apply (smul_right_injective V hs)
  simpa only [gnomonicChart, hp] using heq

/-- The unnormalized angular measure in an orthogonal axial chart. Its
coordinate density is the inverse gnomonic length to the ambient dimension. -/
theorem toSphere_gnomonic_image_of_axial_transport
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure V)
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (hvol : Measure.map L (volume.prod μ) = ν)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    {A : Set E} (hA : MeasurableSet A) :
    ν.toSphere ((fun z => (⟨gnomonicChart e T z,
      mem_sphere.mpr (by simpa using norm_gnomonicChart e T he horth z)⟩ :
      sphere (0 : V) 1)) '' A) =
      ∫⁻ z in A, ENNReal.ofReal
        (((Real.sqrt (1+‖z‖^2))⁻¹) ^ Module.finrank ℝ V) ∂μ := by
  let n := Module.finrank ℝ E
  let h (z : E) := (Real.sqrt (1+‖z‖^2))⁻¹
  have hp (z : E) : 0 < Real.sqrt (1+‖z‖^2) := by positivity
  have hh : Measurable h := (measurable_const.add (continuous_norm.measurable.pow_const 2)).sqrt.inv
  have hh₀ (z : E) : 0 ≤ h z := inv_nonneg.mpr (hp z).le
  have hsmul (t : ℝ) (z : E) : L (t, t • z) = t • (e + T z) := by rw [hL,map_smul,smul_add]
  have ha : Ioo (0:ℝ) 1 • gnomonicChart e T '' A = L '' axialCone A h := by
    ext x
    constructor
    · rintro ⟨r,hr,u,⟨z,hz,rfl⟩,rfl⟩
      let t := r * h z
      have ht : 0 < t := mul_pos hr.1 (inv_pos.mpr (hp z))
      have ht' : t < h z := mul_lt_of_lt_one_left (inv_pos.mpr (hp z)) hr.2
      have heq : t⁻¹ • (t • z) = z := by rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
      refine ⟨(t,t • z), ⟨ht,?_,?_⟩, ?_⟩
      · change t⁻¹ • (t • z) ∈ A
        rw [heq]; exact hz
      · change t < h (t⁻¹ • (t • z))
        rw [heq]; exact ht'
      · change L (t,t • z) = r • (h z • (e + T z))
        rw [hsmul,smul_smul]
    · rintro ⟨⟨t,y⟩,⟨ht,hA',ht'⟩,rfl⟩
      let z := t⁻¹ • y
      let s := Real.sqrt (1+‖z‖^2)
      have hs : 0 < s := hp z
      have hr : t * s ∈ Ioo (0:ℝ) 1 :=
        ⟨mul_pos ht hs, (lt_div_iff₀ hs).mp (by simpa [one_div] using ht')⟩
      refine ⟨t*s,hr,gnomonicChart e T z,⟨z,hA',rfl⟩,?_⟩
      have hy : t • z = y := by dsimp [z]; rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
      have hts : t * s * s⁻¹ = t := by rw [mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
      change (t*s) • (s⁻¹ • (e + T z)) = L (t,y)
      rw [smul_smul,hts, ← hsmul,hy]
  have hmeas : MeasurableSet (axialCone A h) := measurableSet_axialCone hA hh
  have hLE : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hmeasure : ν (L '' axialCone A h) = (volume.prod μ) (axialCone A h) := by
    rw [← hvol, hLE.map_apply, Set.preimage_image_eq _ L.injective]
  let γ (z : E) : sphere (0 : V) 1 :=
    ⟨gnomonicChart e T z, mem_sphere.mpr (by simpa using norm_gnomonicChart e T he horth z)⟩
  have hγc : Continuous γ := (gnomonicChart_contDiff e T).continuous.subtype_mk _
  have hγi : Function.Injective γ := fun x y hxy =>
    gnomonicChart_injective e T he horth (congrArg Subtype.val hxy)
  have hS : MeasurableSet (γ '' A) := hγc.measurableEmbedding hγi |>.measurableSet_image.mpr hA
  change ν.toSphere (γ '' A) = _
  rw [ν.toSphere_apply' hS, Set.image_image]
  change (Module.finrank ℝ V : ℝ≥0∞) * ν (Ioo (0:ℝ) 1 • gnomonicChart e T '' A) = _
  rw [ha,hmeasure,prod_measure_axialCone μ hA hh hh₀, hdim]
  change (↑(n+1) : ℝ≥0∞) * (∫⁻ z in A, ENNReal.ofReal (h z^(n+1)/(n+1)) ∂μ) = ∫⁻ z in A, ENNReal.ofReal (h z^(n+1)) ∂μ
  rw [← lintegral_const_mul _ ((hh.pow_const _).div_const _).ennreal_ofReal]
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hn : (0:ℝ) < n+1 := by positivity
  field_simp


/-- Orthogonal axial coordinates transport product Lebesgue volume to
ambient Lebesgue volume, with no unspecified normalization constant. -/
theorem map_volume_prod_axial (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z) :
    Measure.map L (volume.prod (volume : Measure E)) = volume := by
  classical
  let a := Basis.singleton Unit ℝ
  let b := stdOrthonormalBasis ℝ E
  let B := a.prod b.toBasis
  let B' := B.map L.toLinearEquiv
  have ha : Orthonormal ℝ a := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i; cases j
    simp [a, Basis.singleton_apply]
  have hleft (i : Unit) : B' (Sum.inl i) = e := by
    change L (B (Sum.inl i)) = e
    have hi : B (Sum.inl i) = (1,0) := by
      ext <;> simp [B, a, Basis.singleton_apply]
    rw [hi,hL]; simp
  have hright (i : Fin (Module.finrank ℝ E)) : B' (Sum.inr i) = T (b i) := by
    change L (B (Sum.inr i)) = T (b i)
    have hi : B (Sum.inr i) = (0,b i) := by ext <;> simp [B]
    rw [hi,hL]; simp
  have hB' : Orthonormal ℝ B' := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        cases i; cases j
        simp [hleft, real_inner_self_eq_norm_sq, he]
      | inr j => simp [hleft, hright, horth]
    | inr i =>
      cases j with
      | inl j => rw [hleft,hright,real_inner_comm]; simpa using horth (b i)
      | inr j => simpa [hright, T.inner_map_map] using (orthonormal_iff_ite.mp b.orthonormal i j)
  have ha' : a.addHaar = (volume : Measure ℝ) :=
    by simpa using (a.toOrthonormalBasis ha).addHaar_eq_volume
  have hB : B.addHaar = volume.prod (volume : Measure E) := by
    change (a.prod b.toBasis).addHaar = _
    rw [Basis.prod_addHaar, ha', b.addHaar_eq_volume]
  rw [← hB, Basis.map_addHaar]
  simpa [B'] using (B'.toOrthonormalBasis hB').addHaar_eq_volume


/-- The gnomonic chart viewed as a map into the unit sphere. -/
noncomputable def gnomonicSphereChart (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) (z : E) : sphere (0 : V) 1 :=
  ⟨gnomonicChart e T z, mem_sphere.mpr (by simpa using norm_gnomonicChart e T he horth z)⟩

theorem measurableEmbedding_gnomonicSphereChart (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) :
    MeasurableEmbedding (gnomonicSphereChart e T he horth) :=
  ((gnomonicChart_contDiff e T).continuous.subtype_mk _).measurableEmbedding fun _ _ hxy =>
    gnomonicChart_injective e T he horth (congrArg Subtype.val hxy)

/-- Exact pullback measure in gnomonic coordinates. It includes the factor
from radial normalization in Mathlib's angular measure. -/
theorem comap_toSphere_gnomonicSphereChart
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z) :
    (volume : Measure V).toSphere.comap (gnomonicSphereChart e T he horth) =
      (volume : Measure E).withDensity (fun z => ENNReal.ofReal
        (((Real.sqrt (1+‖z‖^2))⁻¹) ^ Module.finrank ℝ V)) := by
  ext A hA
  rw [(measurableEmbedding_gnomonicSphereChart e T he horth).comap_apply,
    withDensity_apply _ hA]
  have hd : Module.finrank ℝ V = Module.finrank ℝ E + 1 := by
    rw [← L.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self, Nat.add_comm]
  exact toSphere_gnomonic_image_of_axial_transport volume volume e T he horth L hL
    (map_volume_prod_axial e T he horth L hL) hd hA


/-- Complex angular amplitudes can be integrated in the same coordinates
and with the same density used by the one-coordinate phase estimates. -/
theorem integral_gnomonicSphereChart_image
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    {A : Set E} (hA : MeasurableSet A) (f : sphere (0 : V) 1 → ℂ) :
    ∫ ω in (gnomonicSphereChart e T he horth) '' A, f ω ∂(volume : Measure V).toSphere =
      ∫ z in A, ((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ V) •
        f (gnomonicSphereChart e T he horth z) ∂volume := by
  let γ := gnomonicSphereChart e T he horth
  let ν := (volume : Measure V).toSphere
  let w (z : E) := ((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ V)
  have hγ := measurableEmbedding_gnomonicSphereChart e T he horth
  have hS : MeasurableSet (γ '' A) := hγ.measurableSet_image.mpr hA
  have hrestrict : (ν.restrict (range γ)).restrict (γ '' A) = ν.restrict (γ '' A) := by
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr (image_subset_range _ _)]
  change ∫ ω in γ '' A, f ω ∂ν = ∫ z in A, w z • f (γ z) ∂volume
  calc
    _ = ∫ ω in γ '' A, f ω ∂(ν.comap γ).map γ := by rw [hγ.map_comap, hrestrict]
    _ = ∫ z in A, f (γ z) ∂ν.comap γ := by
      rw [hγ.setIntegral_map, preimage_image_eq _ hγ.injective]
    _ = _ := by
      rw [show ν.comap γ = volume.withDensity (fun z => ENNReal.ofReal (w z)) from
        comap_toSphere_gnomonicSphereChart e T he horth L hL]
      have hm : Measurable w :=
        (((measurable_const.add (continuous_norm.measurable.pow_const 2)).sqrt).inv).pow_const _
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        hm.ennreal_ofReal.aemeasurable (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hA]
      apply setIntegral_congr_fun hA
      intro z _
      dsimp only
      rw [ENNReal.toReal_ofReal (show 0 ≤ w z by dsimp [w]; positivity)]


open scoped ContDiff

/-- The angular density is smooth and has bounded finite jets on fixed
coordinate balls, independently of the selected orthogonal axial frame. -/
theorem gnomonic_density_jet_bound (d n : ℕ) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ z : E, ‖z‖ ≤ R →
      ‖iteratedFDeriv ℝ n (fun x : E => (Real.sqrt (1+‖x‖^2))⁻¹ ^ d) z‖ ≤ C := by
  have hq : ContDiff ℝ ∞ (fun x : E => 1+‖x‖^2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hs := hq.sqrt (fun x => by positivity)
  have hd : ContDiff ℝ ∞ (fun x : E => (Real.sqrt (1+‖x‖^2))⁻¹ ^ d) :=
    (hs.inv (fun x => (Real.sqrt_pos.2 (by positivity)).ne')).pow d
  let g (x : E) := ‖iteratedFDeriv ℝ n (fun w : E => (Real.sqrt (1+‖w‖^2))⁻¹ ^ d) x‖
  have hc : Continuous g :=
    (hd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hc.continuousOn
  exact ⟨max M 0,le_max_right _ _,fun z hz =>
    (hM (mem_image_of_mem g (by simpa using hz))).trans (le_max_left _ _)⟩


/-- A unit normal and an orthogonal isometry of codimension one supply
the axial linear equivalence required by the density formula. -/
theorem exists_axialCoordinates (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (horth : ∀ z, ⟪e,T z⟫_ℝ = 0) (hd : Module.finrank ℝ V = Module.finrank ℝ E + 1) :
    ∃ L : (ℝ × E) ≃L[ℝ] V, ∀ t z, L (t,z) = t • e + T z := by
  let S : ℝ →ₗ[ℝ] V := ((ContinuousLinearMap.id ℝ ℝ).smulRight e).toLinearMap
  let F := S.coprod T.toLinearMap
  have hF (t : ℝ) (z : E) : F (t,z) = t • e + T z := rfl
  have hinj : Function.Injective F := by
    rintro ⟨t,z⟩ ⟨t',z'⟩ h
    rw [hF,hF] at h
    have hproj (r : ℝ) (y : E) : ⟪e,r • e + T y⟫_ℝ = r := by
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,horth]
      ring
    have ht : t = t' := by
      have hp := congrArg (fun x : V => ⟪e,x⟫_ℝ) h
      dsimp only at hp
      rwa [hproj,hproj] at hp
    subst t'
    exact Prod.ext rfl (T.injective (add_left_cancel h))
  have hdim : Module.finrank ℝ (ℝ × E) = Module.finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self,hd,Nat.add_comm]
  let L := (LinearMap.linearEquivOfInjective F hinj hdim).toContinuousLinearEquiv
  exact ⟨L,hF⟩


/-- The chart covers the entire open hemisphere, not just a local
neighborhood of the pole. -/
theorem range_gnomonicSphereChart (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z) :
    range (gnomonicSphereChart e T he horth) =
      {u : sphere (0 : V) 1 | 0 < ⟪e,(u : V)⟫_ℝ} := by
  ext u
  constructor
  · rintro ⟨z,rfl⟩
    change 0 < ⟪e,gnomonicChart e T z⟫_ℝ
    rw [inner_gnomonicChart_pole e T he horth]
    positivity
  · intro hu
    obtain ⟨⟨t,y⟩,hy⟩ := L.surjective (u : V)
    rw [hL] at hy
    have hproj : ⟪e,t • e + T y⟫_ℝ = t := by
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,horth]
      ring
    have ht : 0 < t := by
      rw [hy] at hproj
      exact hproj ▸ hu
    let z := t⁻¹ • y
    have htz : t • z = y := by dsimp [z]; rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    have hu' : t • (e + T z) = (u : V) := by rw [smul_add,← map_smul,htz,hy]
    have hlen : ‖e + T z‖ = Real.sqrt (1+‖z‖^2) := by
      have hs : ‖e+T z‖^2 = 1+‖z‖^2 := by
        rw [norm_add_sq_real,he,horth,T.norm_map]
        ring
      rw [← hs, Real.sqrt_sq (norm_nonneg _)]
    have hnorm := congrArg (fun x : V => ‖x‖) hu'
    dsimp only at hnorm
    have hw : ‖(u : V)‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp u.property
    rw [norm_smul,Real.norm_of_nonneg ht.le,hlen,hw] at hnorm
    have hscale : t = (Real.sqrt (1+‖z‖^2))⁻¹ := by
      have hs : 0 < Real.sqrt (1+‖z‖^2) := by positivity
      exact (eq_div_iff hs.ne').mpr hnorm |>.trans (one_div _)
    refine ⟨z,Subtype.ext ?_⟩
    change gnomonicChart e T z = _
    simpa only [gnomonicChart, ← hscale] using hu'

end Falconer
