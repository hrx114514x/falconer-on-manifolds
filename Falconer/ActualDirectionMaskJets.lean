import Falconer.FixedDirectionCover
import Falconer.SphericalDirectionMask
import Falconer.LocalMaskIntegralJets
import Falconer.CapDenominatorJets
import Falconer.SphereCapMassComparison

/-! Fixed-normalizer smoothing jets on the actual sphere. The derivative
is taken in an ambient extension of the selected kernel; on the sphere
the normalizer is constant under rotations, so this is the relevant
extension rather than differentiating a moving normalization. -/
open Set Metric MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def fixedRadialDirectionKernel (z : V) : ℝ :=
  halfCapBump (0:ℝ) (by norm_num : 0 < (1:ℝ)) (‖z‖^2)

theorem fixedRadialDirectionKernel_smooth :
    ContDiff ℝ ∞ (fixedRadialDirectionKernel : V → ℝ) :=
  (halfCapBump (0:ℝ) (by norm_num : 0 < (1:ℝ))).contDiff.comp (contDiff_norm_sq ℝ)

theorem fixedRadialDirectionKernel_support :
    HasCompactSupport (fixedRadialDirectionKernel : V → ℝ) := by
  apply isCompact_closedBall (0:V) 1 |>.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra! hn
  have h : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hn
  apply hx
  apply (halfCapBump (0:ℝ) (by norm_num : 0 < (1:ℝ))).zero_of_le_dist
  change (1:ℝ) ≤ dist (‖x‖^2 : ℝ) 0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem directionKernel_rescale {r : ℝ} (hr : 0 < r) (y : V) :
    (fun p : V => directionKernel hr p y) =
      fun p => fixedRadialDirectionKernel (r⁻¹ • (p-y)) := by
  funext p
  unfold directionKernel fixedRadialDirectionKernel
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),mul_pow]
  change (someContDiffBumpBase ℝ).toFun (r^2/(r^2/2))
      ((r^2/2)⁻¹ • (‖p-y‖^2-0)) =
    (someContDiffBumpBase ℝ).toFun (1/(1/2))
      ((1/2)⁻¹ • ((r⁻¹)^2*‖p-y‖^2-0))
  rw [show r^2/(r^2/2)=2 by field_simp,show (1:ℝ)/(1/2)=2 by norm_num]
  congr 1
  simp only [sub_zero,smul_eq_mul]
  field_simp

theorem directionKernel_local_jet {r : ℝ} (hr : 0 < r) (j : ℕ)
    (q y : V) (h : r < dist q y) :
    iteratedFDeriv ℝ j (fun p => directionKernel hr p y) q = 0 := by
  apply image_eq_zero_of_nmem_tsupport
  intro hm
  have hx := tsupport_iteratedFDeriv_subset (𝕜 := ℝ)
    (f := fun p => directionKernel hr p y) j hm
  have hs : tsupport (fun p => directionKernel hr p y) ⊆ closedBall y r := by
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    by_contra! hn
    exact hp (directionKernel_zero hr (le_of_lt (by simpa [mem_closedBall] using hn)))
  exact (not_le_of_gt h) (mem_closedBall.mp (hs hx))

theorem directionKernel_uniform_jets (j : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ r (hr : 0 < r) (q y : V),
      ‖iteratedFDeriv ℝ j (fun p => directionKernel hr p y) q‖ ≤ A * r⁻¹^j := by
  let F := fun z : V => iteratedFDeriv ℝ j fixedRadialDirectionKernel z
  have hc : Continuous (fun z => ‖F z‖) :=
    (fixedRadialDirectionKernel_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  have hk : IsCompact (tsupport F) := fixedRadialDirectionKernel_support.iteratedFDeriv j
  obtain ⟨M,hM⟩ := hk.bddAbove_image hc.continuousOn
  let A := max M 0
  have hA : 0 ≤ A := le_max_right _ _
  have hbound (z : V) : ‖F z‖ ≤ A := by
    by_cases hz : z ∈ tsupport F
    · exact (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_nmem_tsupport hz,norm_zero]; exact hA
  refine ⟨A,hA,fun r hr q y => ?_⟩
  let L := r⁻¹ • ContinuousLinearMap.id ℝ V
  let G (p : V) := fixedRadialDirectionKernel (-(r⁻¹ • y)+p)
  have hG : ContDiff ℝ j G := (fixedRadialDirectionKernel_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    (contDiff_const.add contDiff_id)
  have he : (fun p => directionKernel hr p y) = G ∘ L := by
    rw [directionKernel_rescale hr y]
    funext p
    simp [G,L,smul_sub,sub_eq_add_neg,add_comm]
  rw [he,L.iteratedFDeriv_comp_right hG q le_rfl]
  have hnormL : ‖L‖ ≤ r⁻¹ := by
    have h := ContinuousLinearMap.opNorm_smul_le (r⁻¹) (ContinuousLinearMap.id ℝ V)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at h
    have hId : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp)
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hId (inv_nonneg.mpr hr.le))
  have hGb : ‖iteratedFDeriv ℝ j G (L q)‖ ≤ A := by
    change ‖iteratedFDeriv ℝ j (fun z => fixedRadialDirectionKernel (-(r⁻¹ • y)+z)) (L q)‖ ≤ A
    rw [iteratedFDeriv_comp_add_left]
    exact hbound _
  calc
    _ ≤ ‖iteratedFDeriv ℝ j G (L q)‖ * ‖L‖^j :=
      by simpa using (iteratedFDeriv ℝ j G (L q)).norm_compContinuousLinearMap_le (fun _ => L)
    _ ≤ A*r⁻¹^j := by gcongr

/-- Any fixed finite angular sublaw supported on the unit sphere
has the local derivative bound, whose coefficient is the full cap
mass divided by the original normalizer. -/
theorem fixedDirectionMass_ambient_jet
    (j : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ (μ : Measure (DirectionSphere V)) [IsFiniteMeasure μ]
      (r : ℝ) (hr : 0 < r) (x : DirectionSphere V) (D : ℝ) (hD : 0 < D),
      ‖iteratedFDeriv ℝ j (fun q => D⁻¹ * directionMass μ hr q) (x:V)‖ ≤
        A * r⁻¹^j * (μ (closedBall x r)).toReal / D := by
  obtain ⟨A,hA,hjet⟩ := directionKernel_uniform_jets (V:=V) j
  refine ⟨A,hA,?_⟩
  intro μ _ r hr x D hD
  let ν := Measure.map ((↑) : DirectionSphere V → V) μ
  let K := sphere (0:V) 1
  let S := K ∩ closedBall (x:V) r
  have hm : Measurable ((↑) : DirectionSphere V → V) := measurable_subtype_coe
  have hν : ν.restrict K = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change (Measure.map ((↑) : DirectionSphere V → V) μ) (sphere (0:V) 1)ᶜ = 0
    rw [Measure.map_apply hm isClosed_sphere.measurableSet.compl]
    simp
  have he : (fun q => D⁻¹ * directionMass μ hr q) =
      (fun q => D⁻¹ • ∫ y in K, directionKernel hr q y ∂ν.restrict univ) := by
    funext q
    change D⁻¹ * (∫ y : DirectionSphere V, directionKernel hr q ↑y ∂μ) =
      D⁻¹ * ∫ y in K, directionKernel hr q y ∂ν.restrict univ
    rw [Measure.restrict_univ,hν]
    rw [integral_map hm.aemeasurable]
    exact ((directionKernel_smooth (E:=V) hr).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  rw [he]
  have hS : S ⊆ K := inter_subset_left
  have hzero : ∀ y ∈ K \ S, iteratedFDeriv ℝ j (fun p => directionKernel hr p y) (x:V) = 0 := by
    intro y hy
    apply directionKernel_local_jet hr j
    rw [dist_comm]
    exact lt_of_not_ge (fun hd => hy.2 ⟨hy.1,mem_closedBall.mpr hd⟩)
  have hmass : ν S = μ (closedBall x r) := by
    change (Measure.map ((↑) : DirectionSphere V → V) μ) S = _
    rw [Measure.map_apply hm (isClosed_sphere.measurableSet.inter isClosed_closedBall.measurableSet)]
    congr 1
    ext y
    simp [S,K,mem_closedBall,Subtype.dist_eq]
  have h := restrictedMask_deriv_local_norm_le (μ := ν) (U := univ)
    (f := directionKernel hr) (isCompact_sphere (0:V) 1) j
    (contDiff_infty.mp (directionKernel_smooth (E:=V) hr) j) (x:V) S hS
    (A*r⁻¹^j) D (by positivity) hD hzero (fun y _ => hjet r hr x y)
  rw [hmass] at h
  exact h


/-- By rotation invariance the denominator is exactly the same at
every angle. This globally smooth ambient extension agrees with the
mask at each sphere point. -/
def fixedVolumeDirectionMask
    (G : Set (DirectionSphere V)) {r : ℝ} (hr : 0 < r)
    (x₀ : DirectionSphere V) (q : V) : ℝ :=
  (directionMass ((volume : Measure V).toSphere) hr x₀)⁻¹ *
    directionSelectedMass ((volume : Measure V).toSphere) G hr q

theorem fixedVolumeDirectionMask_smooth (G : Set (DirectionSphere V))
    {r : ℝ} (hr : 0 < r) (x₀ : DirectionSphere V) :
    ContDiff ℝ ∞ (fixedVolumeDirectionMask G hr x₀) :=
  contDiff_const.mul (directionSelectedMass_smooth _ G hr)

theorem fixedVolumeDirectionMask_eq (G : Set (DirectionSphere V)) {r : ℝ}
    (hr : 0 < r) (x₀ x : DirectionSphere V) :
    fixedVolumeDirectionMask G hr x₀ x =
      sphericalDirectionMask ((volume : Measure V).toSphere) G hr x := by
  unfold fixedVolumeDirectionMask sphericalDirectionMask
  rw [directionMass_volume_const hr x₀ x, div_eq_mul_inv,mul_comm]

/-- Integrating derivative support before normalization removes the
angular dimension loss. The frame is an actual codimension-one
orthogonal chart; no assumptions on G or a choice of witness enter. -/
theorem fixedVolumeDirectionMask_jet_bound
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial V] (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (G : Set (DirectionSphere V)) (r : ℝ)
      (hr : 0 < r), r ≤ 1/2 → ∀ (x₀ x : DirectionSphere V)
      (T : E →ₗᵢ[ℝ] V) (ho : ∀ z, ⟪(x:V),T z⟫_ℝ = 0)
      (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • (x:V) + T z),
      ‖iteratedFDeriv ℝ j (fixedVolumeDirectionMask G hr x₀) (x:V)‖ ≤ C*r⁻¹^j := by
  obtain ⟨A,hA,hjet⟩ := fixedDirectionMass_ambient_jet (V:=V) j
  let B : ℝ := (2:ℝ)^Module.finrank ℝ V * 8^Module.finrank ℝ E
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro G r hr hr' x₀ x T ho L hL
  let μ := (volume : Measure V).toSphere
  let D := directionMass μ hr x₀
  have hD : 0 < D := directionMass_volume_pos hr x₀
  have hconst : D = directionMass μ hr x := directionMass_volume_const hr x₀ x
  have h := hjet (μ.restrict (directionNeighbourhood G (2*r))) r hr x D hD
  change ‖iteratedFDeriv ℝ j (fixedVolumeDirectionMask G hr x₀) (x:V)‖ ≤
    A * r⁻¹^j * ((μ.restrict (directionNeighbourhood G (2*r))) (closedBall x r)).toReal / D at h
  apply h.trans
  apply (div_le_iff₀ hD).mpr
  have hfin : μ (closedBall x r) ≠ ⊤ := measure_ne_top _ _
  have hrestr : ((μ.restrict (directionNeighbourhood G (2*r))) (closedBall x r)).toReal ≤
      (μ (closedBall x r)).toReal :=
    ENNReal.toReal_mono hfin (Measure.restrict_le_self _)
  have hcap := sphere_cap_ratio (x:V) T (mem_sphere_zero_iff_norm.mp x.property) ho L hL hr hr'
  change μ (closedBall x r) ≤ ENNReal.ofReal B * μ (closedBall x (r/2)) at hcap
  have hcapreal : (μ (closedBall x r)).toReal ≤ B * (μ (closedBall x (r/2))).toReal := by
    have hfin' : ENNReal.ofReal B * μ (closedBall x (r/2)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have h' := ENNReal.toReal_mono hfin' hcap
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at h'
  have hlow := directionMass_lower_cap μ hr x
  rw [← hconst] at hlow
  have htotal := hrestr.trans (hcapreal.trans (mul_le_mul_of_nonneg_left hlow hB))
  calc
    _ ≤ A*r⁻¹^j*(B*D) := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = A*B*r⁻¹^j*D := by ring



/-- The actual ambient extension has the uniform jet bound at every
sphere point; construct the required codimension-one frame rather
than leave it as a hypothesis. -/
theorem fixedVolumeDirectionMask_uniform_jets [Nontrivial V]
    (n : ℕ) [Fact (Module.finrank ℝ V = n+1)] (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (G : Set (DirectionSphere V)) (r : ℝ)
      (hr : 0 < r), r ≤ 1/2 → ∀ (x₀ x : DirectionSphere V),
      ‖iteratedFDeriv ℝ j (fixedVolumeDirectionMask G hr x₀) (x:V)‖ ≤ C*r⁻¹^j := by
  obtain ⟨C,hC,h⟩ := fixedVolumeDirectionMask_jet_bound (V:=V)
    (E:=EuclideanSpace ℝ (Fin n)) j
  refine ⟨C,hC,fun G r hr hr' x₀ x => ?_⟩
  have hx : ‖(x:V)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  obtain ⟨T,ho,_⟩ := exists_transverse_euclidean_frame n (x:V) hx
  have hd : Module.finrank ℝ V = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))+1 := by
    rw [Fact.out (p := Module.finrank ℝ V = n+1)]
    simp
  obtain ⟨L,hL⟩ := exists_axialCoordinates (x:V) T hx ho hd
  exact h G r hr hr' x₀ x T ho L hL



/-- All angular jets vanish outside the four-radius buffer, including
the boundary of the smaller support. This is a neighborhood argument
in the ambient extension, not differentiation of a discontinuous mask. -/
theorem fixedVolumeDirectionMask_jet_zero
    (G : Set (DirectionSphere V)) {r : ℝ} (hr : 0 < r)
    (x₀ x : DirectionSphere V) (hx : x ∉ directionNeighbourhood G (4*r))
    (j : ℕ) :
    iteratedFDeriv ℝ j (fixedVolumeDirectionMask G hr x₀) (x:V) = 0 := by
  have hzero (p : V) (hp : dist p (x:V) < r) :
      fixedVolumeDirectionMask G hr x₀ p = 0 := by
    unfold fixedVolumeDirectionMask directionSelectedMass
    have hI : (∫ y in directionNeighbourhood G (2*r),
      directionKernel hr p (y:V) ∂(volume : Measure V).toSphere) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      apply directionKernel_zero hr
      apply le_of_not_gt
      intro hpy
      obtain ⟨z,hz,hyz⟩ := mem_directionNeighbourhood_iff.mp hy
      apply hx
      refine mem_directionNeighbourhood_iff.mpr ⟨z,hz,?_⟩
      change dist (x:V) (z:V) < 4*r
      have hxp : dist (x:V) p < r := by rwa [dist_comm]
      have hxy := (dist_triangle (x:V) p (y:V)).trans_lt (add_lt_add hxp hpy)
      exact (dist_triangle (x:V) (y:V) (z:V)).trans_lt
        (by have h' : dist (y:V) (z:V) < 2*r := hyz; linarith)
    rw [hI,mul_zero]
  apply image_eq_zero_of_nmem_tsupport
  intro hj
  have hs := tsupport_iteratedFDeriv_subset (𝕜 := ℝ)
    (f := fixedVolumeDirectionMask G hr x₀) j hj
  obtain ⟨p,hp,hd⟩ := Metric.mem_closure_iff.mp hs r hr
  exact hp (hzero p (by rwa [dist_comm]))



/-- A mask and every derivative carry the next-level direction test.
The drift premise is the common width-inclusion lemma, applicable
both to parallel counts and to conditional projection pair masses. -/
theorem fixedVolumeDirectionMask_jet_support_good
    (G H : Set (DirectionSphere V)) {r : ℝ} (hr : 0 < r)
    (hbuffer : ∀ u v : DirectionSphere V, v ∈ G → dist u v < 4*r → u ∈ H)
    (x₀ x : DirectionSphere V) (j : ℕ)
    (hnz : iteratedFDeriv ℝ j (fixedVolumeDirectionMask G hr x₀) (x:V) ≠ 0) :
    x ∈ H := by
  have h : x ∈ directionNeighbourhood G (4*r) := by
    by_contra hc
    exact hnz (fixedVolumeDirectionMask_jet_zero G hr x₀ x hc j)
  obtain ⟨v,hv,hxv⟩ := mem_directionNeighbourhood_iff.mp h
  exact hbuffer x v hv hxv

theorem fixedVolumeDirectionMask_plateau [Nontrivial V]
    (G : Set (DirectionSphere V)) {r : ℝ} (hr : 0 < r)
    (x₀ x : DirectionSphere V) (hx : x ∈ G) :
    fixedVolumeDirectionMask G hr x₀ x = 1 := by
  rw [fixedVolumeDirectionMask_eq G hr x₀ x]
  exact sphericalDirectionMask_one _ hr hx (directionMass_volume_pos hr x)


end
end Falconer
