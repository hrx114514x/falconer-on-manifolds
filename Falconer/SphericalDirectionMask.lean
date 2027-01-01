import Falconer.SmoothCaps
import Falconer.CompactParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth direction masks from a fixed open neighbourhood of an arbitrary
good set. No measurability or closedness of the good set is required. -/
open Set Metric MeasureTheory Function Filter
open scoped ContDiff Topology Pointwise
namespace Falconer
noncomputable section

variable {X : Type*} [MetricSpace X]

def directionNeighbourhood (G : Set X) (r : ℝ) : Set X :=
  ⋃ x ∈ G, ball x r

theorem isOpen_directionNeighbourhood (G : Set X) (r : ℝ) :
    IsOpen (directionNeighbourhood G r) := by
  unfold directionNeighbourhood
  exact isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_ball

theorem mem_directionNeighbourhood_iff {G : Set X} {r : ℝ} {x : X} :
    x ∈ directionNeighbourhood G r ↔ ∃ y ∈ G, dist x y < r := by
  simp [directionNeighbourhood]

theorem directionNeighbourhood_triangle {G : Set X} {r s : ℝ} {x y : X}
    (hy : y ∈ directionNeighbourhood G s) (hxy : dist x y < r) :
    x ∈ directionNeighbourhood G (r+s) := by
  obtain ⟨z,hz,h⟩ := mem_directionNeighbourhood_iff.mp hy
  exact mem_directionNeighbourhood_iff.mpr ⟨z,hz,(dist_triangle x y z).trans_lt (add_lt_add hxy h)⟩

theorem closure_directionNeighbourhood_buffer {G : Set X} {r : ℝ} (hr : 0 < r) :
    closure (directionNeighbourhood G (3*r)) ⊆ directionNeighbourhood G (4*r) := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx r hr
  have h := directionNeighbourhood_triangle hy (r := r) (s := 3*r) hd
  convert h using 1 <;> ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev DirectionSphere (E : Type) [NormedAddCommGroup E] :=
  sphere (0:E) 1

def directionKernel {r : ℝ} (hr : 0 < r) (x y : E) : ℝ :=
  halfCapBump (0:ℝ) (sq_pos_of_pos hr) (‖x-y‖^2)

theorem directionKernel_nonneg {r : ℝ} (hr : 0 < r) (x y : E) :
    0 ≤ directionKernel hr x y := (halfCapBump (0:ℝ) (sq_pos_of_pos hr)).nonneg

theorem directionKernel_le_one {r : ℝ} (hr : 0 < r) (x y : E) :
    directionKernel hr x y ≤ 1 := (halfCapBump (0:ℝ) (sq_pos_of_pos hr)).le_one

theorem directionKernel_one {r : ℝ} (hr : 0 < r) {x y : E}
    (h : dist x y ≤ r/2) : directionKernel hr x y = 1 := by
  apply (halfCapBump (0:ℝ) (sq_pos_of_pos hr)).one_of_mem_closedBall
  change dist (‖x-y‖^2) 0 ≤ r^2/2
  rw [Real.dist_0_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [dist_eq_norm] at h
  nlinarith [sq_nonneg (r/2 - ‖x-y‖), mul_nonneg (norm_nonneg (x-y)) (sub_nonneg.mpr h)]

theorem directionKernel_zero {r : ℝ} (hr : 0 < r) {x y : E}
    (h : r ≤ dist x y) : directionKernel hr x y = 0 := by
  apply (halfCapBump (0:ℝ) (sq_pos_of_pos hr)).zero_of_le_dist
  change r^2 ≤ dist (‖x-y‖^2) 0
  rw [Real.dist_0_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [dist_eq_norm] at h
  exact pow_le_pow_left₀ hr.le h 2

theorem directionKernel_neg {r : ℝ} (hr : 0 < r) (x y : E) :
    directionKernel hr (-x) (-y) = directionKernel hr x y := by
  unfold directionKernel
  rw [neg_sub_neg, norm_sub_rev]

theorem directionKernel_smooth {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (Function.uncurry (directionKernel (E:=E) hr)) := by
  exact (halfCapBump (0:ℝ) (sq_pos_of_pos hr)).contDiff.comp
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd))

variable (μ : Measure (DirectionSphere E)) [IsFiniteMeasure μ]

def directionMass {r : ℝ} (hr : 0 < r) (x : E) : ℝ :=
  ∫ y : DirectionSphere E, directionKernel hr x y ∂μ

def directionSelectedMass (G : Set (DirectionSphere E)) {r : ℝ} (hr : 0 < r)
    (x : E) : ℝ :=
  ∫ y in directionNeighbourhood G (2*r), directionKernel hr x y ∂μ

def sphericalDirectionMask (G : Set (DirectionSphere E)) {r : ℝ} (hr : 0 < r)
    (x : E) : ℝ :=
  directionSelectedMass μ G hr x / directionMass μ hr x

theorem directionKernel_integrable {r : ℝ} (hr : 0 < r) (x : E) :
    Integrable (fun y : DirectionSphere E => directionKernel hr x y) μ := by
  letI : CompactSpace (DirectionSphere E) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  exact ((directionKernel_smooth (E:=E) hr).continuous.comp
    (continuous_const.prodMk continuous_subtype_val)).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

theorem directionMass_pos [μ.IsOpenPosMeasure] {r : ℝ} (hr : 0 < r)
    (x : DirectionSphere E) : 0 < directionMass μ hr x := by
  unfold directionMass
  apply (integral_pos_iff_support_of_nonneg (fun y : DirectionSphere E => directionKernel_nonneg hr (x:E) (y:E))
    (directionKernel_integrable μ hr x)).mpr
  apply (measure_ball_pos μ x (half_pos hr)).trans_le
  apply measure_mono
  intro y hy
  apply mem_support.mpr
  have h : dist (x:E) (y:E) ≤ r/2 := by
    rw [dist_comm]
    exact le_of_lt hy
  rw [directionKernel_one hr h]
  norm_num

theorem directionSelectedMass_bounds {G : Set (DirectionSphere E)} {r : ℝ}
    (hr : 0 < r) (x : E) :
    0 ≤ directionSelectedMass μ G hr x ∧
      directionSelectedMass μ G hr x ≤ directionMass μ hr x := by
  exact ⟨integral_nonneg (fun y => directionKernel_nonneg hr x (y:E)),
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun y : DirectionSphere E => directionKernel_nonneg hr x (y:E)))
      (directionKernel_integrable μ hr x)⟩

theorem sphericalDirectionMask_bounds {G : Set (DirectionSphere E)} {r : ℝ}
    (hr : 0 < r) (x : E) :
    0 ≤ sphericalDirectionMask μ G hr x ∧ sphericalDirectionMask μ G hr x ≤ 1 := by
  have h := directionSelectedMass_bounds μ (G:=G) hr x
  have hD : 0 ≤ directionMass μ hr x := h.1.trans h.2
  constructor
  · exact div_nonneg h.1 hD
  · by_cases hz : directionMass μ hr x = 0
    · simp [sphericalDirectionMask,hz]
    · exact (div_le_one (lt_of_le_of_ne hD (Ne.symm hz))).mpr h.2

theorem sphericalDirectionMask_one {G : Set (DirectionSphere E)} {r : ℝ}
    (hr : 0 < r) {x : DirectionSphere E} (hx : x ∈ G)
    (hD : 0 < directionMass μ hr x) : sphericalDirectionMask μ G hr x = 1 := by
  have he : directionSelectedMass μ G hr x = directionMass μ hr x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply directionKernel_zero hr
    by_contra! h
    apply hy
    exact mem_directionNeighbourhood_iff.mpr ⟨x,hx,by
      change dist (y:E) (x:E) < 2*r
      rw [dist_comm]; linarith⟩
  rw [sphericalDirectionMask,he,div_self hD.ne']

theorem sphericalDirectionMask_zero {G : Set (DirectionSphere E)} {r : ℝ}
    (hr : 0 < r) {x : DirectionSphere E}
    (hx : x ∉ directionNeighbourhood G (3*r)) :
    sphericalDirectionMask μ G hr x = 0 := by
  have he : directionSelectedMass μ G hr x = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    apply directionKernel_zero hr
    by_contra! h
    apply hx
    have h' : dist x y < r := h
    convert directionNeighbourhood_triangle hy h' using 1 <;> ring
  simp [sphericalDirectionMask,he]

theorem sphericalDirectionMask_closed_support {G : Set (DirectionSphere E)} {r : ℝ}
    (hr : 0 < r) :
    tsupport (fun x : DirectionSphere E => sphericalDirectionMask μ G hr x) ⊆
      closure (directionNeighbourhood G (3*r)) := by
  apply closure_mono
  intro x hx
  by_contra h
  exact (mem_support.mp hx) (sphericalDirectionMask_zero μ hr h)

/-- The angular surface law of Euclidean volume charges every nonempty
open spherical patch, by pulling its truncated cone through polar coordinates. -/
theorem sphereVolume_openPos [Nontrivial E] :
    ((volume : Measure E).toSphere).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  rw [Measure.toSphere_apply' _ hU.measurableSet]
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  have hc : IsOpen (((↑) : ({(0:E)}ᶜ : Set E) → E) ''
      ((homeomorphUnitSphereProd E) ⁻¹' (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))))) :=
    isOpen_compl_singleton.isOpenMap_subtype_val _
      ((hU.prod isOpen_Iio).preimage (homeomorphUnitSphereProd E).continuous)
  have hn : ((((↑) : ({(0:E)}ᶜ : Set E) → E) ''
      ((homeomorphUnitSphereProd E) ⁻¹' (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))))) : Set E).Nonempty := by
    obtain ⟨u,hu⟩ := hne
    have hpair : (u, ⟨(1:ℝ)/2, by norm_num⟩) ∈
        U ×ˢ Iio ((⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ)) : Ioi (0:ℝ)) := ⟨hu,by change (1:ℝ)/2 < 1; norm_num⟩
    exact ⟨_,mem_image_of_mem _ (show (homeomorphUnitSphereProd E).symm
      (u,⟨(1:ℝ)/2,by norm_num⟩) ∈ (homeomorphUnitSphereProd E) ⁻¹'
        (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))) by simpa using hpair)⟩
  have hc' := hc.measure_ne_zero (volume : Measure E) hn
  have he : (volume : Measure E)
      (((↑) : ({(0:E)}ᶜ : Set E) → E) ''
        ((homeomorphUnitSphereProd E) ⁻¹' (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))))) =
      (volume : Measure E) (Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U)) := by
    exact Measure.toSphere_apply_aux _ U (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))
  rw [he] at hc'
  exact mul_ne_zero (by exact_mod_cast hd) hc'

theorem directionMass_volume_pos {r : ℝ} (hr : 0 < r)
    [Nontrivial E] (x : DirectionSphere E) :
    0 < directionMass ((volume : Measure E).toSphere) hr x := by
  letI := sphereVolume_openPos (E:=E)
  exact directionMass_pos _ hr x

/-- Integrating against the ambient pushforward of any finite angular law
gives a smooth function of the ambient center. The selected law is the
restriction to a fixed open subset, not a moving selection. -/
theorem directionMass_smooth {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (directionMass μ hr) := by
  let ν := Measure.map ((↑) : DirectionSphere E → E) μ
  have hm : Measurable ((↑) : DirectionSphere E → E) := measurable_subtype_coe
  have hs : (sphere (0:E) 1)ᶜ ∈ {s | ν s = 0} := by
    change ν (sphere (0:E) 1)ᶜ = 0
    rw [Measure.map_apply hm (isClosed_sphere.measurableSet.compl)]
    simp
  have he : directionMass μ hr = fun p => ∫ x in sphere (0:E) 1, directionKernel hr p x ∂ν := by
    funext p
    unfold directionMass
    have hintegral : (∫ y : DirectionSphere E, directionKernel hr p (y:E) ∂μ) = ∫ y, directionKernel hr p y ∂ν :=
      (integral_map hm.aemeasurable (f := fun y => directionKernel hr p y)
        ((directionKernel_smooth (E:=E) hr).continuous.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable).symm
    rw [hintegral]
    have ha : ν.restrict (sphere (0:E) 1) = ν :=
      Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
    rw [ha]
  rw [he]
  apply contDiff_infty.mpr
  intro n
  exact contDiff_compactIntegral (isCompact_sphere (0:E) 1) n
    (contDiff_infty.mp (directionKernel_smooth (E:=E) hr) n)

theorem directionSelectedMass_smooth (G : Set (DirectionSphere E)) {r : ℝ}
    (hr : 0 < r) : ContDiff ℝ ∞ (directionSelectedMass μ G hr) :=
  directionMass_smooth (μ.restrict (directionNeighbourhood G (2*r))) hr

theorem sphericalDirectionMask_smoothOn (G : Set (DirectionSphere E)) {r : ℝ}
    (hr : 0 < r) :
    ContDiffOn ℝ ∞ (sphericalDirectionMask μ G hr)
      {x | directionMass μ hr x ≠ 0} :=
  (directionSelectedMass_smooth μ G hr).contDiffOn.div
    (directionMass_smooth μ hr).contDiffOn (fun _ hx => hx)

def directionAntipode : DirectionSphere E ≃ₜ DirectionSphere E where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

theorem sphereVolume_antipode_preserving :
    MeasurePreserving (directionAntipode (E:=E))
      ((volume : Measure E).toSphere) ((volume : Measure E).toSphere) := by
  let A := directionAntipode (E:=E)
  refine ⟨A.measurable, Measure.ext fun U hU => ?_⟩
  rw [Measure.map_apply A.measurable hU, Measure.toSphere_apply' _
    (A.measurable hU), Measure.toSphere_apply' _ hU]
  have he : Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' (A ⁻¹' U)) =
      Neg.neg ⁻¹' (Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U)) := by
    ext z
    constructor
    · rintro ⟨t,ht,v,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨t,ht,(-u:E),⟨-u,hu,rfl⟩,by simp [smul_neg]⟩
    · intro hz
      change -z ∈ Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U) at hz
      obtain ⟨t,ht,v,⟨u,hu,rfl⟩,heq⟩ := hz
      refine ⟨t,ht,(-u:E),⟨-u,?_,rfl⟩,?_⟩
      · change -(-u) ∈ U
        simpa
      · change t • (-u:E) = z
        change t • (u:E) = -z at heq
        rw [smul_neg,heq,neg_neg]
  rw [he]
  congr 1
  have hf : MeasurableSet (Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U)) := by
    have hO : MeasurableSet (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))) :=
      hU.prod measurableSet_Iio
    have heq : Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U) =
      (((↑) : ({(0:E)}ᶜ : Set E) → E) ''
        (homeomorphUnitSphereProd E ⁻¹' (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))))) := by
      ext z
      constructor
      · rintro ⟨t,ht,v,⟨u,hu,rfl⟩,rfl⟩
        refine ⟨(homeomorphUnitSphereProd E).symm (u,⟨t,ht.1⟩), ?_, rfl⟩
        simp only [mem_preimage, Homeomorph.apply_symm_apply, mem_prod]
        exact ⟨hu,ht.2⟩
      · rintro ⟨q,hq,rfl⟩
        let z := homeomorphUnitSphereProd E q
        have hz : z ∈ U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ)) := hq
        refine ⟨z.2,⟨z.2.2,hz.2⟩,z.1,⟨z.1,hz.1,rfl⟩,?_⟩
        change ((homeomorphUnitSphereProd E).symm z : E) = (q:E)
        simp [z]
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:E)).compl).measurableSet_image.mpr
      ((homeomorphUnitSphereProd E).measurable hO)
  exact (LinearIsometryEquiv.neg ℝ (E:=E)).measurePreserving.measure_preimage hf.nullMeasurableSet

theorem directionNeighbourhood_antipode (G : Set (DirectionSphere E)) (r : ℝ)
    (hG : ∀ x : DirectionSphere E, -x ∈ G ↔ x ∈ G) :
    directionAntipode (E:=E) ⁻¹' (directionNeighbourhood G r) = directionNeighbourhood G r := by
  ext x
  simp only [mem_preimage,mem_directionNeighbourhood_iff]
  change (∃ y ∈ G, dist (-x) y < r) ↔ ∃ y ∈ G, dist x y < r
  constructor
  · rintro ⟨y,hy,hd⟩
    refine ⟨-y,(hG y).mpr hy,?_⟩
    change dist (x:E) (-y:E) < r
    change dist (-x:E) (y:E) < r at hd
    have he : x - (-y:E) = -((-x:E) - y) := by abel
    simpa only [dist_eq_norm,he,norm_neg] using hd
  · rintro ⟨y,hy,hd⟩
    refine ⟨-y,(hG y).mpr hy,?_⟩
    change dist (-x:E) (-y:E) < r
    change dist (x:E) (y:E) < r at hd
    simpa only [dist_eq_norm,neg_sub_neg,norm_sub_rev] using hd

theorem directionMass_antipode {r : ℝ} (hr : 0 < r)
    (hμ : MeasurePreserving (directionAntipode (E:=E)) μ μ) (x : E) :
    directionMass μ hr (-x) = directionMass μ hr x := by
  unfold directionMass
  rw [← hμ.integral_comp (directionAntipode (E:=E)).measurableEmbedding]
  congr 1
  funext y
  exact directionKernel_neg hr x y

theorem sphericalDirectionMask_antipode {r : ℝ} (hr : 0 < r)
    (G : Set (DirectionSphere E)) (hG : ∀ y : DirectionSphere E, -y ∈ G ↔ y ∈ G)
    (hμ : MeasurePreserving (directionAntipode (E:=E)) μ μ) (x : E) :
    sphericalDirectionMask μ G hr (-x) = sphericalDirectionMask μ G hr x := by
  have hμ' := hμ.restrict_preimage (isOpen_directionNeighbourhood G (2*r)).measurableSet
  rw [directionNeighbourhood_antipode G (2*r) hG] at hμ'
  unfold sphericalDirectionMask directionSelectedMass
  rw [directionMass_antipode μ hr hμ]
  exact congrArg (fun a : ℝ => a / directionMass μ hr x)
    (directionMass_antipode _ hr hμ' x)

theorem sphericalDirectionMask_volume_antipode {r : ℝ} (hr : 0 < r)
    (G : Set (DirectionSphere E)) (hG : ∀ y : DirectionSphere E, -y ∈ G ↔ y ∈ G)
    (x : E) :
    sphericalDirectionMask ((volume : Measure E).toSphere) G hr (-x) =
      sphericalDirectionMask ((volume : Measure E).toSphere) G hr x :=
  sphericalDirectionMask_antipode _ hr G hG sphereVolume_antipode_preserving x

/-- The ambient chord kernel is genuinely radial, including in dimensions
where the abstract smooth bump chosen by the typeclass need not be radial. -/
theorem directionKernel_isometry {r : ℝ} (hr : 0 < r)
    (T : E ≃ₗᵢ[ℝ] E) (x y : E) :
    directionKernel hr (T x) (T y) = directionKernel hr x y := by
  unfold directionKernel
  rw [← map_sub,LinearIsometryEquiv.norm_map]

def directionRotation (T : E ≃ₗᵢ[ℝ] E) :
    DirectionSphere E ≃ₜ DirectionSphere E := by
  let f (x : DirectionSphere E) : DirectionSphere E := ⟨T (x:E),by
    rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  let g (x : DirectionSphere E) : DirectionSphere E := ⟨T.symm (x:E),by
    rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  refine ⟨⟨f,g,fun x => Subtype.ext (T.symm_apply_apply x),
    fun x => Subtype.ext (T.apply_symm_apply x)⟩,?_,?_⟩
  · exact (T.continuous.comp continuous_subtype_val).subtype_mk _
  · exact (T.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem sphereVolume_rotation_preserving (T : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (directionRotation T)
      ((volume : Measure E).toSphere) ((volume : Measure E).toSphere) := by
  let A := directionRotation T
  refine ⟨A.measurable, Measure.ext fun U hU => ?_⟩
  rw [Measure.map_apply A.measurable hU, Measure.toSphere_apply' _
    (A.measurable hU), Measure.toSphere_apply' _ hU]
  have he : Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' (A ⁻¹' U)) =
      T ⁻¹' (Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U)) := by
    ext z
    constructor
    · rintro ⟨t,ht,v,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨t,ht,T u,⟨A u,hu,rfl⟩,?_⟩
      change t • T (u:E) = T (t • (u:E))
      rw [map_smul]
    · intro hz
      change T z ∈ Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U) at hz
      obtain ⟨t,ht,v,⟨u,hu,rfl⟩,heq⟩ := hz
      refine ⟨t,ht,T.symm u,⟨A.symm u,by simpa using hu,rfl⟩,?_⟩
      apply T.injective
      change T (t • T.symm (u:E)) = T z
      rw [map_smul,T.apply_symm_apply]
      exact heq
  rw [he]
  congr 1
  have hf : MeasurableSet (Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U)) := by
    have hO : MeasurableSet (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))) :=
      hU.prod measurableSet_Iio
    have heq : Ioo (0:ℝ) 1 • (((↑) : DirectionSphere E → E) '' U) =
      (((↑) : ({(0:E)}ᶜ : Set E) → E) ''
        (homeomorphUnitSphereProd E ⁻¹' (U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))))) := by
      ext z
      constructor
      · rintro ⟨t,ht,v,⟨u,hu,rfl⟩,rfl⟩
        refine ⟨(homeomorphUnitSphereProd E).symm (u,⟨t,ht.1⟩), ?_, rfl⟩
        simp only [mem_preimage, Homeomorph.apply_symm_apply, mem_prod]
        exact ⟨hu,ht.2⟩
      · rintro ⟨q,hq,rfl⟩
        let z := homeomorphUnitSphereProd E q
        have hz : z ∈ U ×ˢ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ)) := hq
        refine ⟨z.2,⟨z.2.2,hz.2⟩,z.1,⟨z.1,hz.1,rfl⟩,?_⟩
        change ((homeomorphUnitSphereProd E).symm z : E) = (q:E)
        simp [z]
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:E)).compl).measurableSet_image.mpr
      ((homeomorphUnitSphereProd E).measurable hO)
  exact T.measurePreserving.measure_preimage hf.nullMeasurableSet

theorem directionMass_volume_rotation {r : ℝ} (hr : 0 < r)
    (T : E ≃ₗᵢ[ℝ] E) (x : E) :
    directionMass ((volume : Measure E).toSphere) hr (T x) =
      directionMass ((volume : Measure E).toSphere) hr x := by
  unfold directionMass
  rw [← (sphereVolume_rotation_preserving T).integral_comp
    (directionRotation T).measurableEmbedding]
  congr 1
  funext y
  exact directionKernel_isometry hr T x y

theorem directionMass_lower_cap {r : ℝ} (hr : 0 < r) (x : DirectionSphere E) :
    (μ (closedBall x (r/2))).toReal ≤ directionMass μ hr x := by
  have h := integral_mono_measure (μ := μ.restrict (closedBall x (r/2)))
    (ν := μ) Measure.restrict_le_self
    (Eventually.of_forall (fun y : DirectionSphere E => directionKernel_nonneg hr (x:E) (y:E)))
    (directionKernel_integrable μ hr x)
  have he : (∫ y in closedBall x (r/2), directionKernel hr (x:E) (y:E) ∂μ) =
      (μ (closedBall x (r/2))).toReal := by
    calc
      _ = ∫ y in closedBall x (r/2), (1:ℝ) ∂μ := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro y hy
        apply directionKernel_one hr
        change dist (y:E) (x:E) ≤ r/2 at hy
        rwa [dist_comm]
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def]

  rwa [he] at h

theorem directionMass_volume_const {r : ℝ} (hr : 0 < r)
    (x y : DirectionSphere E) :
    directionMass ((volume : Measure E).toSphere) hr x =
      directionMass ((volume : Measure E).toSphere) hr y := by
  let T := (ℝ ∙ ((x:E)-(y:E)))ᗮ.reflection
  have h : T (x:E) = y := Submodule.reflection_sub
    ((mem_sphere_zero_iff_norm.mp x.2).trans (mem_sphere_zero_iff_norm.mp y.2).symm)
  simpa only [h] using (directionMass_volume_rotation hr T x).symm

theorem directionMass_upper_cap {r : ℝ} (hr : 0 < r) (x : DirectionSphere E) :
    directionMass μ hr x ≤ (μ (closedBall x r)).toReal := by
  have h : directionMass μ hr x =
      ∫ y in closedBall x r, directionKernel hr (x:E) (y:E) ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply directionKernel_zero hr
    have h' : r < dist y x := lt_of_not_ge hy
    change r < dist (y:E) (x:E) at h'
    rw [dist_comm]
    exact h'.le
  rw [h, ← show (∫ y in closedBall x r, (1:ℝ) ∂μ) =
      (μ (closedBall x r)).toReal by rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def]]
  apply integral_mono (directionKernel_integrable μ hr x).integrableOn (integrable_const 1)
  intro y
  exact directionKernel_le_one hr (x:E) (y:E)

end
end Falconer
