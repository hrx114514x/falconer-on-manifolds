import Falconer.ActualTestMasks
import Falconer.DirectionMaskProduct
import Falconer.DescriptorSelectingMargins
import Falconer.PositiveStateMeasure

/-! A single family of full-anchor tests, fixed before descent. Neither
collision bandwidth, a restricted endpoint measure nor removal of a
reached mask is an argument of the test family. -/
open Set Metric MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace Falconer
noncomputable section

abbrev MaskDescriptor := ℕ × ℕ × Bool

def listedMaskDescriptors (A : ℕ → ℝ) (q N a t : ℕ) : Finset MaskDescriptor := by
  classical
  exact ((Finset.range (N+1)).product ((Finset.range (N+1)).product
    (Finset.univ : Finset Bool))).filter
      (fun d => ProfileListedDescriptor A q N a t d.1 d.2.1 d.2.2)

theorem mem_listedMaskDescriptors_iff (A : ℕ → ℝ) (q N a t : ℕ)
    (d : MaskDescriptor) :
    d ∈ listedMaskDescriptors A q N a t ↔
      ProfileListedDescriptor A q N a t d.1 d.2.1 d.2.2 := by
  rcases d with ⟨p,L,proj⟩
  classical
  unfold listedMaskDescriptors
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hd
    obtain ⟨b,u,hb,hu,hor,hproj⟩ := hd
    have hN := hor.1.2.1
    have hp := hor.1.2.2.1.1
    have hL := hor.1.2.2.2.2
    refine ⟨?_, ⟨b,u,hb,hu,hor,hproj⟩⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩⟩


theorem listedMaskDescriptors_nested (A : ℕ → ℝ) (q N : ℕ)
    {a t a' t' : ℕ} (ha : a ≤ a') (ht : t' ≤ t) :
    listedMaskDescriptors A q N a' t' ⊆ listedMaskDescriptors A q N a t := by
  classical
  intro d hd
  unfold listedMaskDescriptors at *
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
    profile_descriptor_lists_nested ha ht (Finset.mem_filter.mp hd).2⟩

theorem listedMaskDescriptors_card (A : ℕ → ℝ) (q N a t : ℕ) :
    (listedMaskDescriptors A q N a t).card ≤ (N+1)*((N+1)*2) := by
  classical
  unfold listedMaskDescriptors
  simpa using Finset.card_filter_le
    ((Finset.range (N+1)).product ((Finset.range (N+1)).product
      (Finset.univ : Finset Bool)))
    (fun d => ProfileListedDescriptor A q N a t d.1 d.2.1 d.2.2)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {I X : Type*} [DecidableEq I]

/-- The values of these tests belong to a fixed class and full anchor.
The radius and good sets may depend on the descriptor and anchor, but
not on the current interval, shell bandwidth, or weighted measure. -/
structure FullAnchorTests (I : Type*) (V : Type) [NormedAddCommGroup V] where
  good : ℕ → I → Set (DirectionSphere V)
  radius : I → ℝ
  radius_pos : ∀ i, 0 < radius i
  antipodal : ∀ n i (w : DirectionSphere V), -w ∈ good n i ↔ w ∈ good n i
  buffer : ∀ n i (w v : DirectionSphere V), v ∈ good n i →
    dist w v < 4 * radius i → w ∈ good (n+1) i

def FullAnchorTests.mask (F : FullAnchorTests I V) (n : ℕ) (i : I)
    (w₀ : DirectionSphere V) : V → ℝ :=
  fixedVolumeDirectionMask (F.good n i) (F.radius_pos i) w₀

theorem FullAnchorTests.mask_smooth (F : FullAnchorTests I V) (n : ℕ)
    (i : I) (w₀ : DirectionSphere V) : ContDiff ℝ ∞ (F.mask n i w₀) :=
  fixedVolumeDirectionMask_smooth _ _ _

theorem FullAnchorTests.mask_bounds (F : FullAnchorTests I V) (n : ℕ)
    (i : I) (w₀ w : DirectionSphere V) :
    0 ≤ F.mask n i w₀ w ∧ F.mask n i w₀ w ≤ 1 := by
  unfold FullAnchorTests.mask
  rw [fixedVolumeDirectionMask_eq]
  exact sphericalDirectionMask_bounds _ _ _

theorem FullAnchorTests.mask_plateau [Nontrivial V] (F : FullAnchorTests I V)
    (n : ℕ) (i : I) (w₀ w : DirectionSphere V) (hw : w ∈ F.good n i) :
    F.mask n i w₀ w = 1 :=
  fixedVolumeDirectionMask_plateau _ _ _ _ hw

theorem FullAnchorTests.mask_antipodal (F : FullAnchorTests I V) (n : ℕ)
    (i : I) (w₀ w : DirectionSphere V) :
    F.mask n i w₀ (-w : DirectionSphere V) = F.mask n i w₀ w := by
  unfold FullAnchorTests.mask
  rw [fixedVolumeDirectionMask_eq, fixedVolumeDirectionMask_eq]
  exact sphericalDirectionMask_volume_antipode _ _ (F.antipodal n i) w

theorem FullAnchorTests.jet_support (F : FullAnchorTests I V) (n : ℕ)
    (i : I) (w₀ w : DirectionSphere V) (j : ℕ)
    (h : iteratedFDeriv ℝ j (F.mask n i w₀) (w : V) ≠ 0) :
    w ∈ F.good (n+1) i :=
  fixedVolumeDirectionMask_jet_support_good _ _ _ (F.buffer n i) _ _ _ h

theorem FullAnchorTests.value_support (F : FullAnchorTests I V)
    (n : ℕ) (i : I) (w₀ w : DirectionSphere V)
    (h : F.mask n i w₀ w ≠ 0) :
    w ∈ F.good (n+1) i := by
  apply F.jet_support n i w₀ w 0
  intro hz
  apply h
  have H := congrArg norm hz
  simpa [norm_iteratedFDeriv_zero] using H

def FullAnchorTests.product (F : FullAnchorTests I V) (n : ℕ)
    (s : Finset I) (w₀ : DirectionSphere V) : V → ℝ :=
  fun w => ∏ i ∈ s, F.mask n i w₀ w

theorem FullAnchorTests.product_bounds (F : FullAnchorTests I V) (n : ℕ)
    (s : Finset I) (w₀ w : DirectionSphere V) :
    0 ≤ F.product n s w₀ w ∧ F.product n s w₀ w ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i _ => (F.mask_bounds n i w₀ w).1)
  · unfold FullAnchorTests.product
    calc
      _ ≤ ∏ i ∈ s, (1 : ℝ) := Finset.prod_le_prod
        (fun i _ => (F.mask_bounds n i w₀ w).1) (fun i _ => (F.mask_bounds n i w₀ w).2)
      _ = 1 := by simp

theorem FullAnchorTests.product_plateau [Nontrivial V] (F : FullAnchorTests I V)
    (n : ℕ) (s : Finset I) (w₀ w : DirectionSphere V)
    (hw : ∀ i ∈ s, w ∈ F.good n i) : F.product n s w₀ w = 1 := by
  unfold FullAnchorTests.product
  exact Finset.prod_eq_one (fun i hi => F.mask_plateau n i w₀ w (hw i hi))

theorem FullAnchorTests.product_antipodal (F : FullAnchorTests I V) (n : ℕ)
    (s : Finset I) (w₀ w : DirectionSphere V) :
    F.product n s w₀ (-w : DirectionSphere V) = F.product n s w₀ w := by
  unfold FullAnchorTests.product
  exact Finset.prod_congr rfl (fun i _ => F.mask_antipodal n i w₀ w)

theorem FullAnchorTests.product_smooth (F : FullAnchorTests I V) (n : ℕ)
    (s : Finset I) (w₀ : DirectionSphere V) :
    ContDiff ℝ ∞ (F.product n s w₀) :=
  contDiff_prod (fun i _ => F.mask_smooth n i w₀)

/-- All tests in the descendant list hold with the same original
full-anchor law. In particular this applies to suffix and far support,
where the descendant mask list can shrink. -/
theorem FullAnchorTests.product_support_subset (F : FullAnchorTests I V)
    (n : ℕ) {s t : Finset I} (hst : t ⊆ s) (w₀ w : DirectionSphere V)
    (h : F.product n s w₀ w ≠ 0) : ∀ i ∈ t, w ∈ F.good (n+1) i := by
  intro i hi
  apply F.value_support n i w₀ w
  intro hz
  exact h (Finset.prod_eq_zero (hst hi) hz)

/-- The same support assertion survives differentiating the entire
finite product, at any order, not just a nonzero mask value. -/
theorem FullAnchorTests.product_jet_support_subset (F : FullAnchorTests I V)
    (n : ℕ) {s t : Finset I} (hst : t ⊆ s) (w₀ w : DirectionSphere V) (j : ℕ)
    (h : iteratedFDeriv ℝ j (F.product n s w₀) (w:V) ≠ 0) :
    ∀ i ∈ t, w ∈ F.good (n+1) i := by
  intro i hi
  by_contra hbad
  have hz : ∀ k : ℕ, iteratedFDeriv ℝ k (F.mask n i w₀) (w:V) = 0 := by
    intro k
    by_contra hne
    exact hbad (F.jet_support n i w₀ w k hne)
  have hprod : F.product n s w₀ =
      fun y => F.mask n i w₀ y * F.product n (s.erase i) w₀ y := by
    funext y
    unfold FullAnchorTests.product
    rw [← Finset.mul_prod_erase _ _ (hst hi)]
  apply h
  rw [hprod]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine (norm_iteratedFDeriv_mul_le (F.mask_smooth n i w₀)
    (F.product_smooth n (s.erase i) w₀) (w:V)
    (n:=j) (WithTop.coe_le_coe.mpr le_top)).trans ?_
  simp [hz]


theorem FullAnchorTests.product_support_signed (F : FullAnchorTests I V)
    (n : ℕ) {s t : Finset I} (hst : t ⊆ s) (w₀ w : DirectionSphere V)
    (h : F.product n s w₀ w ≠ 0) :
    ∀ i ∈ t, w ∈ F.good (n+1) i ∧ -w ∈ F.good (n+1) i := by
  intro i hi
  have hw := F.product_support_subset n hst w₀ w h i hi
  exact ⟨hw, (F.antipodal (n+1) i w).mpr hw⟩

theorem fullAnchor_profile_descendant_support
    (F : FullAnchorTests MaskDescriptor V) (A : ℕ → ℝ) (q N n : ℕ)
    {a t a' t' : ℕ} (ha : a ≤ a') (ht : t' ≤ t)
    (w₀ w : DirectionSphere V)
    (h : F.product n (listedMaskDescriptors A q N a t) w₀ w ≠ 0) :
    ∀ i ∈ listedMaskDescriptors A q N a' t',
      w ∈ F.good (n+1) i ∧ -w ∈ F.good (n+1) i :=
  F.product_support_signed n (listedMaskDescriptors_nested A q N ha ht) w₀ w h

/-- Descending/restricting the law can only decrease the original
tested law, without redefining any of its tests. -/
theorem fullAnchor_tested_law_le_masked [Nontrivial V] [MeasurableSpace X]
    (F : FullAnchorTests I V) (n : ℕ) (s : Finset I)
    (w₀ : DirectionSphere V) (w : X → DirectionSphere V)
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
    (hgood : ∀ x ∈ S, ∀ i ∈ s, w x ∈ F.good n i) :
    μ.restrict S ≤ μ.withDensity (fun x => ENNReal.ofReal (F.product n s w₀ (w x))) := by
  apply tested_measure_le_weighted μ hS
  intro x hx
  rw [F.product_plateau n s w₀ (w x) (hgood x hx)]
  simp


/-- Parallel count instances of the same family, with the candidate
set fixed once for every descriptor. -/
def fullAnchorParallelTests {L E : Type*} [NormedAddCommGroup E]
    (candidates : I → Finset L) (F : I → DirectionSphere V → L → E)
    (W : ℕ → I → ℝ) (threshold : I → ℝ≥0∞)
    (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hodd : ∀ i (w : DirectionSphere V) l, F i (-w) l = - F i w l)
    (hgap : ∀ n i (w v : DirectionSphere V), dist w v < 4*r i →
      ∀ l ∈ candidates i, ‖F i v l-F i w l‖ ≤ W n i-W (n+1) i) :
    FullAnchorTests I V where
  good := fun n i => {w | parallelTestCount (candidates i)
    (fun l => {v | ‖F i v l‖ ≤ W n i}) w ≤ threshold i}
  radius := r
  radius_pos := hr
  antipodal := by
    intro n i w
    simp only [mem_setOf_eq]
    rw [directionParallel_reversal (candidates i) (F i)
      (fun w => -w) (W n i) (hodd i) w]
  buffer := by
    intro n i w v hv hw
    simp only [mem_setOf_eq] at hv ⊢
    exact (directionTest_parallelCount_le (candidates i) (F i)
      (ε:=W n i-W (n+1) i) le_rfl (hgap n i w v hw)).trans hv

/-- Projection instances keep the same full conditional law and event
domain even when the descendant state uses different endpoint weights. -/
def fullAnchorProjectionTests {L E : Type*} [MeasurableSpace L] [NormedAddCommGroup E]
    (law : I → Measure L) (domain : I → Set L)
    (F : I → DirectionSphere V → L → E)
    (W : ℕ → I → ℝ) (threshold : I → ℝ≥0∞)
    (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hodd : ∀ i (w : DirectionSphere V) l, F i (-w) l = - F i w l)
    (hgap : ∀ n i (w v : DirectionSphere V), dist w v < 4*r i →
      ∀ l ∈ domain i, ‖F i v l-F i w l‖ ≤ W n i-W (n+1) i) :
    FullAnchorTests I V where
  good := fun n i => {w | law i {l ∈ domain i | ‖F i w l‖ ≤ W n i} ≤ threshold i}
  radius := r
  radius_pos := hr
  antipodal := by
    intro n i w
    simp only [mem_setOf_eq]
    rw [directionProjection_reversal (law i) (F i) (domain i)
      (fun w => -w) (W n i) (hodd i) w]
  buffer := by
    intro n i w v hv hw
    simp only [mem_setOf_eq] at hv ⊢
    exact (directionTest_pairMass_le (law i) (F i) (domain i)
      (ε:=W n i-W (n+1) i) le_rfl (hgap n i w v hw)).trans hv


/-- Both sorts of descriptor can inhabit a single full-anchor family.
The sum index retains the original data of each sort. -/
def FullAnchorTests.combine {J : Type*}
    (F : FullAnchorTests I V) (G : FullAnchorTests J V) :
    FullAnchorTests (I ⊕ J) V where
  good := fun n => Sum.elim (F.good n) (G.good n)
  radius := Sum.elim F.radius G.radius
  radius_pos := by
    intro i
    cases i with
    | inl a => exact F.radius_pos a
    | inr b => exact G.radius_pos b
  antipodal := by
    intro n i w
    cases i with
    | inl a => exact F.antipodal n a w
    | inr b => exact G.antipodal n b w
  buffer := by
    intro n i w v hv h
    cases i with
    | inl a => exact F.buffer n a w v hv h
    | inr b => exact G.buffer n b w v hv h


/-- The manuscript radius and width satisfy the required common gap
from the physical centre-difference drift bound, with no dependence
on the descent level other than its width. -/
theorem fullAnchor_width_gap_actual {E L : Type*} [NormedAddCommGroup E]
    (S : Set L) (F : DirectionSphere V → L → E)
    {R σ J c K : ℝ} (hR : 0 < R) (hc : 0 < c) (hJ : 0 < J) (hK : 0 ≤ K)
    (hlarge : 4*c*K*J ≤ R^(450*σ)) (g l n : ℕ)
    (hdrift : ∀ u v : DirectionSphere V, ∀ x ∈ S,
      ‖F u x-F v x‖ ≤ K*(2:ℝ)^(-(g:ℝ))*dist v u)
    (w v : DirectionSphere V)
    (hw : dist w v < 4*(c/directionTestScale R σ l)) :
    ∀ x ∈ S, ‖F v x-F w x‖ ≤
      directionTestWidth R σ J n (g+l) -
      directionTestWidth R σ J (n+1:ℕ) (g+l) := by
  intro x hx
  have hs := directionTest_largeR_margin hR hJ hlarge
  have hd := directionTest_drift_margin hR hc.le hK hJ hs g l (n:ℝ)
  push_cast
  apply le_trans (hdrift v w x hx)
  apply le_trans _ hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  convert hw.le using 1 <;> ring


/-- A finite anchor lookup is measurable if its anchor cells are
measurable and every fixed anchor's angular mask is measurable. -/
theorem measurable_finite_anchor_lookup {K : Type*} [Finite K]
    [MeasurableSpace X] (k : X → K) (w : X → DirectionSphere V)
    (f : K → DirectionSphere V → ℝ)
    (hk : ∀ z, MeasurableSet {x | k x = z})
    (hw : Measurable w) (hf : ∀ z, Measurable (f z)) :
    Measurable (fun x => f (k x) (w x)) := by
  intro S hS
  have he : (fun x => f (k x) (w x)) ⁻¹' S =
      ⋃ z : K, {x | k x = z} ∩ (fun x => f z (w x)) ⁻¹' S := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro h
      exact ⟨k x,rfl,h⟩
    · rintro ⟨z,hz,hm⟩
      simpa [hz] using hm
  rw [he]
  exact MeasurableSet.iUnion (fun z => (hk z).inter ((hf z).comp hw hS))

theorem FullAnchorTests.measurable_lookup {K : Type*} [Finite K]
    [MeasurableSpace X] (F : FullAnchorTests (I × K) V)
    (n : ℕ) (i : I) (w₀ : DirectionSphere V)
    (k : X → K) (w : X → DirectionSphere V)
    (hk : ∀ z, MeasurableSet {x | k x = z}) (hw : Measurable w) :
    Measurable (fun x => F.mask n (i,k x) w₀ (w x)) := by
  classical
  apply measurable_finite_anchor_lookup k w (fun z v => F.mask n (i,z) w₀ (v:V)) hk hw
  intro z
  exact (F.mask_smooth n (i,z) w₀).continuous.measurable.comp measurable_subtype_coe

/-- Pointwise product of the currently active descriptors using
their own finite anchor lookups. -/
def anchoredMaskProduct {K : Type*} (F : FullAnchorTests (I × K) V)
    (n : ℕ) (s : Finset I) (w₀ : DirectionSphere V)
    (anchor : I → X → K) (direction : X → DirectionSphere V) (x : X) : ℝ :=
  ∏ i ∈ s, F.mask n (i,anchor i x) w₀ (direction x)

theorem anchoredMaskProduct_measurable {K : Type*} [Finite K]
    [MeasurableSpace X] (F : FullAnchorTests (I × K) V)
    (n : ℕ) (s : Finset I) (w₀ : DirectionSphere V)
    (anchor : I → X → K) (direction : X → DirectionSphere V)
    (hanchor : ∀ i ∈ s, ∀ z, MeasurableSet {x | anchor i x = z})
    (hdir : Measurable direction) :
    Measurable (anchoredMaskProduct F n s w₀ anchor direction) := by
  unfold anchoredMaskProduct
  exact Finset.measurable_prod s
    (fun i hi => F.measurable_lookup n i w₀ (anchor i) direction (hanchor i hi) hdir)

theorem anchoredMaskProduct_subset_support {K : Type*}
    (F : FullAnchorTests (I × K) V) (n : ℕ)
    {s t : Finset I} (hst : t ⊆ s) (w₀ : DirectionSphere V)
    (anchor : I → X → K) (direction : X → DirectionSphere V)
    (x : X) (h : anchoredMaskProduct F n s w₀ anchor direction x ≠ 0) :
    ∀ i ∈ t, direction x ∈ F.good (n+1) (i,anchor i x) ∧
      -(direction x) ∈ F.good (n+1) (i,anchor i x) := by
  classical
  intro i hi
  have hgood : direction x ∈ F.good (n+1) (i,anchor i x) := by
    apply F.value_support n (i,anchor i x) w₀ (direction x)
    intro hz
    exact h (Finset.prod_eq_zero (hst hi) hz)
  exact ⟨hgood,(F.antipodal _ _ _).mpr hgood⟩


end
end Falconer
