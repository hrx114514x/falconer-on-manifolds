import Falconer.PlateStageSequence
import Falconer.PlateRadialNormal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The actual finite table uses the scalar projection of the actual
logarithm. All Lipschitz estimates need hold only on the two coordinate
boxes inside the separated collar. Whole-cell deletion and pin
movement take place within those same boxes, not on a global extension. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {d e : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def plateGridLogNorm (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (H : Submodule ℝ E) (x : Fin d → ℝ) (y : Fin e → ℝ) : ℝ :=
  ‖Hᗮ.orthogonalProjection (Log (x,y))‖

def plateGridUnitLog (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (x : Fin d → ℝ) (y : Fin e → ℝ) : E :=
  ‖Log (x,y)‖⁻¹ • Log (x,y)

def plateGridDirectionBand (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (x : Fin d → ℝ) (H : Submodule ℝ E) (r : ℝ) : Set (Fin e → ℝ) :=
  {y | ‖Hᗮ.orthogonalProjection (plateGridUnitLog Log x y)‖ ≤ r}

theorem plateGridLog_eq_scaled (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (x : Fin d → ℝ) (y : Fin e → ℝ) :
    Log (x,y) = ‖Log (x,y)‖ • plateGridUnitLog Log x y := by
  unfold plateGridUnitLog
  by_cases hz : Log (x,y) = 0
  · simp [hz]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

theorem plateGridLogNorm_eq (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (H : Submodule ℝ E) (x : Fin d → ℝ) (y : Fin e → ℝ) :
    plateGridLogNorm Log H x y =
      ‖Log (x,y)‖ * ‖Hᗮ.orthogonalProjection (plateGridUnitLog Log x y)‖ := by
  exact plateRadialNormal_log_direction_norm H _ _ (norm_nonneg _) (plateGridLog_eq_scaled Log x y)

/-- Actual compact C¹ Log gives uniform log size and Lipschitz
constants on the full convex collar box, including every plane. -/
theorem plateGridLog_uniform (C : FrostmanCube d) (D : FrostmanCube e)
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    {U K : Set ((Fin d → ℝ) × (Fin e → ℝ))}
    (hU : IsOpen U) (hLog : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U)
    (hbox : C.carrier ×ˢ D.carrier ⊆ K) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ C.carrier, ∀ y ∈ D.carrier, ‖Log (x,y)‖ ≤ M) ∧
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
         ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
         |plateGridLogNorm Log H x y - plateGridLogNorm Log H x' y'| ≤
           L*max (dist x x') (dist y y')) := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hLog.continuousOn.mono hsub)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn
    ((hLog.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  refine ⟨max M 0,max L 0,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · intro x hx y hy
    exact (hM _ (hbox ⟨hx,hy⟩)).trans (le_max_left _ _)
  · intro H x hx y hy x' hx' y' hy'
    unfold plateGridLogNorm
    calc
      _ ≤ ‖Hᗮ.orthogonalProjection (Log (x,y)) -
          Hᗮ.orthogonalProjection (Log (x',y'))‖ := abs_norm_sub_norm_le _ _
      _ = ‖Hᗮ.orthogonalProjection (Log (x,y)-Log (x',y'))‖ := by rw [map_sub]
      _ ≤ ‖Log (x,y)-Log (x',y')‖ := (ContinuousLinearMap.le_opNorm _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right (Submodule.orthogonalProjection_norm_le Hᗮ) (norm_nonneg (Log (x,y)-Log (x',y'))))
      _ ≤ _ := by
        have h := hcK.norm_image_sub_le_of_norm_fderiv_le
          (fun p hp => ((hLog.contDiffAt (hU.mem_nhds (hsub hp))).differentiableAt (by simp)))
          (fun p hp => (hL p hp).trans (le_max_left L 0))
          (hbox (show (x',y') ∈ C.carrier ×ˢ D.carrier from ⟨hx',hy'⟩)) (hbox (show (x,y) ∈ C.carrier ×ˢ D.carrier from ⟨hx,hy⟩))
        simpa [Prod.norm_def,dist_eq_norm] using h

/-- A cell uses its actual half-open origin as a representative. A
direction cap at any actual pin of that cell is contained in the
representative's enlarged logarithmic band on the opposite box. -/
def plateGridRepBand (C : FrostmanCube d)
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (M L : ℝ) (n : ℕ) (a : PlateAddr d) (H : Submodule ℝ E) : Set (Fin e → ℝ) :=
  {y | plateGridLogNorm Log H (C.descend a).origin y ≤ (M+L*C.side)/2^n}

theorem plateGrid_direction_to_rep (C : FrostmanCube d) (D : FrostmanCube e)
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    {M L : ℝ} (hL0 : 0 ≤ L)
    (hM : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, ‖Log (x,y)‖ ≤ M)
    (hLip : ∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
      ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
      |plateGridLogNorm Log H x y - plateGridLogNorm Log H x' y'| ≤
        L*max (dist x x') (dist y y'))
    (n : ℕ) (a : PlateAddr d) (ha : a.length = n)
    (x : Fin d → ℝ) (hx : x ∈ (C.descend a).carrier)
    (y : Fin e → ℝ) (hy : y ∈ D.carrier) (H : Submodule ℝ E)
    (hdir : y ∈ plateGridDirectionBand Log x H (1/2^n)) :
    y ∈ plateGridRepBand C Log M L n a H := by
  let x₀ := (C.descend a).origin
  have hx₀ : x₀ ∈ (C.descend a).carrier := (C.descend a).origin_mem
  have hd := (C.descend a).dist_le_side hx₀ hx
  rw [descend_side,ha] at hd
  have hdir' : ‖Hᗮ.orthogonalProjection (plateGridUnitLog Log x y)‖ ≤ 1/2^n := hdir
  have hn : plateGridLogNorm Log H x y ≤ M/2^n := by
    rw [plateGridLogNorm_eq]
    calc
      _ ≤ ‖Log (x,y)‖*(1/2^n) := mul_le_mul_of_nonneg_left hdir' (norm_nonneg _)
      _ ≤ M*(1/2^n) := mul_le_mul_of_nonneg_right (hM x (C.descend_subset a hx) y hy) (by positivity)
      _ = _ := by ring
  have hm := hLip H x₀ (C.descend_subset a hx₀) y hy x (C.descend_subset a hx) y hy
  rw [dist_self,max_eq_left (dist_nonneg : 0 ≤ dist x₀ x)] at hm
  have hb := (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_left hd hL0))
  change plateGridLogNorm Log H x₀ y ≤ _
  linarith [show (M+L*C.side)/2^n = M/2^n + L*(C.side/2^n) by ring]

/-- In a removed whole opposite cell, use one actual band witness in
that same cell: the scalar log band widens by at most L times the cell
diameter. The estimate is local to the collar, not global. -/
theorem plateGrid_hit_enlarged (C : FrostmanCube d) (D : FrostmanCube e)
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    {M L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
      ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
      |plateGridLogNorm Log H x y - plateGridLogNorm Log H x' y'| ≤
        L*max (dist x x') (dist y y'))
    (n : ℕ) (a : PlateAddr d) (H : Submodule ℝ E) (b : PlateAddr e)
    (hb : b ∈ D.plateHitPattern n (plateGridRepBand C Log M L n a) H)
    (y : Fin e → ℝ) (hy : y ∈ (D.descend b).carrier) :
    plateGridLogNorm Log H (C.descend a).origin y ≤ (M+L*C.side+L*D.side)/2^n := by
  classical
  obtain ⟨hb, v,hvb,hv⟩ := Finset.mem_filter.mp hb
  have hd := (D.descend b).dist_le_side hy hvb
  rw [descend_side,plateFrontier_length n hb] at hd
  let x₀ := (C.descend a).origin
  have hx₀ : x₀ ∈ C.carrier := C.descend_subset a (C.descend a).origin_mem
  have hm := hLip H x₀ hx₀ y (D.descend_subset b hy) x₀ hx₀ v (D.descend_subset b hvb)
  rw [dist_self,max_eq_right (dist_nonneg : 0 ≤ dist y v)] at hm
  have hdiff := (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_left hd hL0))
  change plateGridLogNorm Log H x₀ v ≤ _ at hv
  change plateGridLogNorm Log H x₀ y ≤ _
  linarith [show (M+L*C.side+L*D.side)/2^n = (M+L*C.side)/2^n + L*(D.side/2^n) by ring]

/-- Transfer all representative finite-row bounds to every actual pin,
with the true normalized-log direction and original opposite measure. -/
theorem plateGrid_table_direction (C : FrostmanCube d) (D : FrostmanCube e)
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (ν : Measure (Fin e → ℝ)) {M L τ : ℝ} (hL0 : 0 ≤ L)
    (hM : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, ‖Log (x,y)‖ ≤ M)
    (hLip : ∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
      ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
      |plateGridLogNorm Log H x y - plateGridLogNorm Log H x' y'| ≤
        L*max (dist x x') (dist y y'))
    (k n : ℕ) (T : Finset (PlateAddr d × PlateAddr e)) (hT : plateDepth n T)
    (hbound : ∀ a (H : {H : Submodule ℝ E // Module.finrank ℝ H = k}), ν (plateRowSet D T a ∩ plateGridRepBand C Log M L n a H.1) ≤ ENNReal.ofReal τ)
    (x : Fin d → ℝ) (hx : x ∈ C.carrier) (H : {H : Submodule ℝ E // Module.finrank ℝ H = k}) :
    ν ({y | (x,y) ∈ plateTableSet C D T} ∩ plateGridDirectionBand Log x H.1 (1/2^n)) ≤
      ENNReal.ofReal τ := by
  obtain ⟨a,ha,hxa⟩ := C.exists_descend hx n
  rw [plateTable_row_section C D T n hT a ha x hxa]
  apply (measure_mono ?_).trans (hbound a H)
  intro y hy
  refine ⟨hy.1,?_⟩
  have hyD : y ∈ D.carrier := by
    obtain ⟨b,hb,hyb⟩ := mem_iUnion₂.mp hy.1
    exact D.descend_subset b hyb
  exact plateGrid_direction_to_rep C D Log hL0 hM hLip n a ha x hxa y hyD H.1 hy.2

/-- Each event recorded by the actual greedy trace is controlled by
the same representative band, even though whole cells were removed. -/
theorem plateGrid_trace_event_band (C : FrostmanCube d) (D : FrostmanCube e)
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (ν : Measure (Fin e → ℝ)) {M L τ : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
      ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
      |plateGridLogNorm Log H x y - plateGridLogNorm Log H x' y'| ≤
        L*max (dist x x') (dist y y'))
    (k n : ℕ) (a : PlateAddr d) {S U : Finset (PlateAddr e)}
    {ev : List ({H : Submodule ℝ E // Module.finrank ℝ H = k} × Finset (PlateAddr e))}
    (htr : PlateRowTrace (D.plateCellWeight ν)
      (D.plateHitPattern n (fun H : {H : Submodule ℝ E // Module.finrank ℝ H = k} => plateGridRepBand C Log M L n a H.1)) τ S ev U) :
    ∀ p ∈ ev, ∀ y ∈ D.plateRowCarrier p.2,
      plateGridLogNorm Log p.1.1 (C.descend a).origin y ≤ (M+L*C.side+L*D.side)/2^n := by
  intro p hp y hy
  obtain ⟨b,hb,hyb⟩ := mem_iUnion₂.mp hy
  exact plateGrid_hit_enlarged C D Log hL0 hLip n a p.1.1 b
    ((htr.event_subset p hp).2 hb) y hyb

/-- The stage chosen by the genuine finite original-mass row algorithm,
for the true representative Log bands in the two orientations. -/
def choosePlateGridActualStage (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (revLog : (Fin e → ℝ) × (Fin d → ℝ) → E)
    (M L M' L' : ℝ) (k n : ℕ) (T : Finset (PlateAddr d × PlateAddr e))
    (hT : plateDepth n T) (τ : ℝ) (hτ : 0 < τ) :
    PlateStageData C D μ ν n T
      (fun a (H : {H : Submodule ℝ E // Module.finrank ℝ H = k}) => plateGridRepBand C Log M L n a H.1)
      (fun b (H : {H : Submodule ℝ E // Module.finrank ℝ H = k}) => plateGridRepBand D revLog M' L' n b H.1) τ :=
  choosePlateStage C D μ ν n T hT
    (fun a (H : {H : Submodule ℝ E // Module.finrank ℝ H = k}) => plateGridRepBand C Log M L n a H.1)
    (fun b (H : {H : Submodule ℝ E // Module.finrank ℝ H = k}) => plateGridRepBand D revLog M' L' n b H.1) τ hτ

/-- The actual stage gives the required two cap bounds on the same real
surviving relation; not only on the cell representatives. -/
theorem plateGrid_actualStage_caps (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (revLog : (Fin e → ℝ) × (Fin d → ℝ) → E)
    {M L M' L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hM : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, ‖Log (x,y)‖ ≤ M)
    (hM' : ∀ y ∈ D.carrier, ∀ x ∈ C.carrier, ‖revLog (y,x)‖ ≤ M')
    (hLip : ∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
      ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
      |plateGridLogNorm Log H x y - plateGridLogNorm Log H x' y'| ≤
        L*max (dist x x') (dist y y'))
    (hLip' : ∀ H : Submodule ℝ E, ∀ y ∈ D.carrier, ∀ x ∈ C.carrier,
      ∀ y' ∈ D.carrier, ∀ x' ∈ C.carrier,
      |plateGridLogNorm revLog H y x - plateGridLogNorm revLog H y' x'| ≤
        L'*max (dist y y') (dist x x'))
    (k n : ℕ) (T : Finset (PlateAddr d × PlateAddr e)) (hT : plateDepth n T)
    (τ : ℝ) (hτ : 0 < τ) :
    let stage := choosePlateGridActualStage C D μ ν Log revLog M L M' L' k n T hT τ hτ
    (∀ x ∈ C.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      ν ({y | (x,y) ∈ plateTableSet C D stage.table} ∩ plateGridDirectionBand Log x H.1 (1/2^n)) ≤
        ENNReal.ofReal τ) ∧
    (∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      μ ({x | (y,x) ∈ plateTableSet D C (plateSwap stage.table)} ∩ plateGridDirectionBand revLog y H.1 (1/2^n)) ≤
        ENNReal.ofReal τ) := by
  let stage := choosePlateGridActualStage C D μ ν Log revLog M L M' L' k n T hT τ hτ
  have hs : plateDepth n stage.table := fun p hp => hT p (stage.firstSub (stage.tableSub hp))
  refine ⟨?_,?_⟩
  · intro x hx H
    exact plateGrid_table_direction C D Log ν hL hM hLip k n stage.table hs stage.firstBound x hx H
  · intro y hy H
    exact plateGrid_table_direction D C revLog μ hL' hM' hLip' k n (plateSwap stage.table)
      (plateSwap_depth hs) stage.reverseBound y hy H


end
end FrostmanCube
end Falconer
