import Falconer.RadialActualTrimBudget
import Falconer.RadialLogBorel
import Falconer.SmoothPatchLogBounds

/-! The actual direction score on the full original tree can be made
globally measurable by zeroing out pins outside the prescribed box.
On every physical child, its angular diameter follows from the
genuine compact separated Log collar, with the correct depth. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def radialLogBoxBorel (Log : E × E → E) (O : Set (E × E)) (P : Set E) :
    E × E → E := by
  classical
  exact (Prod.fst ⁻¹' P).piecewise (radialLogBorel Log O) (fun _ => 0)

theorem radialLogBoxBorel_measurable (Log : E × E → E) (O : Set (E × E)) (P : Set E)
    (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O) (hn : ∀ p ∈ O, Log p ≠ 0)
    (hP : MeasurableSet P) : Measurable (radialLogBoxBorel Log O P) := by
  classical
  exact (radialLogBorel_measurable Log O hO hLog hn).piecewise (measurable_fst hP) measurable_const

theorem radialLogBoxBorel_eq (Log : E × E → E) (O : Set (E × E)) (P : Set E)
    (x y : E) (hx : x ∈ P) (hxy : (x,y) ∈ O) :
    radialLogBoxBorel Log O P (x,y) = radialLogDirection Log x y := by
  classical
  rw [radialLogBoxBorel,Set.piecewise_eq_of_mem _ _ _ (show (x,y) ∈ Prod.fst ⁻¹' P from hx),
    radialLogBorel_eq Log O (x,y) hxy]

theorem radialLogBoxBorel_outside (Log : E × E → E) (O : Set (E × E)) (P : Set E)
    (x y : E) (hx : x ∉ P) : radialLogBoxBorel Log O P (x,y) = 0 := by
  classical
  exact Set.piecewise_eq_of_not_mem _ _ _ hx

/-- Genuine compact smooth Log gives uniform direction Lipschitz on
the source support, even for the globally extended score at arbitrary
pins. The latter are either true pins in P or identically zero. -/
theorem radialLogBoxBorel_uniform_lipschitz (Log : E × E → E)
    {O K : Set (E × E)} (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O)
    (hn : ∀ p ∈ O, Log p ≠ 0)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hKO : K ⊆ O)
    (P Z : Set E) (hPZ : P ×ˢ Z ⊆ K) :
    ∃ L > (0:ℝ), ∀ p : E, ∀ z ∈ Z, ∀ z' ∈ Z,
      dist (radialLogBoxBorel Log O P (p,z)) (radialLogBoxBorel Log O P (p,z')) ≤
        L*dist z z' := by
  obtain ⟨L,hL,hl⟩ := smoothPatch_joint_lipschitz_on
    (fun p : E × E => radialLogDirection Log p.1 p.2) hO
      (radialLogDirection_smooth Log hLog hn) hK hcK hKO
  refine ⟨L,hL,fun p z hz z' hz' => ?_⟩
  by_cases hp : p ∈ P
  · have hzK : (p,z) ∈ K := hPZ ⟨hp,hz⟩
    have hz'K : (p,z') ∈ K := hPZ ⟨hp,hz'⟩
    rw [radialLogBoxBorel_eq Log O P p z hp (hKO hzK),
      radialLogBoxBorel_eq Log O P p z' hp (hKO hz'K)]
    simpa [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hl (p,z) hzK (p,z') hz'K
  · rw [radialLogBoxBorel_outside Log O P p z hp,radialLogBoxBorel_outside Log O P p z' hp,dist_self]
    positivity

/-- Actual child angular diameter at the selected physical depth.
No occupancy or abstract angular diameter assumption on the tree. -/
theorem radialGridDirection_child_diameter {d : ℕ} {P : Type*} {V : Type*}
    [PseudoMetricSpace V]
    (C : FrostmanCube d) (lv : ℕ → ℕ) (hmono : ∀ k < 3, lv (k+1) ≤ lv k)
    (π : P × (Fin d → ℝ) → V) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p, ∀ z ∈ C.carrier, ∀ z' ∈ C.carrier,
      dist (π (p,z)) (π (p,z')) ≤ L*dist z z')
    (p : P) {k : ℕ} {n j : RadialGridNode d}
    (hn : radialGridDepth lv n = k+1) (hj : j ∈ radialGridChildren lv n)
    {z z' : Fin d → ℝ}
    (hz : z ∈ radialGridCell C lv j) (hz' : z' ∈ radialGridCell C lv j) :
    dist (π (p,z)) (π (p,z')) ≤ L*C.side/2^(lv k) := by
  obtain ⟨hjl,hjv⟩ := radialGridChildren_physicalDepth lv hmono hn hj
  rw [radialGridCell,if_pos hjv] at hz hz'
  calc
    _ ≤ L*dist z z' := hLip p z (C.descend_subset _ hz) z' (C.descend_subset _ hz')
    _ ≤ L*(C.descend j.2).side := mul_le_mul_of_nonneg_left ((C.descend j.2).dist_le_side hz hz') hL
    _ = _ := by rw [C.descend_side,hjl,mul_div_assoc]

/-- Taking C₂=2+L*C.side pays both final-cap radii and the actual child
angular diameter at every selected depth, including the terminal one. -/
theorem radialGridDirection_child_width {d : ℕ}
    (C : FrostmanCube d) (lv : ℕ → ℕ) {L : ℝ} (hL : 0 ≤ L)
    (k N : ℕ) (hdepth : lv k ≤ N) :
    2*radialDepthRadius N+(L*C.side/2^(lv k)) ≤ (2+L*C.side)/2^(lv k) := by
  have h := radialDepthRadius_anti hdepth
  have he (n : ℕ) : radialDepthRadius n = 1/(2:ℝ)^n := by
    rw [radialDepthRadius,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  rw [he N,he (lv k)] at h
  rw [he N,add_div]
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  rw [show 2/(2:ℝ)^(lv k) = 2*(1/(2:ℝ)^(lv k)) by ring]
  exact add_le_add_right hh (L*C.side/2^(lv k))

/-- Transfer the compact actual Hilbert collar bound to the physical
half-open max-norm source coordinates. -/
theorem radialGridDirection_actual_lipschitz {d : ℕ}
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) {O K : Set (E × E)}
    (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O) (hn : ∀ p ∈ O, Log p ≠ 0)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hKO : K ⊆ O)
    (P Z : Set E) (hPZ : P ×ˢ Z ⊆ K)
    (hC : ∀ z ∈ C.carrier, coord.symm z ∈ Z) :
    ∃ L ≥ (0:ℝ), ∀ p : E, ∀ z ∈ C.carrier, ∀ z' ∈ C.carrier,
      dist (radialLogBoxBorel Log O P (p,coord.symm z))
        (radialLogBoxBorel Log O P (p,coord.symm z')) ≤ L*dist z z' := by
  obtain ⟨A,hA,h⟩ := radialLogBoxBorel_uniform_lipschitz Log hO hLog hn hK hcK hKO P Z hPZ
  refine ⟨A*‖coord.symm.toContinuousLinearMap‖,by positivity,fun p z hz z' hz' => ?_⟩
  calc
    _ ≤ A*dist (coord.symm z) (coord.symm z') := h p _ (hC z hz) _ (hC z' hz')
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA.le
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact ContinuousLinearMap.le_opNorm coord.symm.toContinuousLinearMap _

end
end Falconer
