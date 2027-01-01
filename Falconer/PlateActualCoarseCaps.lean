import Falconer.PlateActualGridBand
import Falconer.PlateStageStart
import Falconer.PlateTransverseEvents

/-! The actual delayed finite grid tables built from the normalized Log
band give the requested all-radius two-orientation caps on the same
coarse relation. The geometric deletion payments, which guarantee
positive limiting mass, are deliberately separate. -/
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {d e : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def plateGridScaleBand (C : FrostmanCube d)
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E) (M L : ℝ) (k : ℕ)
    (n : ℕ) (a : PlateAddr d)
    (H : {H : Submodule ℝ E // Module.finrank ℝ H = k}) : Set (Fin e → ℝ) :=
  plateGridRepBand C Log M L n a H.1

theorem plateGrid_scale_eq (n : ℕ) : (1:ℝ)/2^n = plateScale n := by
  unfold plateScale
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]

theorem plateGrid_start_slack (start j : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hj : j ≤ start) : 1 ≤ (2:ℝ)^(b*start)*(plateScale j)^b := by
  unfold plateScale
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_zero (2:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ start by exact_mod_cast hj) hb
  nlinarith

def plateGridActualDelayed (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : (Fin d → ℝ) × (Fin e → ℝ) → E)
    (revLog : (Fin e → ℝ) × (Fin d → ℝ) → E)
    (M L M' L' : ℝ) (k start : ℕ) (b : ℝ) :
    (n : ℕ) → {T : Finset (PlateAddr d × PlateAddr e) // plateDepth n T} :=
  plateDelayedSeq C D μ ν (plateGridScaleBand C Log M L k)
    (plateGridScaleBand D revLog M' L' k) (fun n => (plateScale n)^b)
    (fun n => by unfold plateScale; positivity) start

/-- Both original fibre masses satisfy the actual coarse bound at all
radii between 2^-N and 1. Before the start depth, absorb the trivial
probability bound using one fixed constant, not an N-dependent loss. -/
theorem plateGrid_actual_coarse_caps (C : FrostmanCube d) (D : FrostmanCube e)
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
    (k start : ℕ) {b ω : ℝ} (hb : 0 ≤ b) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (N : ℕ) {u : ℝ} (hlo : plateScale N ≤ u) (hhi : u ≤ 1) :
    let T := fun n => (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b n).1
    let G := plateCoarseSet C D T ω N
    (∀ x ∈ C.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      ν ({y | (x,y) ∈ G} ∩ plateGridDirectionBand Log x H.1 u) ≤
        ENNReal.ofReal ((2:ℝ)^(b*start)*(2:ℝ)^b*u^(ω*b))) ∧
    (∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      μ ({x | (x,y) ∈ G} ∩ plateGridDirectionBand revLog y H.1 u) ≤
        ENNReal.ofReal ((2:ℝ)^(b*start)*(2:ℝ)^b*u^(ω*b))) := by
  let band := plateGridScaleBand C Log M L k
  let revBand := plateGridScaleBand D revLog M' L' k
  let τ := fun n => (plateScale n)^b
  have hτ (n : ℕ) : 0 < τ n := by dsimp [τ,plateScale]; positivity
  let T := fun n => (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b n).1
  let K : ℝ := (2:ℝ)^(b*start)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hanti : Antitone (fun j => plateTableSet C D (T j)) :=
    plateDelayedSet_antitone C D μ ν band revBand τ hτ start
  have hd (j : ℕ) : plateDepth j (T j) :=
    (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b j).2
  have hrows (j : ℕ) (hj : start < j) :
      (∀ a H, ν (plateRowSet D (T j) a ∩ band j a H) ≤ ENNReal.ofReal (τ j)) ∧
      (∀ a H, μ (plateRowSet C (plateSwap (T j)) a ∩ revBand j a H) ≤ ENNReal.ofReal (τ j)) := by
    cases j with
    | zero => omega
    | succ j =>
      exact plateDelayedSeq_bands C D μ ν band revBand τ hτ start j (by omega)
  constructor
  · intro x hx H
    let F := fun j r => (ν ({y | (x,y) ∈ plateTableSet C D (T j)} ∩ plateGridDirectionBand Log x H.1 r)).toReal
    have hplate (j : ℕ) : F j (plateScale j) ≤ K*(plateScale j)^b := by
      by_cases hj : j ≤ start
      · have h : F j (plateScale j) ≤ 1 := by
          exact (ENNReal.toReal_mono (by simp : ν univ ≠ ⊤) (measure_mono (subset_univ _))).trans_eq (by simp)
        exact h.trans (plateGrid_start_slack start j hb hj)
      · have hh := plateGrid_table_direction C D Log ν hL hM hLip k j (T j) (hd j) (hrows j (by omega)).1 x hx H
        rw [plateGrid_scale_eq] at hh
        have hh' := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hh
        rw [ENNReal.toReal_ofReal (hτ j).le] at hh'
        have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
        exact hh'.trans (by dsimp [τ]; nlinarith [show 0 ≤ (plateScale j)^b by unfold plateScale; positivity])
    have hresult := plate_coarse_all_radius F
      (fun {i j r} hij => ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (fun _ hy => ⟨hanti hij hy.1,hy.2⟩)))
      (fun {j r s} hrs => ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (fun _ hy => ⟨hy.1,le_trans hy.2 hrs⟩)))
      hω hω1 hb hK hplate N hlo hhi
    change ν ({y | (x,y) ∈ plateTableSet C D (T (plateCoarseDepth ω N))} ∩ plateGridDirectionBand Log x H.1 u) ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hresult
  · intro y hy H
    let F := fun j r => (μ ({x | (x,y) ∈ plateTableSet C D (T j)} ∩ plateGridDirectionBand revLog y H.1 r)).toReal
    have hplate (j : ℕ) : F j (plateScale j) ≤ K*(plateScale j)^b := by
      by_cases hj : j ≤ start
      · have h : F j (plateScale j) ≤ 1 := by
          exact (ENNReal.toReal_mono (by simp : μ univ ≠ ⊤) (measure_mono (subset_univ _))).trans_eq (by simp)
        exact h.trans (plateGrid_start_slack start j hb hj)
      · have hh := plateGrid_table_direction D C revLog μ hL' hM' hLip' k j (plateSwap (T j)) (plateSwap_depth (hd j)) (hrows j (by omega)).2 y hy H
        rw [plateGrid_scale_eq] at hh
        rw [← plateTable_swap_preimage C D (T j)] at hh
        have hh' := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hh
        rw [ENNReal.toReal_ofReal (hτ j).le] at hh'
        have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
        exact hh'.trans (by dsimp [τ]; nlinarith [show 0 ≤ (plateScale j)^b by unfold plateScale; positivity])
    have hresult := plate_coarse_all_radius F
      (fun {i j r} hij => ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (fun _ hy => ⟨hanti hij hy.1,hy.2⟩)))
      (fun {j r s} hrs => ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (fun _ hy => ⟨hy.1,le_trans hy.2 hrs⟩)))
      hω hω1 hb hK hplate N hlo hhi
    change μ ({x | (x,y) ∈ plateTableSet C D (T (plateCoarseDepth ω N))} ∩ plateGridDirectionBand revLog y H.1 u) ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hresult

end
end FrostmanCube
end Falconer
