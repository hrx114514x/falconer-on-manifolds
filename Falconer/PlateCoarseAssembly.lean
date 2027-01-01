import Falconer.PlateGridTable
import Falconer.PlateNestedLimit
import Falconer.PlateStageTail

/-! Assemble the actual coarse dyadic relation from stage tables and
the verified tail and all-radius inequalities. The geometric stage
deletion bounds are still inputs; no fine cap law is assumed. -/
namespace Falconer
namespace FrostmanCube
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d e : ℕ}

def plateCoarseSet (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e)) (ω : ℝ) (N : ℕ) :
    Set ((Fin d → ℝ) × (Fin e → ℝ)) := plateTableSet C D (T (plateCoarseDepth ω N))

theorem plateCoarseDepth_mono {ω : ℝ} (hω : 0 ≤ ω) :
    Monotone (plateCoarseDepth ω) := by
  intro i j hij
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hω)

theorem plateCoarseSet_antitone (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e)) (ω : ℝ) (hω : 0 ≤ ω)
    (href : ∀ j, T (j+1) ⊆ plateRefine (T j) 1) :
    Antitone (plateCoarseSet C D T ω) :=
  fun _ _ h => plateTable_antitone C D T href (plateCoarseDepth_mono hω h)

theorem plateCoarseDepth_unbounded {ω : ℝ} (hω : 0 < ω) (j : ℕ) :
    ∃ N : ℕ, j ≤ plateCoarseDepth ω N := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((j:ℝ)/ω)
  refine ⟨N,?_⟩
  apply Nat.le_floor
  have h := (div_le_iff₀ hω).mp hN
  simpa [mul_comm] using h

theorem plateCoarseSet_limit (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e)) (ω : ℝ) (hω : 0 < ω)
    (href : ∀ j, T (j+1) ⊆ plateRefine (T j) 1) :
    (⋂ N, plateCoarseSet C D T ω N) = ⋂ j, plateTableSet C D (T j) := by
  ext p
  simp only [mem_iInter]
  constructor
  · intro hp j
    obtain ⟨N,hN⟩ := plateCoarseDepth_unbounded hω j
    exact plateTable_antitone C D T href hN (hp N)
  · intro hp N
    exact hp (plateCoarseDepth ω N)

theorem plateCoarseSet_row_count (T : ℕ → Finset (PlateAddr d × PlateAddr e))
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hdepth : ∀ j, plateDepth j (T j)) (N : ℕ) :
    (((T (plateCoarseDepth ω N)).image Prod.fst).card : ℝ) ≤ (2:ℝ)^((d:ℝ)*ω*N) := by
  have h := plateTable_rows_card (T (plateCoarseDepth ω N)) _ (hdepth _)
  have hc : (((T (plateCoarseDepth ω N)).image Prod.fst).card : ℝ) ≤
      (2:ℝ)^(d*plateCoarseDepth ω N : ℕ) := by exact_mod_cast h
  apply hc.trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hd := (plate_coarse_depth_bounds hω hω1 N).2.2
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) d)]

theorem plateCoarseSet_tail (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e))
    (href : ∀ j, T (j+1) ⊆ plateRefine (T j) 1)
    (μ : Measure ((Fin d → ℝ) × (Fin e → ℝ))) (ω : ℝ)
    (hω : 0 < ω) (L : ℕ → ℝ≥0∞)
    (hL : ∀ j, μ (plateTableSet C D (T j) \ plateTableSet C D (T (j+1))) ≤ L j)
    (N : ℕ) :
    μ (plateCoarseSet C D T ω N \ (⋂ n, plateCoarseSet C D T ω n)) ≤
      ∑' n : ℕ, L (plateCoarseDepth ω N + n) := by
  rw [plateCoarseSet_limit C D T ω hω href]
  exact plate_nested_tail_bound μ _ (plateTable_antitone C D T href) L hL _

theorem plateCoarseSet_positive_limit (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e))
    (href : ∀ j, T (j+1) ⊆ plateRefine (T j) 1)
    (μ : Measure ((Fin d → ℝ) × (Fin e → ℝ))) (ω : ℝ)
    (hω : 0 < ω) (L : ℕ → ℝ≥0∞)
    (hL : ∀ j, μ (plateTableSet C D (T j) \ plateTableSet C D (T (j+1))) ≤ L j)
    (j : ℕ) (M : ℝ≥0∞) (hfin : (∑' n : ℕ, L (j+n)) ≠ ⊤)
    (hM : M + ∑' n : ℕ, L (j+n) ≤ μ (plateTableSet C D (T j))) :
    M ≤ μ (⋂ n, plateCoarseSet C D T ω n) := by
  rw [plateCoarseSet_limit C D T ω hω href]
  exact plate_nested_limit_mass_lower μ _ (plateTable_antitone C D T href)
    (fun j => plateTableSet_measurable C D (T j)) L hL j M hfin hM

/-- Geometric late-stage payment gives the explicit power-small excess
of the actual coarse table over its positive limiting relation. -/
theorem plateCoarseSet_power_tail (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e))
    (href : ∀ j, T (j+1) ⊆ plateRefine (T j) 1)
    (μ : Measure ((Fin d → ℝ) × (Fin e → ℝ))) (ω c : ℝ)
    (hω : 0 < ω) (hc : 0 < c) (K : ℝ≥0∞) (j₀ N : ℕ)
    (hN : j₀ ≤ plateCoarseDepth ω N)
    (hL : ∀ j, j₀ ≤ j →
      μ (plateTableSet C D (T j) \ plateTableSet C D (T (j+1))) ≤
        K * (ENNReal.ofReal ((2:ℝ)^(-c)))^j) :
    μ (plateCoarseSet C D T ω N \ (⋂ n, plateCoarseSet C D T ω n)) ≤
      K * ENNReal.ofReal ((2:ℝ)^c*(plateScale N)^(ω*c)) *
        (1-ENNReal.ofReal ((2:ℝ)^(-c)))⁻¹ := by
  rw [plateCoarseSet_limit C D T ω hω href]
  let j := plateCoarseDepth ω N
  let q := ENNReal.ofReal ((2:ℝ)^(-c))
  have htail : μ (plateCoarseSet C D T ω N \ (⋂ n, plateTableSet C D (T n))) ≤
      K*q^j*(1-q)⁻¹ := by
    rw [plateCoarseSet,plate_nested_tail_set _ (plateTable_antitone C D T href)]
    exact plate_geometric_measure_tail μ (fun k => plateTableSet C D (T k) \
      plateTableSet C D (T (k+1))) K q j (fun n => hL _ (hN.trans (Nat.le_add_right j n)))
  apply htail.trans
  apply mul_le_mul_right'
  apply mul_le_mul_left'
  have hq : q^j = ENNReal.ofReal ((plateScale j)^c) := by
    dsimp [q]
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,plateScale,
      ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  rw [hq]
  exact ENNReal.ofReal_le_ofReal (plate_coarse_tail hω.le hc.le N)

/-- Uniform actual plate section bound at every radius above the original
finest scale, on the same coarse retained relations. -/
theorem plateCoarseSet_allRadius (C : FrostmanCube d) (D : FrostmanCube e)
    (T : ℕ → Finset (PlateAddr d × PlateAddr e))
    (href : ∀ j, T (j+1) ⊆ plateRefine (T j) 1)
    (ν : Measure (Fin e → ℝ)) [IsFiniteMeasure ν] (x : Fin d → ℝ)
    (band : ℝ → Set (Fin e → ℝ)) (hband : Monotone band)
    {ω b K u : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hplate : ∀ j, (ν ({y | (x,y) ∈ plateTableSet C D (T j)} ∩ band (plateScale j))).toReal ≤
      K*(plateScale j)^b) (N : ℕ) (hlo : plateScale N ≤ u) (hhi : u ≤ 1) :
    (ν ({y | (x,y) ∈ plateCoarseSet C D T ω N} ∩ band u)).toReal ≤
      K*(2:ℝ)^b*u^(ω*b) := by
  apply plate_coarse_all_radius (fun j u => (ν ({y | (x,y) ∈ plateTableSet C D (T j)} ∩ band u)).toReal)
    _ _ hω hω1 hb hK hplate N hlo hhi
  · intro i j v hij
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro y hy
    exact ⟨plateTable_antitone C D T href hij hy.1,hy.2⟩
  · intro j v w hvw
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact measure_mono (inter_subset_inter_right _ (hband hvw))

end
end FrostmanCube
end Falconer
