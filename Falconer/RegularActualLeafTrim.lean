import Falconer.FrostmanGridLevel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Physical terminal-cell count and original measure trimming on an actual
half-open dyadic frontier. No assumption of equal or normalized leaf mass. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ}

private theorem trim_carrier_measurable (C : FrostmanCube d) : MeasurableSet C.carrier := by
  have h : C.carrier = ⋂ i : Fin d, (fun x : Fin d → ℝ => x i) ⁻¹' Ico (C.origin i) (C.origin i + C.side) := by
    ext x
    simp [carrier]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico

theorem frontier_card_exact (n : ℕ) (p : List (Fin d → Bool)) :
    (frontier n p).card = 2^(d*n) := by
  classical
  induction n generalizing p with
  | zero => simp [frontier]
  | succ n ih =>
    rw [frontier, Finset.card_biUnion]
    · simp [ih, children, Fintype.card_fun, Nat.mul_succ, pow_add, mul_comm]
    · intro a ha b hb hab
      change Disjoint (frontier n a) (frontier n b)
      rw [Finset.disjoint_left]
      intro q hqa hqb
      obtain ⟨a',rfl⟩ := mem_children.mp ha
      obtain ⟨b',rfl⟩ := mem_children.mp hb
      obtain ⟨ta,_,he⟩ := (frontier_spec n).mp hqa
      obtain ⟨tb,_,hf⟩ := (frontier_spec n).mp hqb
      have hh : p ++ (a' :: ta) = p ++ (b' :: tb) := by
        rw [he] at hf
        simpa [List.append_assoc] using hf
      have hhead := congrArg List.head? (List.append_cancel_left hh)
      simp at hhead
      exact hab (by rw [hhead])

theorem frontier_physical_union (C : FrostmanCube d) (n : ℕ) (p : List (Fin d → Bool)) :
    (⋃ q ∈ frontier n p, (C.descend q).carrier) = (C.descend p).carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨t,ht,rfl⟩ := (frontier_spec n).mp hq
    rw [descend_append] at hx
    exact (C.descend p).descend_subset t hx
  · intro hx
    obtain ⟨t,ht,hxt⟩ := (C.descend p).exists_descend hx n
    refine mem_iUnion₂.mpr ⟨p++t,(frontier_spec n).mpr ⟨t,ht,rfl⟩,?_⟩
    rwa [descend_append]

theorem frontier_physical_disjoint (C : FrostmanCube d) (n : ℕ) (p : List (Fin d → Bool))
    (s : Finset (List (Fin d → Bool))) (hs : s ⊆ frontier n p) :
    (↑s : Set (List (Fin d → Bool))).PairwiseDisjoint (fun q => (C.descend q).carrier) := by
  intro a ha b hb hab
  change Disjoint (C.descend a).carrier (C.descend b).carrier
  rw [Set.disjoint_left]
  intro x hxa hxb
  apply hab
  obtain ⟨ta,hta,he⟩ := (frontier_spec n).mp (hs ha)
  obtain ⟨tb,htb,hf⟩ := (frontier_spec n).mp (hs hb)
  apply C.descend_eq_of_mem _ _ _ hxa hxb
  simp [he,hf,hta,htb]

theorem frontier_physical_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (n : ℕ) (p : List (Fin d → Bool)) :
    μ (C.descend p).carrier = ∑ q ∈ frontier n p, μ (C.descend q).carrier := by
  rw [← C.frontier_physical_union n p]
  exact measure_biUnion_finset (C.frontier_physical_disjoint n p _ (Finset.Subset.rfl))
    (fun q _ => trim_carrier_measurable (C.descend q))

def frontierLightLeaves (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (n : ℕ) (p : List (Fin d → Bool)) : Finset (List (Fin d → Bool)) :=
  (frontier n p).filter (fun q => μ (C.descend q).carrier <
    ENNReal.ofReal (((2:ℝ)^n) ^ (-(d:ℝ)-2)))

theorem frontier_light_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (n : ℕ) (p : List (Fin d → Bool)) :
    μ (⋃ q ∈ C.frontierLightLeaves μ n p, (C.descend q).carrier) ≤
      ENNReal.ofReal (((2:ℝ)^n)^(-2:ℝ)) := by
  classical
  let R : ℝ := (2:ℝ)^n
  have hR : 0 < R := by positivity
  change _ ≤ ENNReal.ofReal (R ^ (-2:ℝ))
  have hcard : (↑(frontier n p).card : ℝ≥0∞) = ENNReal.ofReal (R^(d:ℝ)) := by
    rw [frontier_card_exact, Real.rpow_natCast, show R^d = ((2:ℝ)^(d*n)) from by
      dsimp [R]; rw [← pow_mul, Nat.mul_comm]]
    rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  calc
    _ ≤ ∑ q ∈ C.frontierLightLeaves μ n p, μ (C.descend q).carrier := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ C.frontierLightLeaves μ n p, ENNReal.ofReal (R^(-(d:ℝ)-2)) :=
      Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
    _ = (↑(C.frontierLightLeaves μ n p).card : ℝ≥0∞)*ENNReal.ofReal (R^(-(d:ℝ)-2)) := by simp [nsmul_eq_mul]
    _ ≤ (↑(frontier n p).card : ℝ≥0∞)*ENNReal.ofReal (R^(-(d:ℝ)-2)) := by
      apply mul_le_mul_right'
      exact_mod_cast Finset.card_filter_le (frontier n p) _
    _ = _ := by rw [hcard, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR]; congr 1; congr 1; ring

/-- Retaining the heavy cells removes only the light union from the
original parent; boundaries are assigned uniquely by the half-open grid. -/
theorem frontier_heavy_complement (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (n : ℕ) (p : List (Fin d → Bool)) :
    (C.descend p).carrier \
        (⋃ q ∈ (frontier n p) \ C.frontierLightLeaves μ n p, (C.descend q).carrier) =
      ⋃ q ∈ C.frontierLightLeaves μ n p, (C.descend q).carrier := by
  classical
  have hl : C.frontierLightLeaves μ n p ⊆ frontier n p := Finset.filter_subset _ _
  have hd := C.frontier_physical_disjoint n p (frontier n p) Finset.Subset.rfl
  ext x
  constructor
  · intro hx
    have hmem : x ∈ ⋃ q ∈ frontier n p, (C.descend q).carrier := by
      rw [C.frontier_physical_union]
      exact hx.1
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hmem
    by_cases hq' : q ∈ C.frontierLightLeaves μ n p
    · exact mem_iUnion₂.mpr ⟨q,hq',hxq⟩
    · exact False.elim (hx.2 (mem_iUnion₂.mpr ⟨q,Finset.mem_sdiff.mpr ⟨hq,hq'⟩,hxq⟩))
  · intro hx
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx
    refine ⟨?_,?_⟩
    · rw [← C.frontier_physical_union n p]
      exact mem_iUnion₂.mpr ⟨q,hl hq,hxq⟩
    · intro h
      obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp h
      have ha' := Finset.mem_sdiff.mp ha
      have hne : q ≠ a := fun he => ha'.2 (he ▸ hq)
      exact (Set.disjoint_left.mp (hd (hl hq) ha'.1 hne)) hxq hxa

theorem frontier_heavy_deletion (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (n : ℕ) (p : List (Fin d → Bool)) :
    μ ((C.descend p).carrier \
        (⋃ q ∈ (frontier n p) \ C.frontierLightLeaves μ n p, (C.descend q).carrier)) ≤
      ENNReal.ofReal (((2:ℝ)^n)^(-2:ℝ)) := by
  classical
  rw [C.frontier_heavy_complement μ n p]
  exact C.frontier_light_mass μ n p

end
end FrostmanCube
end Falconer
