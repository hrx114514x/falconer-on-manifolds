import Mathlib

open MeasureTheory Set Function
open scoped ENNReal BigOperators

namespace Falconer
namespace TranslatedBinCollision

noncomputable def binIndex (ε s : ℝ) : ℤ := ⌊s / ε⌋

def bin (ε : ℝ) (k : ℤ) : Set ℝ := {s | binIndex ε s = k}

theorem mem_bin_iff {ε s : ℝ} {k : ℤ} (hε : 0 < ε) :
    s ∈ bin ε k ↔ (k : ℝ) * ε ≤ s ∧ s < ((k : ℝ) + 1) * ε := by
  change ⌊s / ε⌋ = k ↔ _
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(le_div_iff₀ hε).mp h₁, (div_lt_iff₀ hε).mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(le_div_iff₀ hε).mpr h₁, (div_lt_iff₀ hε).mpr h₂⟩

theorem bin_eq_Ico {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    bin ε k = Ico ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) := by
  ext s
  exact mem_bin_iff hε

theorem measurableSet_bin {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    MeasurableSet (bin ε k) := by
  rw [bin_eq_Ico hε]
  exact measurableSet_Ico

theorem bin_disjoint {ε : ℝ} {k l : ℤ} (h : k ≠ l) :
    Disjoint (bin ε k) (bin ε l) := by
  rw [Set.disjoint_left]
  intro s hs ht
  exact h (hs.symm.trans ht)

theorem bin_cover (ε : ℝ) : (⋃ k : ℤ, bin ε k) = univ := by
  ext s
  simp [bin]

theorem same_bin_distance {ε s t : ℝ} {k : ℤ} (hε : 0 < ε)
    (hs : s ∈ bin ε k) (ht : t ∈ bin ε k) : |s - t| < ε := by
  obtain ⟨hs₁, hs₂⟩ := (mem_bin_iff hε).mp hs
  obtain ⟨ht₁, ht₂⟩ := (mem_bin_iff hε).mp ht
  rw [abs_lt]
  constructor <;> linarith

noncomputable def offsets (C : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈C⌉ - 1) (⌈C⌉ + 1)

theorem translatedOffset_mem {ε C s t a : ℝ} (hε : 0 < ε) (_hC : 0 ≤ C)
    (h : |s - t - a| ≤ C * ε) :
    binIndex ε s - binIndex ε t - binIndex ε a ∈ offsets C := by
  rw [offsets, Finset.mem_Icc]
  have h' : |s / ε - t / ε - a / ε| ≤ C := by
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hε]
    exact (div_le_iff₀ hε).2 h
  have hs₁ := Int.floor_le (s / ε)
  have hs₂ := Int.lt_floor_add_one (s / ε)
  have ht₁ := Int.floor_le (t / ε)
  have ht₂ := Int.lt_floor_add_one (t / ε)
  have ha₁ := Int.floor_le (a / ε)
  have ha₂ := Int.lt_floor_add_one (a / ε)
  have hc := Int.le_ceil C
  rw [abs_le] at h'
  have hu : (⌊s / ε⌋ : ℝ) - (⌊t / ε⌋ : ℝ) - (⌊a / ε⌋ : ℝ) <
      (⌈C⌉ : ℝ) + 2 := by linarith
  have hl : -(⌈C⌉ : ℝ) - 1 <
      (⌊s / ε⌋ : ℝ) - (⌊t / ε⌋ : ℝ) - (⌊a / ε⌋ : ℝ) := by linarith
  have hu' : ⌊s / ε⌋ - ⌊t / ε⌋ - ⌊a / ε⌋ < ⌈C⌉ + 2 := by exact_mod_cast hu
  have hl' : -⌈C⌉ - 1 < ⌊s / ε⌋ - ⌊t / ε⌋ - ⌊a / ε⌋ := by exact_mod_cast hl
  unfold binIndex
  omega

theorem offsets_card (C : ℝ) (_hC : 0 ≤ C) :
    (offsets C).card = (2 * ⌈C⌉ + 3).toNat := by
  rw [offsets, Int.card_Icc]
  congr 1
  omega

def mass (μ : Measure ℝ) (ε : ℝ) (k : ℤ) : ℝ≥0∞ := μ (bin ε k)

def collision (ε C a : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 - p.2 - a| ≤ C * ε}

theorem measurableSet_collision (ε C a : ℝ) : MeasurableSet (collision ε C a) := by
  exact (isClosed_le (by fun_prop : Continuous (fun p : ℝ × ℝ => |p.1 - p.2 - a|)) continuous_const).measurableSet

def binPair (ε : ℝ) (k j : ℤ) : Set (ℝ × ℝ) :=
  bin ε (k+j) ×ˢ bin ε k

theorem binPair_disjoint {ε : ℝ} {k l j : ℤ} (h : k ≠ l) :
    Disjoint (binPair ε k j) (binPair ε l j) := by
  rw [Set.disjoint_left]
  intro p hp hq
  exact h (hp.2.symm.trans hq.2)

theorem binPair_measurableSet {ε : ℝ} (hε : 0 < ε) (k j : ℤ) :
    MeasurableSet (binPair ε k j) :=
  (measurableSet_bin hε (k+j)).prod (measurableSet_bin hε k)

theorem collision_subset_union {ε C a : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    collision ε C a ⊆ ⋃ j ∈ offsets C, ⋃ k : ℤ, binPair ε k (binIndex ε a+j) := by
  intro p hp
  have hj := translatedOffset_mem hε hC hp
  refine mem_iUnion.2 ⟨binIndex ε p.1 - binIndex ε p.2 - binIndex ε a, ?_⟩
  refine mem_iUnion.2 ⟨hj, ?_⟩
  refine mem_iUnion.2 ⟨binIndex ε p.2, ?_⟩
  constructor
  · change binIndex ε p.1 = binIndex ε p.2 +
      (binIndex ε a + (binIndex ε p.1 - binIndex ε p.2 - binIndex ε a))
    omega
  · rfl

theorem offset_pair_mass {ε : ℝ} (hε : 0 < ε)
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (j : ℤ) :
    (μ.prod ν) (⋃ k : ℤ, binPair ε k j) =
      ∑' k : ℤ, mass μ ε (k+j) * mass ν ε k := by
  rw [measure_iUnion]
  · congr 1
    funext k
    rw [binPair, Measure.prod_prod]
    rfl
  · intro k l hkl
    exact binPair_disjoint hkl
  · exact fun k => binPair_measurableSet hε k j

theorem self_bin_mass_le {ε : ℝ} (hε : 0 < ε)
    (μ : Measure ℝ) [SFinite μ] :
    (∑' k : ℤ, mass μ ε k * mass μ ε k) ≤ (μ.prod μ) (collision ε 1 0) := by
  have hh := offset_pair_mass hε μ μ 0
  simp only [add_zero] at hh
  rw [← hh]
  apply measure_mono
  intro p hp
  obtain ⟨k, hk⟩ := mem_iUnion.mp hp
  have h := same_bin_distance hε (show p.1 ∈ bin ε k from by simpa [binPair] using hk.1) hk.2
  simpa [collision] using le_of_lt h


theorem offset_cauchy_schwarz (m n : ℤ → ℝ≥0∞) (j : ℤ) :
    (∑' k : ℤ, m (k+j) * n k) ≤
      (∑' k : ℤ, m k * m k) ^ (1/2 : ℝ) *
      (∑' k : ℤ, n k * n k) ^ (1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ)
    Real.HolderConjugate.two_two
    (f := fun k => m (k+j)) (g := n)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simp only [Pi.mul_apply, lintegral_count, ENNReal.rpow_two, pow_two] at h
  rw [show (∑' k : ℤ, m (k+j) * m (k+j)) =
       (∑' k : ℤ, m k * m k) from (Equiv.addRight j).tsum_eq (fun k => m k * m k)] at h
  exact h

theorem collision_cross_bound {ε C a : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.prod ν) (collision ε C a) ≤
      ((2 * ⌈C⌉ + 3).toNat : ℝ≥0∞) *
      (((μ.prod μ) (collision ε 1 0)) ^ (1/2 : ℝ) *
        ((ν.prod ν) (collision ε 1 0)) ^ (1/2 : ℝ)) := by
  calc
    _ ≤ (μ.prod ν) (⋃ j ∈ offsets C, ⋃ k : ℤ, binPair ε k (binIndex ε a+j)) :=
      measure_mono (collision_subset_union hε hC)
    _ ≤ ∑ j ∈ offsets C, (μ.prod ν) (⋃ k : ℤ, binPair ε k (binIndex ε a+j)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ offsets C,
        (((μ.prod μ) (collision ε 1 0)) ^ (1/2 : ℝ) *
        ((ν.prod ν) (collision ε 1 0)) ^ (1/2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [offset_pair_mass hε]
      refine (offset_cauchy_schwarz _ _ _).trans ?_
      exact mul_le_mul' (ENNReal.rpow_le_rpow (self_bin_mass_le hε μ) (by norm_num))
        (ENNReal.rpow_le_rpow (self_bin_mass_le hε ν) (by norm_num))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, offsets_card C hC]


/-- Collision inequality for actual measurable pushforward profiles, with no
absolute continuity required. -/
theorem collision_pushforward_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ε C a : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (g : β → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν) (Prod.map f g ⁻¹' collision ε C a) ≤
      ((2 * ⌈C⌉ + 3).toNat : ℝ≥0∞) *
      (((μ.prod μ) (Prod.map f f ⁻¹' collision ε 1 0)) ^ (1/2 : ℝ) *
        ((ν.prod ν) (Prod.map g g ⁻¹' collision ε 1 0)) ^ (1/2 : ℝ)) := by
  have h := collision_cross_bound (a := a) hε hC (μ.map f) (ν.map g)
  rwa [Measure.map_prod_map μ ν hf hg, Measure.map_apply (hf.prodMap hg) (measurableSet_collision ..),
    Measure.map_prod_map μ μ hf hf, Measure.map_apply (hf.prodMap hf) (measurableSet_collision ..),
    Measure.map_prod_map ν ν hg hg, Measure.map_apply (hg.prodMap hg) (measurableSet_collision ..)] at h

noncomputable def offsetWeight (j : ℤ) : ℝ :=
  1 / (max 1 |(j : ℝ)|)^2

noncomputable def collisionKernel (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / (1 + |p.1-p.2|/ε)^2

theorem offsetWeight_nonneg (j : ℤ) : 0 ≤ offsetWeight j := by
  unfold offsetWeight
  positivity

theorem kernel_le_offsetWeight {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    collisionKernel ε (s,t) ≤ offsetWeight (binIndex ε s - binIndex ε t) := by
  unfold collisionKernel offsetWeight binIndex
  push_cast
  have hs₁ := Int.floor_le (s / ε)
  have hs₂ := Int.lt_floor_add_one (s / ε)
  have ht₁ := Int.floor_le (t / ε)
  have ht₂ := Int.lt_floor_add_one (t / ε)
  have h₁ : |(⌊s / ε⌋ : ℝ) - (⌊t / ε⌋ : ℝ)| ≤
      1 + |s-t|/ε := by
    have he : |s-t|/ε = |s/ε-t/ε| := by rw [← sub_div, abs_div, abs_of_pos hε]
    rw [he]
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (s/ε-t/ε), neg_le_abs (s/ε-t/ε)]
  apply one_div_le_one_div_of_le
  · have : 1 ≤ max 1 |(⌊s / ε⌋ : ℝ) - (⌊t / ε⌋ : ℝ)| := le_max_left _ _
    positivity
  · gcongr
    exact max_le (by linarith [div_nonneg (abs_nonneg (s-t)) hε.le]) h₁

theorem offsetWeight_nat_bound (n : ℕ) :
    offsetWeight (n : ℤ) ≤ 4 * (1 / |(n : ℝ) + 1| ^ (2 : ℝ)) := by
  unfold offsetWeight
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by positivity), Real.rpow_two]
  have h₀ : (1 : ℝ) ≤ max (1 : ℝ) (n : ℝ) := le_max_left _ _
  have h₁ : (n : ℝ) ≤ max (1 : ℝ) (n : ℝ) := le_max_right _ _
  have h₂ : (n : ℝ) + 1 ≤ 2 * max (1 : ℝ) (n : ℝ) := by linarith
  have h₃ : ((n : ℝ) + 1)^2 ≤ (2 * max (1 : ℝ) (n : ℝ))^2 := by gcongr
  have h₄ : 0 < max (1 : ℝ) n := by linarith
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

theorem offsetWeight_neg (j : ℤ) : offsetWeight (-j) = offsetWeight j := by
  simp [offsetWeight]

theorem summable_offsetWeight : Summable offsetWeight := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun n : ℕ => 4 * (1 / |(n : ℝ) + 1| ^ (2 : ℝ))) :=
    ((Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)).mul_left 4
  have hp : Summable (fun n : ℕ => offsetWeight n) :=
    Summable.of_nonneg_of_le (fun n => offsetWeight_nonneg n) offsetWeight_nat_bound h
  exact ⟨hp, by simpa only [offsetWeight_neg] using hp⟩

def offsetSet (ε : ℝ) (j : ℤ) : Set (ℝ × ℝ) := ⋃ k : ℤ, binPair ε k j

theorem mem_offsetSet_iff {ε : ℝ} {p : ℝ × ℝ} {j : ℤ} :
    p ∈ offsetSet ε j ↔ binIndex ε p.1 - binIndex ε p.2 = j := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    have h₁ : binIndex ε p.1 = k + j := hk.1
    have h₂ : binIndex ε p.2 = k := hk.2
    omega
  · intro h
    refine mem_iUnion.mpr ⟨binIndex ε p.2, ?_⟩
    constructor
    · change binIndex ε p.1 = binIndex ε p.2 + j
      omega
    · rfl

theorem offsetSet_cover (ε : ℝ) : (⋃ j : ℤ, offsetSet ε j) = univ := by
  ext p
  simp [mem_offsetSet_iff]

theorem offsetSet_disjoint (ε : ℝ) : Pairwise (Disjoint on offsetSet ε) := by
  intro i j hij
  change Disjoint (offsetSet ε i) (offsetSet ε j)
  rw [Set.disjoint_left]
  intro p hi hj
  exact hij ((mem_offsetSet_iff.mp hi).symm.trans (mem_offsetSet_iff.mp hj))

theorem measurableSet_offsetSet {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    MeasurableSet (offsetSet ε j) :=
  MeasurableSet.iUnion (fun k => binPair_measurableSet hε k j)

theorem kernel_integral_bound {ε : ℝ} (hε : 0 < ε)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫⁻ p, ENNReal.ofReal (collisionKernel ε p) ∂(μ.prod ν)) ≤
      ENNReal.ofReal (∑' j : ℤ, offsetWeight j) *
      (((μ.prod μ) (collision ε 1 0)) ^ (1/2 : ℝ) *
       ((ν.prod ν) (collision ε 1 0)) ^ (1/2 : ℝ)) := by
  have hpartition := lintegral_iUnion (μ := μ.prod ν) (measurableSet_offsetSet hε)
    (offsetSet_disjoint ε) (fun p => ENNReal.ofReal (collisionKernel ε p))
  rw [offsetSet_cover, Measure.restrict_univ] at hpartition
  rw [hpartition, ENNReal.ofReal_tsum_of_nonneg offsetWeight_nonneg summable_offsetWeight,
    ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro j
  calc
    _ ≤ ∫⁻ p in offsetSet ε j, ENNReal.ofReal (offsetWeight j) ∂(μ.prod ν) := by
      apply setLIntegral_mono measurable_const
      intro p hp
      apply ENNReal.ofReal_le_ofReal
      have h := kernel_le_offsetWeight hε p.1 p.2
      rw [mem_offsetSet_iff.mp hp] at h
      exact h
    _ = ENNReal.ofReal (offsetWeight j) * (μ.prod ν) (offsetSet ε j) := setLIntegral_const _ _
    _ ≤ _ := by
      apply mul_le_mul_left'
      unfold offsetSet
      rw [offset_pair_mass hε]
      refine (offset_cauchy_schwarz _ _ _).trans ?_
      exact mul_le_mul' (ENNReal.rpow_le_rpow (self_bin_mass_le hε μ) (by norm_num))
        (ENNReal.rpow_le_rpow (self_bin_mass_le hε ν) (by norm_num))


theorem left_endpoint_mem_bin {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    (k : ℝ) * ε ∈ bin ε k := by
  rw [mem_bin_iff hε]
  exact ⟨le_rfl, by linarith⟩

theorem right_endpoint_not_mem_bin {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    ((k : ℝ) + 1) * ε ∉ bin ε k := by
  rw [mem_bin_iff hε]
  simp

theorem zero_self_collision_implies_cross_zero {ε C a : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : (μ.prod μ) (collision ε 1 0) = 0) :
    (μ.prod ν) (collision ε C a) = 0 := by
  apply le_antisymm _ bot_le
  have h := collision_cross_bound (a := a) hε hC μ ν
  simpa [hμ, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1/2 by norm_num)] using h


theorem sum_bin_mass {ε : ℝ} (hε : 0 < ε) (μ : Measure ℝ) :
    (∑' k : ℤ, mass μ ε k) = μ univ := by
  simp only [mass]
  rw [← measure_iUnion (fun i j hij => bin_disjoint hij) (measurableSet_bin hε),
    bin_cover]

theorem kernel_pushforward_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ε : ℝ} (hε : 0 < ε)
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (g : β → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (collisionKernel ε (Prod.map f g p)) ∂(μ.prod ν)) ≤
      ENNReal.ofReal (∑' j : ℤ, offsetWeight j) *
      (((μ.prod μ) (Prod.map f f ⁻¹' collision ε 1 0)) ^ (1/2 : ℝ) *
        ((ν.prod ν) (Prod.map g g ⁻¹' collision ε 1 0)) ^ (1/2 : ℝ)) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (collisionKernel ε p)) := by
    unfold collisionKernel
    fun_prop
  have h := kernel_integral_bound hε (μ.map f) (ν.map g)
  rwa [Measure.map_prod_map μ ν hf hg, lintegral_map hm (hf.prodMap hg),
    Measure.map_prod_map μ μ hf hf, Measure.map_apply (hf.prodMap hf) (measurableSet_collision ..),
    Measure.map_prod_map ν ν hg hg, Measure.map_apply (hg.prodMap hg) (measurableSet_collision ..)] at h

end TranslatedBinCollision
end Falconer
