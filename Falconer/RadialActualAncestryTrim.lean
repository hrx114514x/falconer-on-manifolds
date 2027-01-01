import Falconer.RadialActualFrostmanTree
import Falconer.RegularActualCells
import Falconer.RegularActualLeafTrim
import Falconer.RadialContactAssembly

/-! Actual all-pairs ancestry lower-child trimming in the original
half-open grid. The bad set is a finite union of full light child
cells; no new mass is reweighted. A retained original point has the
required every-pair mass profile. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {d : ℕ}

def radialChildLight (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (n : ℕ) (p : List (Fin d → Bool)) : Finset (List (Fin d → Bool)) :=
  (frontier n p).filter fun q => μ (C.descend q).carrier <
    (ε / (↑(frontier n p).card : ℝ≥0∞)) * μ (C.descend p).carrier

theorem radialChildLight_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (n : ℕ) (p : List (Fin d → Bool)) :
    μ (⋃ q ∈ C.radialChildLight μ ε n p, (C.descend q).carrier) ≤
      ε * μ (C.descend p).carrier := by
  let m : ℝ≥0∞ := (↑(frontier n p).card : ℝ≥0∞)
  have hm0 : m ≠ 0 := by dsimp [m]; rw [frontier_card_exact]; positivity
  have hmT : m ≠ ⊤ := by simp [m]
  calc
    _ ≤ ∑ q ∈ C.radialChildLight μ ε n p, μ (C.descend q).carrier := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ C.radialChildLight μ ε n p, (ε/m)*μ (C.descend p).carrier :=
      Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
    _ = (↑(C.radialChildLight μ ε n p).card:ℝ≥0∞)*((ε/m)*μ (C.descend p).carrier) := by
      simp [nsmul_eq_mul]
    _ ≤ m*((ε/m)*μ (C.descend p).carrier) := by
      apply mul_le_mul_right'
      dsimp [m,radialChildLight]
      exact_mod_cast Finset.card_filter_le _ _
    _ = _ := by
      rw [← mul_assoc, mul_comm m (ε/m),ENNReal.div_mul_cancel hm0 hmT]

/-- All parents of depth i pay a fraction ε once; no count of parents. -/
def radialAncestorBadAt (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (i j : ℕ) : Set (Fin d → ℝ) :=
  ⋃ p ∈ frontier i ([] : List (Fin d → Bool)),
    ⋃ q ∈ C.radialChildLight μ ε (j-i) p, (C.descend q).carrier

theorem radialAncestorBadAt_measurable (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (i j : ℕ) : MeasurableSet (C.radialAncestorBadAt μ ε i j) :=
  (frontier i ([] : List (Fin d → Bool))).measurableSet_biUnion fun p _ =>
    (C.radialChildLight μ ε (j-i) p).measurableSet_biUnion fun q _ => (C.descend q).carrier_measurable

theorem radialAncestorBadAt_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (i j : ℕ) :
    μ (C.radialAncestorBadAt μ ε i j) ≤ ε * μ C.carrier := by
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ p ∈ frontier i [], ε * μ (C.descend p).carrier :=
      Finset.sum_le_sum fun p _ => C.radialChildLight_mass μ ε (j-i) p
    _ = ε * ∑ p ∈ frontier i [], μ (C.descend p).carrier := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [← C.frontier_physical_mass μ i []]; rfl

def radialAncestorBad (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) : Set (Fin d → ℝ) :=
  ⋃ i ∈ Finset.range (N+1), ⋃ j ∈ Finset.range (N+1), C.radialAncestorBadAt μ ε i j

theorem radialAncestorBad_measurable (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) : MeasurableSet (C.radialAncestorBad μ ε N) :=
  (Finset.range (N+1)).measurableSet_biUnion fun i _ =>
    (Finset.range (N+1)).measurableSet_biUnion fun j _ =>
      C.radialAncestorBadAt_measurable μ ε i j

theorem radialAncestorBad_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) :
    μ (C.radialAncestorBad μ ε N) ≤ ((N+1:ℕ):ℝ≥0∞)^2 * (ε * μ C.carrier) := by
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (N+1), ∑ _j ∈ Finset.range (N+1), ε * μ C.carrier := by
      apply Finset.sum_le_sum
      intro i hi
      exact (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun j _ => C.radialAncestorBadAt_mass μ ε i j)
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]

/-- An original terminal path containing a retained witness inherits
the actual lower-child mass inequality at every ancestor pair. -/
theorem radialAncestorBad_avoid_child (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) (p : List (Fin d → Bool)) (hp : p.length=N)
    {z : Fin d → ℝ} (hz : z ∈ (C.descend p).carrier)
    (hgood : z ∉ C.radialAncestorBad μ ε N)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    (ε / (↑(frontier (j-i) (p.take i)).card : ℝ≥0∞)) *
      μ (C.descend (p.take i)).carrier ≤ μ (C.descend (p.take j)).carrier := by
  apply le_of_not_gt
  intro hb
  have hpi : p.take i ∈ frontier i [] := by
    refine (frontier_spec _).mpr ⟨p.take i,?_,rfl⟩
    simp [List.length_take,hp,Nat.min_eq_left (hij.trans hj)]
  have hq : p.take j ∈ frontier (j-i) (p.take i) := by
    refine (frontier_spec _).mpr ⟨(p.take j).drop i,?_,?_⟩
    · simp [List.length_take,hp,Nat.min_eq_left hj]
    · calc
        p.take j = (p.take j).take i ++ (p.take j).drop i := (List.take_append_drop i (p.take j)).symm
        _ = _ := by rw [List.take_take,Nat.min_eq_left hij]
  have hqlight : p.take j ∈ C.radialChildLight μ ε (j-i) (p.take i) :=
    Finset.mem_filter.mpr ⟨hq,hb⟩
  apply hgood
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),
    mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),
      mem_iUnion₂.mpr ⟨p.take i,hpi,mem_iUnion₂.mpr
        ⟨p.take j,hqlight,C.descend_take_subset p j hz⟩⟩⟩⟩

theorem radialAncestorBad_avoid_childReal (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (lam : ℝ) (N : ℕ) (hN : 0<N)
    (p : List (Fin d → Bool)) (hp : p.length=N)
    {z : Fin d → ℝ} (hz : z ∈ (C.descend p).carrier)
    (hgood : z ∉ C.radialAncestorBad μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (i j : ℕ) (hij : i≤j) (hj : j≤N) :
    ((2:ℝ)^N)^(-((d:ℝ)*((j:ℝ)/N-(i:ℝ)/N)+lam)) * C.radialAncestorMass μ p i ≤
      C.radialAncestorMass μ p j := by
  let R := (2:ℝ)^N
  have hR : 0<R := by positivity
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hbase : (↑(frontier (j-i) (p.take i)).card:ℝ≥0∞) = ENNReal.ofReal ((2:ℝ)^(d*(j-i):ℕ)) := by
    rw [frontier_card_exact,ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ))]
    norm_num
  have hpow : R^(-((d:ℝ)*((j:ℝ)/N-(i:ℝ)/N)+lam)) =
      R^(-lam) / ((2:ℝ)^(d*(j-i):ℕ)) := by
    rw [← Real.rpow_natCast,show R = (2:ℝ)^(N:ℝ) by simp [R,Real.rpow_natCast],
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2), ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    congr 1
    push_cast [Nat.cast_sub hij]
    field_simp
    ring
  have h := C.radialAncestorBad_avoid_child μ _ N p hp hz hgood i j hij hj
  rw [hbase,← ENNReal.ofReal_div_of_pos (by positivity),← hpow] at h
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)] at ht
  exact ht

/-- Keep the full original leaves that meet the retained witness set.
The labels always use original measures, not restricted witness mass. -/
def radialRetainedLeaves (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) : Finset (List (Fin d → Bool)) := by
  classical
  exact (frontier N []).filter fun p => ((C.descend p).carrier \ C.radialAncestorBad μ ε N).Nonempty

theorem radialRetainedLeaves_length (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) :
    ∀ p ∈ C.radialRetainedLeaves μ ε N, p.length=N := by
  classical
  intro p hp
  obtain ⟨t,ht,rfl⟩ := (frontier_spec _).mp (Finset.mem_filter.mp hp).1
  simpa using ht

theorem radialRetainedLeaves_cover (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (ε : ℝ≥0∞) (N : ℕ) :
    C.carrier \ C.radialAncestorBad μ ε N ⊆
      ⋃ p ∈ C.radialRetainedLeaves μ ε N, (C.descend p).carrier := by
  classical
  intro z hz
  obtain ⟨p,hp,hzp⟩ := C.exists_descend hz.1 N
  exact mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr
    ⟨(frontier_spec _).mpr ⟨p,hp,rfl⟩,⟨z,hzp,hz.2⟩⟩,hzp⟩

theorem radialRetainedLeaves_lower (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (N : ℕ) (hN : 0<N)
    (p : List (Fin d → Bool))
    (hp : p ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N) :
    ((2:ℝ)^N)^(-(d:ℝ)-lam) ≤ μ.real (C.descend p).carrier := by
  classical
  obtain ⟨z,hz,hgood⟩ := (Finset.mem_filter.mp hp).2
  have hplen := C.radialRetainedLeaves_length μ _ _ p hp
  have h := C.radialAncestorBad_avoid_childReal μ lam N hN p hplen hz hgood 0 N (by omega) le_rfl
  rw [C.radialAncestorMass_root μ p,← hplen] at h
  rw [C.radialAncestorMass_leaf μ p,measureReal_def,hroot,ENNReal.toReal_one,mul_one] at h
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa [hplen,hn,div_self,sub_eq_add_neg,add_comm] using h

/-- A class representative can be selected among actual retained leaves,
and every ancestor is positive. The actual contact lemma now selects
the rounded physical depths from its original mass profile. -/
theorem radialRetainedLeaves_contacts (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (N : ℕ) (hN : 0<N)
    (p : List (Fin d → Bool))
    (hp : p ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (hq : 0 ≤ q) (hqt : q<t) (hts : t<s) (hsd : s≤d)
    (herr : err ≤ (s-t)/4)
    (hF : ∀ i ≤ N, C.radialAncestorMass μ p i ≤ ((2:ℝ)^N)^(err-s*((i:ℝ)/N)))
    (hmesh : 1/(N:ℝ) ≤ radialContactH s t q d) :
    let R := (2:ℝ)^N
    let mass := C.radialAncestorMass μ p
    let a := radialContactA s t d
    let h := radialContactH s t q d
    ∃ j k : ℕ, j < k ∧ k ≤ N ∧
      a-1/(N:ℝ) < (j:ℝ)/N ∧
      h-1/(N:ℝ) < (k:ℝ)/N-(j:ℝ)/N ∧
      a/2-2/(N:ℝ) < 2*((j:ℝ)/N)-(k:ℝ)/N ∧
      3*a/2 ≤ 1-(k:ℝ)/N ∧
      (∀ z : ℕ, j ≤ z → z ≤ N →
        t*((z:ℝ)/N-(j:ℝ)/N)-t/N-lam ≤
          ancestryLogMass R (mass z)-ancestryLogMass R (mass j)) ∧
      (∀ z : ℕ, k ≤ z → z ≤ N →
        q*((z:ℝ)/N-(k:ℝ)/N)-q/N-lam ≤
          ancestryLogMass R (mass z)-ancestryLogMass R (mass k)) ∧
      (∀ z : ℕ, z ≤ j → q*((z:ℝ)/N)-err ≤ ancestryLogMass R (mass z)) := by
  dsimp
  have hR : 1 < (2:ℝ)^N := one_lt_pow₀ (by norm_num) hN.ne'
  have hplen := C.radialRetainedLeaves_length μ _ _ p hp
  classical
  obtain ⟨z,hz,hgood⟩ := (Finset.mem_filter.mp hp).2
  have hpLower := C.radialRetainedLeaves_lower μ hroot lam N hN p hp
  have hpos (i) (hi : i≤N) : 0 < C.radialAncestorMass μ p i := by
    have h := C.radialAncestorMass_anti μ p hi
    rw [← hplen,C.radialAncestorMass_leaf μ p] at h
    exact (Real.rpow_pos_of_pos (by linarith : 0 < (2:ℝ)^N) _).trans_le (hpLower.trans h)
  exact originalMass_rounded_contacts hN hR hq hqt hts hsd herr hlam
    (C.radialAncestorMass μ p) hpos (fun i _ => C.radialAncestorMass_le_one μ p i)
    (fun i j hij _ => C.radialAncestorMass_anti μ p hij)
    (fun i j hij hj => C.radialAncestorBad_avoid_childReal μ lam N hN p hplen hz hgood i j hij hj)
    hF (by rw [C.radialAncestorMass_root μ p,measureReal_def,hroot,ENNReal.toReal_one]) hmesh

/-- Count the actual labels of retained leaves using their true terminal
mass lower bound; B is any integer bin ceiling. -/
theorem radialRetainedLeaves_labelCount (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (N : ℕ) (hN : 0<N) (step : ℝ) (hstep : 0<step)
    (depths : List ℕ) (hdepth : ∀ j ∈ depths, j≤N) (B : ℕ)
    (hB : (d:ℝ)+lam ≤ (B:ℝ)*step) :
    let R := (2:ℝ)^N
    let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
    (P.image (C.radialOriginalLabel μ R step depths)).card ≤ (B+1)^depths.length := by
  dsimp
  have hR : 1 < (2:ℝ)^N := one_lt_pow₀ (by norm_num) hN.ne'
  apply C.radialOriginalLabel_card μ _ step hR hstep B depths
  · intro p hp j hj
    rw [C.radialRetainedLeaves_length μ _ _ p hp]
    exact hdepth j hj
  · intro p hp
    exact (Real.rpow_le_rpow_of_exponent_le hR.le (by linarith)).trans
      (C.radialRetainedLeaves_lower μ hroot lam N hN p hp)

end
end FrostmanCube
end Falconer
