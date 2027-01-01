import Falconer.RadialActualFixedMesh

/-! The actual retained representative's selected contact slopes transfer
to the one dyadic envelope used in the conditional parent bound. No
second independent mass profile is introduced. The rounding error
is paid once at a selected contact, not at each intermediate depth. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}

theorem radialRetainedLeaves_envelope_sample (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (N : ℕ) (hN : 0 < N)
    (p : List (Fin d → Bool))
    (hp : p ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N) :
    let R := (2:ℝ)^N
    let b := fun j => ancestryLogMass R (C.radialAncestorMass μ p j)
    let m := fun j : ℕ => dyadicAncestryEnvelope N (d:ℝ) b ((j:ℝ)/N)
    m 0 = 0 ∧ ∀ j ≤ N, b j-lam ≤ m j ∧ m j ≤ b j := by
  dsimp
  let R := (2:ℝ)^N
  let b := fun j => ancestryLogMass R (C.radialAncestorMass μ p j)
  let m := fun j : ℕ => dyadicAncestryEnvelope N (d:ℝ) b ((j:ℝ)/N)
  have hR : 1 < R := one_lt_pow₀ (by norm_num) hN.ne'
  have hplen := C.radialRetainedLeaves_length μ _ _ p hp
  classical
  obtain ⟨z,hz,hgood⟩ := (Finset.mem_filter.mp hp).2
  have hpLower := C.radialRetainedLeaves_lower μ hroot lam N hN p hp
  have hpos (i) (hi : i≤N) : 0 < C.radialAncestorMass μ p i := by
    have h := C.radialAncestorMass_anti μ p hi
    rw [← hplen,C.radialAncestorMass_leaf μ p] at h
    exact (Real.rpow_pos_of_pos (by linarith : 0 < R) _).trans_le (hpLower.trans h)
  have hmono : ∀ i ≤ N, ∀ j ≤ N, i ≤ j → b i ≤ b j := by
    intro i hi j hj hij
    exact ancestryLogMass_antitone R _ _ hR (hpos j hj) (hpos i hi)
      (C.radialAncestorMass_anti μ p hij)
  have hchild : ∀ i ≤ N, ∀ j ≤ N, i ≤ j → b j ≤ b i+(d:ℝ)*((j:ℝ)/N-(i:ℝ)/N)+lam := by
    intro i hi j hj hij
    exact ancestryLogMass_child R _ _ _ lam hR (hpos i hi) (hpos j hj)
      (C.radialAncestorBad_avoid_childReal μ lam N hN p hplen hz hgood i j hij hj)
  have hb0 : b 0 = 0 := by
    unfold b
    rw [C.radialAncestorMass_root μ p,measureReal_def,hroot,ENNReal.toReal_one,ancestryLogMass_one]
  have hm0 : m 0 = 0 := by
    unfold m dyadicAncestryEnvelope
    simp only [Nat.cast_zero,zero_div]
    apply ancestryEnvelope_root _ _ (d:ℝ) _ b
      (fun j hj => ancestryLogMass_nonneg R _ hR (hpos j (Finset.mem_range_succ_iff.mp hj))
        (C.radialAncestorMass_le_one μ p j))
      (k:=0) (by simp) (by simp) hb0 (Nat.cast_nonneg _)
  exact ⟨hm0,fun j hj => dyadicAncestryEnvelope_sample N (d:ℝ) lam b hN
    (Nat.cast_nonneg _) hlam hmono hchild j hj⟩

/-- Actual two selected contacts now directly yield all three needed
envelope slope inequalities with their explicit common loss. -/
theorem radialRetainedLeaves_envelope_contacts (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (N : ℕ) (hN : 0<N)
    (p : List (Fin d → Bool))
    (hp : p ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (hq : 0 ≤ q) (hqt : q<t) (hts : t<s) (hsd : s≤d)
    (herr : err ≤ (s-t)/4)
    (hF : ∀ i ≤ N, C.radialAncestorMass μ p i ≤ ((2:ℝ)^N)^(err-s*((i:ℝ)/N)))
    (hmesh : 1/(N:ℝ) ≤ radialContactH s t q d) :
    let a := radialContactA s t d
    let h := radialContactH s t q d
    let m := fun j : ℕ => dyadicAncestryEnvelope N (d:ℝ)
      (fun j => ancestryLogMass ((2:ℝ)^N) (C.radialAncestorMass μ p j)) ((j:ℝ)/N)
    ∃ j k : ℕ, j < k ∧ k ≤ N ∧
      a-1/(N:ℝ) < (j:ℝ)/N ∧
      h-1/(N:ℝ) < (k:ℝ)/N-(j:ℝ)/N ∧
      a/2-2/(N:ℝ) < 2*((j:ℝ)/N)-(k:ℝ)/N ∧
      3*a/2 ≤ 1-(k:ℝ)/N ∧
      (∀ z : ℕ, z ≤ j → m 0-m z ≤ -q*((z:ℝ)/N)+err+lam) ∧
      (∀ z : ℕ, j ≤ z → z ≤ N → m j-m z ≤ -t*((z:ℝ)/N-(j:ℝ)/N)+t/N+2*lam) ∧
      (∀ z : ℕ, k ≤ z → z ≤ N → m k-m z ≤ -q*((z:ℝ)/N-(k:ℝ)/N)+q/N+2*lam) := by
  obtain ⟨j,k,hjk,hkN,hA,hB,hAB,hB1,hmid,hlast,hfirst⟩ :=
    C.radialRetainedLeaves_contacts μ hroot lam hlam N hN p hp s t q err hq hqt hts hsd herr hF hmesh
  obtain ⟨hm0,hm⟩ := C.radialRetainedLeaves_envelope_sample μ hroot lam hlam N hN p hp
  dsimp only at *
  refine ⟨j,k,hjk,hkN,hA,hB,hAB,hB1,?_,?_,?_⟩
  · intro z hz
    have hzN := hz.trans (hjk.le.trans hkN)
    linarith [hfirst z hz,(hm z hzN).1]
  · intro z hjz hzN
    linarith [hmid z hjz hzN,(hm z hzN).1,(hm j (hjk.le.trans hkN)).2]
  · intro z hkz hzN
    linarith [hlast z hkz hzN,(hm z hzN).1,(hm k hkN).2]

end
end FrostmanCube
end Falconer
