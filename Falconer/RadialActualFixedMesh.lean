import Falconer.RadialActualClassFrostman

/-! A fixed-size normalized mesh is sufficient for the original label
profile. At every N the samples are floor(kN/K), k=0,…,K; the gap
is at most 1/K+1/N. Thus the number of labels can be fixed independently
of N once the loss parameters are chosen. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

def radialFixedDepthMesh (N K : ℕ) : List ℕ :=
  (List.range (K+1)).map (fun k => k*N/K)

theorem radialFixedDepthMesh_length (N K : ℕ) :
    (radialFixedDepthMesh N K).length = K+1 := by
  simp [radialFixedDepthMesh]

theorem radialFixedDepthMesh_le (N K : ℕ) (hK : 0 < K) :
    ∀ j ∈ radialFixedDepthMesh N K, j ≤ N := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  have hk' : k ≤ K := by have := List.mem_range.mp hk; omega
  apply Nat.div_le_of_le_mul
  exact (Nat.mul_le_mul_right N hk')

theorem radialFixedDepthMesh_last (N K : ℕ) (hK : 0 < K) :
    N ∈ radialFixedDepthMesh N K := by
  apply List.mem_map.mpr
  exact ⟨K,by simp,Nat.mul_div_cancel_left N hK⟩

theorem radialFixedDepthMesh_first (N K : ℕ) :
    0 ∈ radialFixedDepthMesh N K := by
  apply List.mem_map.mpr
  exact ⟨0,by simp,by simp⟩

theorem radialFixedDepthMesh_bracket (N K : ℕ) (hN : 0 < N) (hK : 0 < K) :
    ∀ j ≤ N, ∃ l v : ℕ, l ≤ j ∧ j ≤ v ∧ v ≤ N ∧
      l ∈ radialFixedDepthMesh N K ∧ v ∈ radialFixedDepthMesh N K ∧
      (v:ℝ)/N-(l:ℝ)/N ≤ 1/(K:ℝ)+1/(N:ℝ) := by
  intro j hj
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  by_cases he : j = N
  · subst j
    refine ⟨N,N,le_rfl,le_rfl,le_rfl,radialFixedDepthMesh_last N K hK,
      radialFixedDepthMesh_last N K hK,?_⟩
    simp only [sub_self]
    positivity
  · let k := j*K/N
    have hjN : j < N := lt_of_le_of_ne hj he
    have hkK : k < K := (Nat.div_lt_iff_lt_mul hN).mpr (by
      exact (Nat.mul_lt_mul_of_pos_right hjN hK).trans_eq (Nat.mul_comm N K))
    let l := k*N/K
    let v := (k+1)*N/K
    have hkl : k*N ≤ j*K := Nat.div_mul_le_self _ _
    have hkv : j*K < (k+1)*N := (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self _)
    have hl : l ≤ j := Nat.div_le_of_le_mul (hkl.trans_eq (Nat.mul_comm j K))
    have hv : j ≤ v := (Nat.le_div_iff_mul_le hK).mpr hkv.le
    have hvN : v ≤ N := Nat.div_le_of_le_mul (by
      have hk : k+1 ≤ K := Nat.succ_le_of_lt hkK
      exact Nat.mul_le_mul_right N hk)
    have hml : l ∈ radialFixedDepthMesh N K :=
      List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩
    have hmv : v ∈ radialFixedDepthMesh N K :=
      List.mem_map.mpr ⟨k+1,List.mem_range.mpr (by omega),rfl⟩
    refine ⟨l,v,hl,hv,hvN,hml,hmv,?_⟩
    have hvK : v*K ≤ (k+1)*N := Nat.div_mul_le_self _ _
    have hlK : k*N < (l+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
    have hvKr : (v:ℝ)*K ≤ ((k:ℝ)+1)*N := by exact_mod_cast hvK
    have hlKr : (k:ℝ)*N < ((l:ℝ)+1)*K := by exact_mod_cast hlK
    have hgap : ((v:ℝ)-(l:ℝ))*(K:ℝ) ≤ (N:ℝ)+(K:ℝ) := by nlinarith
    rw [← sub_div]
    apply (div_le_iff₀ hN').mpr
    calc
      _ ≤ (N:ℝ)/K+1 := by
        have hh := (le_div_iff₀ hK').mpr hgap
        simpa [add_div,hK'.ne'] using hh
      _ = (1/(K:ℝ)+1/(N:ℝ))*N := by field_simp; ring

/-- Choose the fixed mesh and fixed mass-bin ceiling once, before any
resolution N. Its normalized gap pays at most λ/d in the profile. -/
theorem radialFixedDepthMesh_choose (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ K B : ℕ, 0 < K ∧ (d:ℝ)+lam ≤ (B:ℝ)*lam ∧
      ∀ N ≥ K, (d:ℝ)*(1/(K:ℝ)+1/(N:ℝ)) ≤ lam := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (2*(d:ℝ)/lam))
  let B := ⌈((d:ℝ)+lam)/lam⌉₊
  have hKp : 0 < K := by
    have h : 0 < (K:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hK.le)
    exact_mod_cast h
  refine ⟨K,B,hKp,(div_le_iff₀ hlam).mp (Nat.le_ceil _),?_⟩
  intro N hN
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hKp
  have hNr : (K:ℝ) ≤ N := by exact_mod_cast hN
  have hNp := hKr.trans_le hNr
  have hleft : (2*(d:ℝ))/lam ≤ K := (le_max_right _ _).trans hK.le
  have hmul := (div_le_iff₀ hlam).mp hleft
  calc
    _ ≤ (d:ℝ)*(1/(K:ℝ)+1/(K:ℝ)) := by
      gcongr
    _ = 2*(d:ℝ)/(K:ℝ) := by ring
    _ ≤ lam := (div_le_iff₀ hKr).mpr (by simpa [mul_comm] using hmul)

namespace FrostmanCube
variable {d : ℕ}

/-- The number of retained original label classes is uniformly bounded
by a constant determined only by the chosen mesh and mass bin width. -/
theorem radialFixedDepthMesh_labelCount (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam step : ℝ} (hlam : 0 ≤ lam) (hstep : 0 < step)
    (N K B : ℕ) (hN : 0 < N) (hK : 0 < K)
    (hB : (d:ℝ)+lam ≤ (B:ℝ)*step) :
    ((C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N).image
      (C.radialOriginalLabel μ ((2:ℝ)^N) step (radialFixedDepthMesh N K))).card ≤
      (B+1)^(K+1) := by
  have h := C.radialRetainedLeaves_labelCount μ hroot lam N hN step hstep
    (radialFixedDepthMesh N K) (radialFixedDepthMesh_le N K hK) B hB
  simpa [radialFixedDepthMesh_length] using h

end FrostmanCube
end
end Falconer
