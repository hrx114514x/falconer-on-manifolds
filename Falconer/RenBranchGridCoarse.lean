import Falconer.RenBranchDescendants
import Falconer.RenGraphCoarsePointCounts

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}

/-- Integer floor of the true quotient is exactly Euclidean division,
also for negative original point addresses. -/
theorem renBranch_floor_div (p m : ℤ) (hm : 0 < m) :
    ⌊(p:ℝ)/(m:ℝ)⌋=p/m := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hL := Int.ediv_mul_le p hm.ne'
  have hR := Int.emod_lt_of_pos p hm
  have hE := Int.emod_add_ediv p m
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hm').mpr
    exact_mod_cast hL
  · apply (div_lt_iff₀ hm').mpr
    push_cast
    exact_mod_cast (show p<(p/m+1)*m by
      rw [Int.add_mul,one_mul,mul_comm (p/m) m]
      omega)

/-- Original rounded graph point coarsening agrees exactly with the
integer dyadic quotient, with no error at the boundary. -/
theorem renBranch_coarsePoint_eq {N n : ℕ} (hn : n≤N) (o : Fin d→ℝ) (p : Fin d→ℤ) :
    RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n) p =
      renBranchAddr 1 (N-n) p := by
  ext i
  unfold RenGraphNetTube.coarsePoint renBushAddress RenGraphNetTube.gridPoint renBranchAddr
  have he : (o i+renDepthRadius N*(p i:ℝ)-o i)/renDepthRadius n=
      (p i:ℝ)*(renDepthRadius N/renDepthRadius n) := by ring
  rw [he,RenGraphNetTube.renDepthRadius_ratio N n hn]
  unfold renDepthRadius
  rw [inv_pow,←div_eq_mul_inv,one_mul]
  have hh := renBranch_floor_div (p i) (2^(N-n):ℤ) (by positivity)
  push_cast at hh
  exact hh

/-- Every actual fine physical half-open cell lies inside its actual
dyadic parent. No enlarged or shifted parent is substituted. -/
theorem renBranch_physical_cell_subset (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {N n : ℕ} (hn : n≤N) (o : Fin d→ℝ) (p : Fin d→ℤ) :
    renPhysicalCell b o (renDepthRadius N) p ⊆
      renPhysicalCell b o (renDepthRadius n) (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n) p) := by
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let M := (2^(N-n):ℤ)
  have hδ : 0<δ := renDepthRadius_pos N
  have hΔ : 0<Δ := renDepthRadius_pos n
  have hM : 0<M := by positivity
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hδM : δ*(M:ℝ)=Δ := by
    have he := RenGraphNetTube.renDepthRadius_ratio N n hn
    change δ/Δ=renDepthRadius (N-n) at he
    unfold renDepthRadius at he
    rw [inv_pow] at he
    have hcast : ((2:ℝ)^(N-n))=(M:ℝ) := by unfold M; norm_cast
    rw [hcast] at he
    apply (div_eq_iff hΔ.ne').mp at he
    calc
      _ = ((M:ℝ)⁻¹*Δ)*(M:ℝ) := by rw [he]
      _ = _ := by field_simp
  intro x hx
  obtain hh := (renPhysicalCell_iff b o hδ p x).mp hx
  apply (renPhysicalCell_iff b o hΔ _ x).mpr
  rw [renBranch_coarsePoint_eq hn]
  intro i
  let q := p i/M
  have hq : renBranchAddr 1 (N-n) p i=q := by simp [renBranchAddr,q,M]
  change o i+Δ*((renBranchAddr 1 (N-n) p i):ℝ)≤b.repr x i ∧
    b.repr x i<o i+Δ*((renBranchAddr 1 (N-n) p i):ℝ)+Δ
  rw [hq]
  obtain ⟨hl,hu⟩ := hh i
  change o i+δ*(p i:ℝ)≤b.repr x i at hl
  change b.repr x i<o i+δ*(p i:ℝ)+δ at hu
  have hlo : q*M≤p i := Int.ediv_mul_le _ hM.ne'
  have hhi : p i+1≤(q+1)*M := by
    have hR := Int.emod_lt_of_pos (p i) hM
    have hE := Int.emod_add_ediv (p i) M
    rw [Int.add_mul,one_mul,mul_comm q M]
    change p i+1≤M*(p i/M)+M
    omega
  have hqδ : Δ*(q:ℝ)=δ*((q*M:ℤ):ℝ) := by push_cast; rw [←hδM]; ring
  have hqδ' : Δ*(q:ℝ)+Δ=δ*(((q+1)*M:ℤ):ℝ) := by push_cast; rw [←hδM]; ring
  constructor
  · change o i+Δ*(q:ℝ)≤_
    rw [hqδ]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) hδ.le) _).trans hl
  · change b.repr x i<o i+Δ*(q:ℝ)+Δ
    calc
      _ < o i+δ*(p i:ℝ)+δ := hu
      _ = o i+δ*(((p i+1:ℤ)):ℝ) := by push_cast; ring
      _ ≤ o i+δ*(((q+1)*M:ℤ):ℝ) := add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) hδ.le) _
      _ = _ := by rw [←hqδ']; ring

end
end Falconer
