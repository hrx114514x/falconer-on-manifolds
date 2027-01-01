import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Falconer
noncomputable section
open Classical Finset

/-- Actual suffix minimum of the original branching path minus the
baseline slope. It is the monotone contact envelope. -/
def renBranchSuffixMin (N : ℕ) (g : ℕ→ℝ) (i : ℕ) : ℝ :=
  if hi : i ≤ N then (Finset.Icc i N).inf' ⟨i,Finset.mem_Icc.mpr ⟨le_rfl,hi⟩⟩ g else g N

theorem renBranchSuffixMin_le (N : ℕ) (g : ℕ→ℝ) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    renBranchSuffixMin N g i≤g j := by
  simp only [renBranchSuffixMin,dif_pos (hij.trans hj)]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hij,hj⟩)

theorem renBranchSuffixMin_attained (N : ℕ) (g : ℕ→ℝ) (i : ℕ) (hi : i ≤ N) :
    ∃ j, i ≤ j ∧ j ≤ N ∧ renBranchSuffixMin N g i=g j := by
  simp only [renBranchSuffixMin,dif_pos hi]
  obtain ⟨j,hj,h⟩ := Finset.exists_mem_eq_inf' (⟨i,Finset.mem_Icc.mpr ⟨le_rfl,hi⟩⟩ :
    (Finset.Icc i N).Nonempty) g
  exact ⟨j,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2,h⟩

theorem renBranchSuffixMin_mono (N : ℕ) (g : ℕ→ℝ) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    renBranchSuffixMin N g i≤renBranchSuffixMin N g j := by
  obtain ⟨z,hjz,hz,h⟩ := renBranchSuffixMin_attained N g j hj
  rw [h]
  exact renBranchSuffixMin_le N g i z (hij.trans hjz) hz

theorem renBranchSuffixMin_contact_of_increase (N : ℕ) (g : ℕ→ℝ) (i : ℕ)
    (hi : i < N) (hinc : renBranchSuffixMin N g i<renBranchSuffixMin N g (i+1)) :
    renBranchSuffixMin N g i=g i := by
  obtain ⟨j,hij,hj,h⟩ := renBranchSuffixMin_attained N g i hi.le
  by_cases he : j=i
  · simpa [he] using h
  · have hle := renBranchSuffixMin_le N g (i+1) j (by omega) hj
    rw [←h] at hle
    exact (not_le_of_gt hinc hle).elim

/-- Starting at an actual contact, the entire later path stays above
the baseline chord of slope q. Thus gaps between selected high
segments can be treated by the weak incidence estimate. -/
theorem renBranchSuffixMin_gap_superlinear (N : ℕ) (f : ℕ→ℝ) (q : ℝ) (a b : ℕ)
    (hab : a≤b) (hb : b≤N)
    (ha : renBranchSuffixMin N (fun i=>f i-q*i) a=f a-q*a) :
    ∀ i, a ≤ i → i ≤ b → f a+q*((i:ℝ)-a)≤f i := by
  intro i hai hib
  have h := renBranchSuffixMin_le N (fun i=>f i-q*i) a i hai (hib.trans hb)
  rw [ha] at h
  change f a-q*a≤f i-q*i at h
  linarith only [h]

/-- If the monotone envelope rises over one block by more than a
single-step error, there are two actual contact endpoints inside the
block. Their difference retains all but one step of its rise. -/
theorem renBranchSuffixMin_two_contacts (N : ℕ) (g : ℕ→ℝ) (a b : ℕ) (D : ℝ)
    (hab : a < b) (hb : b≤N) (hD : 0≤D)
    (hstep : ∀ i < N,g (i+1)≤g i+D)
    (hrise : D<renBranchSuffixMin N g b-renBranchSuffixMin N g a) :
    ∃ u v, a≤u ∧ u<v ∧ v<b ∧
      renBranchSuffixMin N g u=g u ∧ renBranchSuffixMin N g v=g v ∧
      renBranchSuffixMin N g b-renBranchSuffixMin N g a-D≤g v-g u := by
  let h := renBranchSuffixMin N g
  change D<h b-h a at hrise
  obtain ⟨u,hau,huN,hu⟩ := renBranchSuffixMin_attained N g a (hab.le.trans hb)
  have hub : u<b := by
    by_contra! hbu
    have hh := renBranchSuffixMin_le N g b u hbu huN
    change h b≤g u at hh
    change h a=g u at hu
    linarith
  have huc : h u=g u := le_antisymm (renBranchSuffixMin_le N g u u le_rfl huN)
    (by rw [←hu]; exact renBranchSuffixMin_mono N g a u hau huN)
  let J := (Finset.Ico a b).filter (fun i=>h i<h b)
  have hJn : J.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hab⟩,by
    change h a<h b
    linarith⟩⟩
  let v := J.max' hJn
  have hv : v∈J := Finset.max'_mem _ _
  obtain ⟨hvab,hvlt⟩ := Finset.mem_filter.mp hv
  obtain ⟨hav,hvb⟩ := Finset.mem_Ico.mp hvab
  have hnext : h (v+1)=h b := by
    apply le_antisymm (renBranchSuffixMin_mono N g (v+1) b (by omega) hb)
    by_contra! H
    have hh : v+1<b := by
      by_contra! hh
      have hEq : v+1=b := by omega
      rw [hEq] at H
      exact (lt_irrefl _ H)
    have hm : v+1∈J := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hh⟩,H⟩
    have hn : v+1≤v := Finset.le_max' J _ hm
    omega
  have hvc : h v=g v := renBranchSuffixMin_contact_of_increase N g v (hvb.trans_le hb) (by change h v<h (v+1); rw [hnext]; exact hvlt)
  have hbound : h b≤g v+D := by
    have hh := renBranchSuffixMin_le N g (v+1) (v+1) le_rfl (by omega)
    change h (v+1)≤g (v+1) at hh
    rw [hnext] at hh
    exact hh.trans (hstep v (hvb.trans_le hb))
  have huv : u<v := by
    by_contra! hvu
    have hh := renBranchSuffixMin_mono N g v u hvu huN
    change h v≤h u at hh
    rw [huc,hvc] at hh
    linarith
  exact ⟨u,v,hau,huv,hvb,huc,hvc,by linarith⟩

end
end Falconer
