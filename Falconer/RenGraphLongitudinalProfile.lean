import Falconer.RenCoarseNeighbourhoodTrim
import Falconer.RenGraphSharpPairPacking
import Falconer.RenWeightedParentBin

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}

/-- Coarse points on one actual coarse tube have only a bounded
number of possible original addresses at any fixed chart-coordinate
level. This is a true integer grid count, not a cardinality premise. -/
theorem renGraph_longitudinal_fibre_card
    (δ C : ℝ) (hδ : 0<δ) (hC : 0 ≤ C) (o : Fin d → ℝ)
    (U : RenGraphNetTube d) (Q : Finset (Fin d → ℤ))
    (hhit : ∀ p∈Q,U.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (y : ℤ) :
    (renParentFibre Q (fun p=>p U.chart) y).card ≤ (2*⌈2*C⌉₊+1)^(d-1) := by
  let F := renParentFibre Q (fun p=>p U.chart) y
  by_cases hF : F.Nonempty
  · obtain ⟨p,hp⟩ := hF
    have hpQ := (Finset.mem_filter.mp hp).1
    have hpY := (Finset.mem_filter.mp hp).2
    apply RenGraphNetTube.index_box_card_fixed_chart U.chart F p ⌈2*C⌉₊
    · intro z hz
      exact (Finset.mem_filter.mp hz).2.trans hpY.symm
    · intro z hz i
      have hzQ := (Finset.mem_filter.mp hz).1
      have hzY := (Finset.mem_filter.mp hz).2
      let x := RenGraphNetTube.gridPoint o δ p
      let a := RenGraphNetTube.gridPoint o δ z
      have he : a U.chart=x U.chart := by simp [a,x,RenGraphNetTube.gridPoint,hzY,hpY]
      have h1 := hhit p hpQ i
      have h2 := hhit z hzQ i
      change |x i-(U.sl δ i*x U.chart+U.it δ i)| ≤ C*δ at h1
      change |a i-(U.sl δ i*a U.chart+U.it δ i)| ≤ C*δ at h2
      rw [he] at h2
      have hh := abs_sub (a i-(U.sl δ i*x U.chart+U.it δ i)) (x i-(U.sl δ i*x U.chart+U.it δ i))
      rw [show a i-(U.sl δ i*x U.chart+U.it δ i)-(x i-(U.sl δ i*x U.chart+U.it δ i))=a i-x i by ring] at hh
      have hv : |a i-x i| ≤ 2*C*δ := by linarith
      have hv' : |δ*((z i:ℝ)-(p i:ℝ))| ≤ 2*C*δ := by
        have he' : δ*((z i:ℝ)-(p i:ℝ))=a i-x i := by simp [a,x,RenGraphNetTube.gridPoint]; ring
        rw [he']
        exact hv
      rw [abs_mul,abs_of_pos hδ] at hv'
      exact (le_of_mul_le_mul_left (by simpa [mul_comm,mul_left_comm,mul_assoc] using hv') hδ).trans (Nat.le_ceil _)
  · change F.card≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    exact Nat.zero_le _

/-- Coarse longitudinal coordinate slots have the same relative
t−q ball profile, up to the fixed chart-fiber multiplicity. Every
slot is witnessed by an original retained coarse cell. -/
theorem renGraph_longitudinal_profile
    (δ C s K : ℝ) (hδ : 0<δ) (hC : 0 ≤ C) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (o : Fin d → ℝ) (U : RenGraphNetTube d) (Q : Finset (Fin d → ℤ))
    (hsl : ∀ i,|U.sl δ i| ≤ 2)
    (hhit : ∀ p∈Q,U.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hpoint : ∀ p∈Q,∀ r ≥ δ,((Q.filter fun z=>renGraphPairDistance o δ p z ≤ r).card:ℝ) ≤ K*Q.card*r^s) :
    let L : ℝ := ((2*⌈2*C⌉₊+1)^(d-1):ℕ)
    let Y : Finset ℤ := Q.image (fun p=>p U.chart)
    (Q.card:ℝ) ≤ L*Y.card ∧
      ∀ c r,δ ≤ r  →
        ((Y.filter fun y : ℤ=>|o U.chart+δ*(y:ℝ)-c| ≤ r).card:ℝ) ≤
          (K*L*(4*C+4)^s)*Y.card*r^s := by
  dsimp only
  let L : ℝ := ((2*⌈2*C⌉₊+1)^(d-1):ℕ)
  let π : (Fin d→ℤ)→ℤ := fun p=>p U.chart
  let Y : Finset ℤ := Q.image π
  have hsize : (Q.card:ℝ) ≤ L*Y.card := by
    calc
      _ = ∑ y∈Y,((renParentFibre Q π y).card:ℝ) := by exact_mod_cast Finset.card_eq_sum_card_image π Q
      _  ≤  ∑ _y∈Y,L := Finset.sum_le_sum fun y hy=>by
        dsimp [L,π]
        exact_mod_cast renGraph_longitudinal_fibre_card δ C hδ hC o U Q hhit y
      _ = _ := by simp [mul_comm]
  refine ⟨hsize,?_⟩
  intro c r hr
  let Z := Y.filter fun y : ℤ=>|o U.chart+δ*(y:ℝ)-c| ≤ r
  let A := Q.filter fun p=>|o U.chart+δ*(π p:ℝ)-c| ≤ r
  have hZ : Z=A.image π := by
    ext y
    simp only [Z,Y,A,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hc⟩
      exact ⟨p,⟨hp,hc⟩,rfl⟩
    · rintro ⟨p,⟨hp,hc⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,hc⟩
  have hZA : (Z.card:ℝ) ≤ A.card := by rw [hZ]; exact_mod_cast Finset.card_image_le
  have hr0 := hδ.trans_le hr
  by_cases hA : A.Nonempty
  · obtain ⟨p,hp⟩ := hA
    have hpQ := (Finset.mem_filter.mp hp).1
    have hpre : A⊆Q.filter (fun z=>renGraphPairDistance o δ p z ≤ (4*C+4)*r) := by
      intro z hz
      have hzQ := (Finset.mem_filter.mp hz).1
      have hh := abs_sub ((o U.chart+δ*(π z:ℝ))-c) ((o U.chart+δ*(π p:ℝ))-c)
      rw [show (o U.chart+δ*(π z:ℝ))-c-(o U.chart+δ*(π p:ℝ)-c)=
        RenGraphNetTube.gridPoint o δ z U.chart-RenGraphNetTube.gridPoint o δ p U.chart by simp [π,RenGraphNetTube.gridPoint] <;> ring] at hh
      have hcoord : |RenGraphNetTube.gridPoint o δ z U.chart-RenGraphNetTube.gridPoint o δ p U.chart| ≤ 2*r := by
        linarith [(Finset.mem_filter.mp hz).2,(Finset.mem_filter.mp hp).2]
      refine Finset.mem_filter.mpr ⟨hzQ,?_⟩
      exact (renGraph_longitudinal_distance δ C hδ hC o U hsl p z (hhit p hpQ) (hhit z hzQ) (2*r) (by linarith) hcoord).trans_eq (by ring)
    have hct := hpoint p hpQ ((4*C+4)*r) (by nlinarith)
    have hh : (A.card:ℝ) ≤ (Q.filter fun z=>renGraphPairDistance o δ p z ≤ (4*C+4)*r).card :=
      by exact_mod_cast Finset.card_le_card hpre
    calc
      _  ≤  _ := hZA
      _  ≤  _ := hh.trans hct
      _  ≤  K*(L*Y.card)*((4*C+4)*r)^s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hK) (Real.rpow_nonneg (by positivity) _)
      _ = _ := by rw [Real.mul_rpow (by positivity) hr0.le] <;> ring
  · have he : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change (Z.card:ℝ)≤_
    rw [show Z=∅ by rw [hZ,he,Finset.image_empty],Finset.card_empty,Nat.cast_zero]
    positivity

end
end Falconer
