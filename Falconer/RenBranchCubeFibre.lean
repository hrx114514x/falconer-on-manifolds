import Falconer.RenBranchGridCoarse
import Falconer.RenAffinePlateGeometry

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Any axis-aligned test cube of width at most one coarse cell meets
at most 4^d distinct actual coarse half-open cells. -/
theorem renBranch_coarse_cube_card_bound (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d→ℝ) (Δ r : ℝ) (hΔ : 0<Δ) (hr : 0≤r) (hrΔ : r≤Δ)
    (P : Finset (Fin d→ℤ)) (c : Fin d→ℝ) :
    renGraphPointCubeCount b o Δ P c r≤4^d := by
  let A := P.filter fun p=>(renPhysicalCell b o Δ p∩
        {x | ∀ i,c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty
  let J := fun i : Fin d=>Finset.Icc ⌊(c i-o i-Δ)/Δ⌋ ⌊(c i+r-o i)/Δ⌋
  have hJ (i : Fin d) : (J i).card≤4 := by
    have hh := renPlate_floorInterval_card (δ:=Δ) hΔ (c i-o i-Δ) (c i+r-o i) (by linarith)
    have hh' : ((J i).card:ℝ)≤4 := hh.trans (by
      apply (le_of_mul_le_mul_right _ hΔ)
      field_simp [hΔ.ne']
      linarith)
    exact_mod_cast hh'
  have hA (p : Fin d→ℤ) (hp : p∈A) (i : Fin d) : p i∈J i := by
    obtain ⟨x,hx,hxc⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨hlo,hhi⟩ := ((renPhysicalCell_iff b o hΔ p x).mp hx) i
    obtain ⟨hclo,hchi⟩ := hxc i
    change o i+Δ*(p i:ℝ)≤b.repr x i at hlo
    change b.repr x i<o i+Δ*(p i:ℝ)+Δ at hhi
    apply Finset.mem_Icc.mpr
    constructor
    · have hh : (c i-o i-Δ)/Δ≤(p i:ℝ) := (div_le_iff₀ hΔ).mpr (by linarith)
      simpa using Int.floor_le_floor hh
    · apply Int.le_floor.mpr
      exact (le_div_iff₀ hΔ).mpr (by linarith)
  let F : A→(∀ i : Fin d,J i) := fun p i=>⟨p.val i,hA p.val p.property i⟩
  have hInj : Function.Injective F := by
    intro p z he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  have hc := Fintype.card_le_of_injective F hInj
  change A.card≤_
  calc
    _ ≤ ∏ i:Fin d,(J i).card := by simpa [Fintype.card_pi] using hc
    _ ≤ ∏ _i:Fin d,4 := Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun i _=>hJ i)
    _ = _ := by simp

/-- Actual fine test cubes pull back to their own actual coarse cells,
and the exact multiplicities of the original occupied parent map
pay the complete count. -/
theorem renBranch_cube_from_coarse_fibres
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d→ℝ) (N n : ℕ) (hn : n≤N)
    (P : Finset (Fin d→ℤ)) (c : Fin d→ℝ) (r : ℝ) (hr : 0≤r)
    (hrΔ : r≤renDepthRadius n) (M : ℕ)
    (hF : ∀ q∈P.image (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n)),
      (P.filter fun p=>RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n) p=q).card≤M) :
    renGraphPointCubeCount b o (renDepthRadius N) P c r≤4^d*M := by
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let π := RenGraphNetTube.coarsePoint o δ Δ
  let Q := P.image π
  let A := P.filter fun p=>(renPhysicalCell b o δ p∩
        {x | ∀ i,c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty
  let B := Q.filter fun q=>(renPhysicalCell b o Δ q∩
        {x | ∀ i,c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty
  have hmap : ∀ p∈A,π p∈B := by
    intro p hp
    obtain ⟨hpP,hx⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,hxc⟩ := hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP, x,
      renBranch_physical_cell_subset b hn o p hx,hxc⟩
  have hfiber (q : Fin d→ℤ) (hq : q∈B) : (A.filter fun p=>π p=q).card≤M :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (hF q (Finset.mem_filter.mp hq).1)
  have hB : B.card≤4^d := renBranch_coarse_cube_card_bound b o Δ r (renDepthRadius_pos n) hr hrΔ Q c
  have hsum := Finset.sum_fiberwise_of_maps_to hmap (fun _=>1:(Fin d→ℤ)→ℕ)
  change A.card≤_
  calc
    _ = ∑ q∈B,(A.filter fun p=>π p=q).card := by simpa using hsum.symm
    _ ≤ ∑ _q∈B,M := Finset.sum_le_sum hfiber
    _ = B.card*M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hB

end
end Falconer
