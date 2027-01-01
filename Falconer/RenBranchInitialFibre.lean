import Falconer.RenBranchCubeFibre
import Falconer.RenGraphZoomLocalNice
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d:ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- Uniform number of actual coarse cells at radius 2^-r, for any
translated fine-grid origin. The ceiling depends only on the physical
support bound, dimension and maximal rejected remainder depth T. -/
def renBranchInitialFibreLoss (d T : ℕ) (B : ℝ) : ℕ :=
  (⌈2*B*(2:ℝ)^T+3⌉₊)^d

theorem renBranchInitialFibreLoss_pos (d T : ℕ) {B:ℝ} (hB:0 ≤ B) :
    0<renBranchInitialFibreLoss d T B := by
  unfold renBranchInitialFibreLoss
  have H : 0<(⌈2*B*(2:ℝ)^T+3⌉₊:ℕ) := by
    by_contra! h
    have h' : ⌈2*B*(2:ℝ)^T+3⌉₊=0 := by omega
    have hh := Nat.le_ceil (2*B*(2:ℝ)^T+3)
    rw [h',Nat.cast_zero] at hh
    linarith [mul_nonneg (show 0 ≤ 2*B by positivity) (show 0 ≤ (2:ℝ)^T by positivity)]
  positivity

/-- Only boundedly many true physical coarse cells intersect the
original support, independently of arbitrary original origin. -/
theorem renBranchInitial_coarse_count
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (o : Fin d→ℝ)
    (P : Finset (Fin d→ℤ)) (N r T : ℕ) (hrN : r ≤ N) (hrT : r ≤ T)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p∈P, ‖renSampleCellCorner basis o (renDepthRadius N) p‖ ≤ B) :
    (P.image (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius r))).card  ≤
      renBranchInitialFibreLoss d T B := by
  let δ := renDepthRadius N
  let Δ := renDepthRadius r
  let π := RenGraphNetTube.coarsePoint (d:=d) o δ Δ
  let Q := P.image π
  let H := ⌈2*B*(2:ℝ)^T+3⌉₊
  let J (i:Fin d) := Finset.Icc ⌊(-B-o i-Δ)/Δ⌋ ⌊(B-o i)/Δ⌋
  have hΔ : 0 < Δ := renDepthRadius_pos r
  have hJ (i:Fin d) : (J i).card ≤ H := by
    have H' := renPlate_floorInterval_card hΔ (-B-o i-Δ) (B-o i) (by linarith)
    have hCalc : ((B-o i)-(-B-o i-Δ))/Δ+2=2*B/Δ+3 := by field_simp [hΔ.ne']; ring
    rw [hCalc] at H'
    have hInv : Δ⁻¹=(2:ℝ)^r := by unfold Δ renDepthRadius; rw [inv_pow,inv_inv]
    have H'' : 2*B/Δ+3 ≤ 2*B*(2:ℝ)^T+3 := by
      rw [div_eq_mul_inv,hInv]
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hrT) (by positivity)
    have hreal : ((J i).card:ℝ) ≤ (H:ℝ) := H'.trans (H''.trans (Nat.le_ceil _))
    exact_mod_cast hreal
  have hQ (q:Fin d→ℤ) (hq:q∈Q) (i:Fin d) : q i∈J i := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hcoord : |RenGraphNetTube.gridPoint o δ p i| ≤ B := by
      have hh := abs_real_inner_le_norm (basis i) (renSampleCellCorner basis o δ p)
      rw [basis.norm_eq_one,one_mul,←basis.repr_apply_apply] at hh
      exact (by simpa [renSampleCellCorner,renGraphLift_coord] using hh :
        |RenGraphNetTube.gridPoint o δ p i| ≤ ‖renSampleCellCorner basis o δ p‖).trans (hbound p hp)
    have hcell := renBushAddress_coordinate hΔ o (RenGraphNetTube.gridPoint o δ p) i
    change RenGraphNetTube.gridPoint o Δ (π p) i ≤ RenGraphNetTube.gridPoint o δ p i ∧
      RenGraphNetTube.gridPoint o δ p i<RenGraphNetTube.gridPoint o Δ (π p) i+Δ at hcell
    rcases hcell with ⟨hlo,hhi⟩
    change o i+Δ*(π p i:ℝ) ≤ _ at hlo
    change _<o i+Δ*(π p i:ℝ)+Δ at hhi
    apply Finset.mem_Icc.mpr
    constructor
    · have hh : (-B-o i-Δ)/Δ ≤ (π p i:ℝ) :=
        (div_le_iff₀ hΔ).mpr (by linarith [(abs_le.mp hcoord).1])
      simpa using Int.floor_le_floor hh
    · apply Int.le_floor.mpr
      exact (le_div_iff₀ hΔ).mpr (by linarith [(abs_le.mp hcoord).2])
  let f : Q→(∀ i:Fin d,J i) := fun q i=>⟨q.val i,hQ q.val q.property i⟩
  have hInj : Function.Injective f := by
    intro q z he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  have hcard := Fintype.card_le_of_injective f hInj
  change Q.card ≤ H^d
  calc
    _  ≤  ∏ i:Fin d,(J i).card := by simpa [Fintype.card_pi] using hcard
    _  ≤  ∏ _i:Fin d,H := Finset.prod_le_prod (fun _ _=>Nat.zero_le _) (fun i _=>hJ i)
    _ = _ := by simp

/-- Choose a largest actual coarse fibre; no original fine address is
moved or introduced before zoom. -/
theorem renBranchInitial_largest_fibre
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (o : Fin d→ℝ)
    (P : Finset (Fin d→ℤ)) (hP : P.Nonempty) (N r T : ℕ) (hrN : r ≤ N) (hrT : r ≤ T)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p∈P, ‖renSampleCellCorner basis o (renDepthRadius N) p‖ ≤ B) :
    ∃ Q∈P.image (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius r)),
      let P₀ := P.filter (fun p=>RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius r) p=Q)
      P₀.Nonempty ∧ P.card ≤ renBranchInitialFibreLoss d T B*P₀.card := by
  let π := RenGraphNetTube.coarsePoint (d:=d) o (renDepthRadius N) (renDepthRadius r)
  let S := P.image π
  let fibre (q:Fin d→ℤ) := P.filter (fun p=>π p=q)
  obtain ⟨Q,hQ,hmax⟩ := S.exists_max_image (fun q=>(fibre q).card) (hP.image _)
  have hF : (fibre Q).Nonempty := by
    obtain ⟨p,hp,h⟩ := Finset.mem_image.mp hQ
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩
  have hsum : P.card=∑ q∈S,(fibre q).card := by
    have H := Finset.sum_fiberwise_of_maps_to (show ∀ p∈P,π p∈S from
      fun p hp=>Finset.mem_image_of_mem _ hp) (fun _=>1: (Fin d→ℤ)→ℕ)
    simpa [fibre] using H.symm
  refine ⟨Q,hQ,hF,?_⟩
  change P.card ≤ renBranchInitialFibreLoss d T B*(fibre Q).card
  calc
    _ = _ := hsum
    _  ≤  ∑ _q∈S,(fibre Q).card := Finset.sum_le_sum (fun q hq=>hmax q hq)
    _ = S.card*(fibre Q).card := by simp
    _  ≤  _ := Nat.mul_le_mul_right _ (renBranchInitial_coarse_count basis o P N r T hrN hrT hB hbound)

/-- Exact normalized integer remainder. A point in the selected
physical coarse parent lands at a nonnegative address strictly below
2^(Tm), hence its complete uniform tree has root address zero. -/
theorem renBranchInitial_zoom_root (o : Fin d→ℝ) (N T m r : ℕ)
    (hrN : r ≤ N) (hdepth : N-r=T*m)
    (Q p:Fin d→ℤ)
    (hp : RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius r) p=Q) :
    (∀ i, 0 ≤ RenGraphNetTube.zoomPoint N r Q p i ∧
      RenGraphNetTube.zoomPoint N r Q p i<(2^(T*m):ℤ)) ∧
    renBranchAddr T m (RenGraphNetTube.zoomPoint N r Q p)=0 := by
  rw [renBranch_coarsePoint_eq hrN] at hp
  have haddr (i:Fin d) : p i/(2^(T*m):ℤ)=Q i := by
    have H := congrFun hp i
    simpa [renBranchAddr,hdepth] using H
  have hrem (i:Fin d) :
      RenGraphNetTube.zoomPoint N r Q p i = p i%(2^(T*m):ℤ) := by
    have H := Int.emod_add_ediv (p i) (2^(T*m):ℤ)
    rw [haddr] at H
    unfold RenGraphNetTube.zoomPoint
    rw [hdepth]
    linarith
  have hpow : (0:ℤ)<2^(T*m) := by positivity
  have H (i:Fin d) : 0 ≤ RenGraphNetTube.zoomPoint N r Q p i ∧
      RenGraphNetTube.zoomPoint N r Q p i<(2^(T*m):ℤ) := by
    rw [hrem]
    exact ⟨Int.emod_nonneg _ hpow.ne',Int.emod_lt_of_pos _ hpow⟩
  refine ⟨H,?_⟩
  funext i
  unfold renBranchAddr
  rw [Int.ediv_eq_zero_of_lt_abs (H i).1 (by simpa [abs_of_pos hpow] using (H i).2)]
  rfl

end
end Falconer
