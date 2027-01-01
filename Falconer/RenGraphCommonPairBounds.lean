import Falconer.RenGraphSharpPairReal
import Falconer.RenGraphPairPlate
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def renGraphPairDistance (o : Fin d → ℝ) (δ : ℝ) (p p' : Fin d → ℤ) : ℝ :=
  min 1 ‖RenGraphNetTube.gridPoint o δ p'-RenGraphNetTube.gridPoint o δ p‖

def renGraphPairPlateCost (d : ℕ) (B C : ℝ) : ℝ :=
  1+2*(d:ℝ)*(2*C+1)+8*(1+B)*d*C

def renGraphPairPackingCost (d : ℕ) (C : ℝ) : ℝ :=
  1+d*((32*C+3)*(4*C+3))^(d-1)+d*(7*(4*C+3))^(d-1)*(4*C+1)^(d-1)

/-- Physical Euclidean corner separation dominates the exact
max-coordinate separation of the same grid labels. -/
theorem renGraph_pair_coord_le_physical (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (p p' : Fin d → ℤ) :
    ‖RenGraphNetTube.gridPoint o δ p'-RenGraphNetTube.gridPoint o δ p‖≤
      ‖renSampleCellCorner b o δ p'-renSampleCellCorner b o δ p‖ := by
  let x := renSampleCellCorner b o δ p'
  let y := renSampleCellCorner b o δ p
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := abs_real_inner_le_norm (b i) (x-y)
  rw [b.norm_eq_one,one_mul,←b.repr_apply_apply,map_sub] at h
  change |b.repr x i-b.repr y i|≤_ at h
  have hx : b.repr x i=RenGraphNetTube.gridPoint o δ p' i := renGraphLift_coord b _ _
  have hy : b.repr y i=RenGraphNetTube.gridPoint o δ p i := renGraphLift_coord b _ _
  rw [hx,hy] at h
  simpa [Real.norm_eq_abs] using h

set_option maxHeartbeats 800000 in
/-- Both exact bounds in Ren (2.2) for the same nice graph and
the same pair of original occupied point labels. Clipping distance
at one and including δ handles diagonals and near pairs. -/
theorem renGraph_common_pair_bounds (b : OrthonormalBasis (Fin d) ℝ E)
    {δ B C : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hB : 0≤B) (hC : 0≤C)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b δ B C o P T F D)
    (q K : ℝ) (hq : 0≤q) (hK : 1≤K)
    (hplate : renGraphPlateProfile b δ C P F D 1 K q)
    (p p' : Fin d → ℤ) (hp : p∈P) (hp' : p'∈P) :
    let r := max δ (renGraphPairDistance o δ p p')
    ((F p∩F p').card:ℝ)≤K*(renGraphPairPlateCost d B C)^q*D*δ^q*r^(-q) ∧
    ((F p∩F p').card:ℝ)≤renGraphPairPackingCost d C*r^(-((d-1:ℕ):ℝ)) := by
  dsimp only
  let x := RenGraphNetTube.gridPoint o δ p
  let y := RenGraphNetTube.gridPoint o δ p'
  let ρ := ‖y-x‖
  let r := max δ (min 1 ρ)
  let A := renGraphPairPlateCost d B C
  let H := renGraphPairPackingCost d C
  let S := F p∩F p'
  have hr : 0<r := hδ.trans_le (le_max_left _ _)
  have hrδ : δ≤r := le_max_left _ _
  have hr1 : r≤1 := max_le hδ1 (min_le_left _ _)
  have hA : 1≤A := by dsimp [A,renGraphPairPlateCost]; nlinarith [show 0≤2*(d:ℝ)*(2*C+1) by positivity,show 0≤8*(1+B)*(d:ℝ)*C by positivity]
  have hA0 : 0<A := by linarith
  have hH : 0≤H := by dsimp [H,renGraphPairPackingCost]; positivity
  have hrt : 0≤(d-1:ℕ) := Nat.zero_le _
  obtain ⟨hP,hD,hbound,hcanon,hhit⟩ := hgeom
  have hsub : S⊆T := fun u hu => (hhit p hp).1 (Finset.mem_inter.mp hu).1
  have hS : (S.card:ℝ)≤D := by
    rw [←(hhit p hp).2.1]
    exact_mod_cast Finset.card_le_card (show S⊆F p from fun u hu=>(Finset.mem_inter.mp hu).1)
  have hx (u : RenGraphNetTube d) (hu : u∈S) : u.hit δ (C*δ) x :=
    (hhit p hp).2.2 u (Finset.mem_inter.mp hu).1
  have hy (u : RenGraphNetTube d) (hu : u∈S) : u.hit δ (C*δ) y :=
    (hhit p' hp').2.2 u (Finset.mem_inter.mp hu).2
  have hcanonS (u : RenGraphNetTube d) (hu : u∈S) : u.canonical := (hcanon u (hsub hu)).1
  have hsS (u : RenGraphNetTube d) (hu : u∈S) : ∀i, |u.sl δ i|≤2 := (hcanon u (hsub hu)).2
  have hnear : ¬r≤ρ → r=δ := by
    intro h
    have hh : min 1 ρ≤ρ := min_le_right _ _
    have hn : min 1 ρ≤δ := by
      by_contra! hn
      apply h
      change max δ (min 1 ρ)≤ρ
      exact max_le (hn.le.trans hh) hh
    exact max_eq_left hn
  have hrad : δ≤A*(δ/r) := by
    have h1 : δ≤δ/r := (le_div_iff₀ hr).mpr (by nlinarith [mul_le_mul_of_nonneg_left hr1 hδ.le])
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hA (div_nonneg hδ.le hr.le))
  constructor
  · change (S.card:ℝ)≤K*A^q*D*δ^q*r^(-q)
    have hcount : (S.card:ℝ)≤K*D*(A*(δ/r))^q := by
      by_cases hwide : 1≤A*(δ/r)
      · have hk : 1≤K*(A*(δ/r))^q := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hwide hq)
        exact hS.trans (by
          rw [mul_comm K (D:ℝ),mul_assoc]
          simpa using mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg D))
      · by_cases hfar : r≤ρ
        · let W := ℝ ∙ (renSampleCellCorner b o δ p'-renSampleCellCorner b o δ p)
          have hsep := hfar.trans (renGraph_pair_coord_le_physical b o δ p p')
          have hne : renSampleCellCorner b o δ p'-renSampleCellCorner b o δ p≠0 :=
            norm_ne_zero_iff.mp (hr.trans_le hsep).ne'
          have hW : Module.finrank ℝ W=1 := finrank_span_singleton hne
          have hsub' : S⊆renGraphLocalPlateTest b δ (2*(d:ℝ)*(C+1)*δ)
              (renSampleCellCorner b o δ p) W (A*(δ/r)) (F p) := by
            intro u hu
            have hh := renGraph_pair_plate_inside b o hδ hC hB hr hr1 p p' u
              (hbound p hp) (hbound p' hp') hsep (hx u hu) (hy u hu)
            refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).1,?_⟩
            apply renPlateTubeInside_mono _ _ _ _ _ ?_ hh
            dsimp [A,renGraphPairPlateCost]
            nlinarith [show 0≤δ/r by positivity]
          have hct := hplate p hp (renSampleCellCorner b o δ p) W hW (A*(δ/r)) hrad (le_of_not_ge hwide)
          exact (by exact_mod_cast Finset.card_le_card hsub' : (S.card:ℝ)≤_).trans hct
        · have heq := hnear hfar
          rw [heq,div_self hδ.ne',mul_one] at hwide
          exact (hwide hA).elim
    exact hcount.trans_eq (by rw [Real.mul_rpow hA0.le (div_nonneg hδ.le hr.le),
      Real.div_rpow hδ.le hr.le,Real.rpow_neg hr.le]; ring)
  · change (S.card:ℝ)≤H*r^(-((d-1:ℕ):ℝ))
    by_cases hfar : r≤ρ ∧ 4*(C*δ)≤r
    · have hh := RenGraphNetTube.hit_pair_card_sharp_real S (x:=x) (y:=y) hδ hC hr hr1 hfar.2
        (by simpa [ρ,norm_sub_rev] using hfar.1) hcanonS hsS hx hy
      exact hh.trans (mul_le_mul_of_nonneg_right (by
        dsimp [H,renGraphPairPackingCost]
        nlinarith [show 0≤(d:ℝ)*(7*(4*C+3))^(d-1)*(4*C+1)^(d-1) by positivity])
        (Real.rpow_nonneg hr.le _))
    · have hR : r≤(4*C+1)*δ := by
        by_cases hf : r≤ρ
        · have hsmall : ¬4*(C*δ)≤r := fun h => hfar ⟨hf,h⟩
          linarith [lt_of_not_ge hsmall]
        · rw [hnear hf]
          nlinarith
      have hh := RenGraphNetTube.hit_card_sharp_near_real S hδ hδ1 hC hcanonS hsS hx
      have hh' : δ^(-((d-1:ℕ):ℝ))≤(4*C+1)^(d-1)*r^(-((d-1:ℕ):ℝ)) := by
        rw [Real.rpow_neg hδ.le,Real.rpow_neg hr.le,Real.rpow_natCast,Real.rpow_natCast]
        rw [←div_eq_mul_inv]
        apply (le_div_iff₀ (pow_pos hr _)).mpr
        rw [inv_mul_eq_div]
        apply (div_le_iff₀ (pow_pos hδ _)).mpr
        rw [←mul_pow]
        exact pow_le_pow_left₀ hr.le hR _
      calc
        _ ≤ _ := hh
        _ ≤ (d:ℝ)*(7*(4*C+3))^(d-1)*((4*C+1)^(d-1)*r^(-((d-1:ℕ):ℝ))) :=
          mul_le_mul_of_nonneg_left hh' (by positivity)
        _ ≤ _ := by
          rw [←mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
          dsimp [H,renGraphPairPackingCost]
          nlinarith [show 0≤(d:ℝ)*((32*C+3)*(4*C+3))^(d-1) by positivity]

end
end Falconer
