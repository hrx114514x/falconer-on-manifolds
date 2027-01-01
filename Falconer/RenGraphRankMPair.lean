import Falconer.RenGraphDualWeakRatio
import Falconer.RenRegularCostSubpowerHelpers

namespace Falconer
noncomputable section
open Classical Set Finset Metric
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Extend a true chord subspace to a requested ambient rank. -/
theorem renGraph_subspace_extend (W : Submodule ℝ E) (m : ℕ)
    (hm : Module.finrank ℝ W ≤ m) (hmd : m ≤ d) :
    ∃ V : Submodule ℝ E,W ≤ V ∧ Module.finrank ℝ V=m := by
  have hd : Module.finrank ℝ E=d := by simp
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
  rw [hj] at hmd ⊢
  clear hm hj m
  induction j generalizing W with
  | zero => exact ⟨W,le_rfl,by simp⟩
  | succ j ih =>
      have hW : W≠⊤ := by
        intro he
        rw [he,finrank_top,hd] at hmd
        omega
      obtain ⟨x,hx⟩ : ∃ x:E,x∉W := by
        by_contra! H
        exact hW (eq_top_iff.mpr (fun x _=>H x))
      have hx0 : x≠0 := fun he=>hx (he.symm ▸ W.zero_mem)
      let W' := W⊔(ℝ ∙ x)
      have hdisj : Disjoint W (ℝ ∙ x) := Submodule.disjoint_span_singleton_of_not_mem hx
      have hDim : Module.finrank ℝ W'=Module.finrank ℝ W+1 := by
        have hh := W.finrank_sup_add_finrank_inf_eq (ℝ ∙ x)
        rw [hdisj.eq_bot,finrank_bot,add_zero,finrank_span_singleton hx0] at hh
        exact hh
      obtain ⟨V,hV,hfin⟩ := ih W' (by rw [hDim]; omega)
      exact ⟨V,(show W≤W' from le_sup_left).trans hV,by rw [hfin,hDim]; omega⟩

/-- Enlarging the true affine subspace cannot enlarge its normal
projection of any point of the original bounded tube segment. -/
theorem renGraph_plate_rank_mono (W V : Submodule ℝ E) (hWV : W ≤ V)
    (a v c : E) (e r : ℝ)
    (h : renPlateTubeInside a v e Wᗮ.orthogonalProjection c r) :
    renPlateTubeInside a v e Vᗮ.orthogonalProjection c r := by
  intro z hz
  have hh := h z hz
  have he := Submodule.orthogonalProjection_orthogonalProjection_of_le (Submodule.orthogonal_le hWV) (z-c)
  have hnorm := Vᗮ.orthogonalProjection.le_opNorm (Wᗮ.orthogonalProjection (z-c):E)
  rw [he] at hnorm
  have hprod := mul_le_mul_of_nonneg_right Vᗮ.orthogonalProjection_norm_le
    (norm_nonneg (Wᗮ.orthogonalProjection (z-c):E))
  exact (hnorm.trans (by simpa only [one_mul] using hprod)).trans hh

/-- Pairwise common original tubes lie in an actual rank-M plate
through the chord. The whole bounded segment is controlled, so the
rank-M local decay exponent is available even if q=0. -/
theorem renGraph_common_pair_rankM (b : OrthonormalBasis (Fin d) ℝ E)
    {δ B C : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hB : 0≤B) (hC : 0≤C)
    (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d)
    (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b δ B C o P T F D)
    (s K : ℝ) (hs : 0≤s) (hK : 1≤K)
    (hplate : renGraphPlateProfile b δ C P F D m K s)
    (p p' : Fin d→ℤ) (hp : p∈P) (hp' : p'∈P) :
    let r := max δ (renGraphPairDistance o δ p p')
    ((F p∩F p').card:ℝ)≤K*(renGraphPairPlateCost d B C)^s*D*δ^s*r^(-s) := by
  dsimp only
  let x := RenGraphNetTube.gridPoint o δ p
  let y := RenGraphNetTube.gridPoint o δ p'
  let ρ := ‖y-x‖
  let r := max δ (min 1 ρ)
  let A := renGraphPairPlateCost d B C
  let S := F p∩F p'
  have hr : 0<r := hδ.trans_le (le_max_left _ _)
  have hr1 : r≤1 := max_le hδ1 (min_le_left _ _)
  have hA : 1≤A := by dsimp [A,renGraphPairPlateCost]; nlinarith [show 0≤2*(d:ℝ)*(2*C+1) by positivity,show 0≤8*(1+B)*(d:ℝ)*C by positivity]
  have hA0 : 0<A := by linarith
  obtain ⟨hP,hD,hbound,hcanon,hhit⟩ := hgeom
  have hS : (S.card:ℝ)≤D := by
    rw [←(hhit p hp).2.1]
    exact_mod_cast Finset.card_le_card (show S⊆F p from fun u hu=>(Finset.mem_inter.mp hu).1)
  have hx (u : RenGraphNetTube d) (hu : u∈S) : u.hit δ (C*δ) x :=
    (hhit p hp).2.2 u (Finset.mem_inter.mp hu).1
  have hy (u : RenGraphNetTube d) (hu : u∈S) : u.hit δ (C*δ) y :=
    (hhit p' hp').2.2 u (Finset.mem_inter.mp hu).2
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
  have hcount : (S.card:ℝ)≤K*D*(A*(δ/r))^s := by
    by_cases hwide : 1≤A*(δ/r)
    · have hk : 1≤K*(A*(δ/r))^s := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hwide hs)
      exact hS.trans (by rw [mul_comm K (D:ℝ),mul_assoc]; simpa using mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg D))
    · by_cases hfar : r≤ρ
      · let W := ℝ ∙ (renSampleCellCorner b o δ p'-renSampleCellCorner b o δ p)
        have hsep := hfar.trans (renGraph_pair_coord_le_physical b o δ p p')
        have hne : renSampleCellCorner b o δ p'-renSampleCellCorner b o δ p≠0 :=
          norm_ne_zero_iff.mp (hr.trans_le hsep).ne'
        have hW : Module.finrank ℝ W=1 := finrank_span_singleton hne
        obtain ⟨V,hWV,hV⟩ := renGraph_subspace_extend W m (hW ▸ hm) hmd
        have hsub' : S⊆renGraphLocalPlateTest b δ (2*(d:ℝ)*(C+1)*δ)
            (renSampleCellCorner b o δ p) V (A*(δ/r)) (F p) := by
          intro u hu
          have hh := renGraph_pair_plate_inside b o hδ hC hB hr hr1 p p' u
            (hbound p hp) (hbound p' hp') hsep (hx u hu) (hy u hu)
          refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hu).1,?_⟩
          apply renGraph_plate_rank_mono W V hWV
          apply renPlateTubeInside_mono _ _ _ _ _ ?_ hh
          dsimp [A,renGraphPairPlateCost]
          nlinarith [show 0≤δ/r by positivity]
        have hct := hplate p hp (renSampleCellCorner b o δ p) V hV (A*(δ/r)) hrad (le_of_not_ge hwide)
        exact (by exact_mod_cast Finset.card_le_card hsub' : (S.card:ℝ)≤_).trans hct
      · have heq := hnear hfar
        rw [heq,div_self hδ.ne',mul_one] at hwide
        exact (hwide hA).elim
  change (S.card:ℝ)≤K*A^s*D*δ^s*r^(-s)
  exact hcount.trans_eq (by rw [Real.mul_rpow hA0.le (div_nonneg hδ.le hr.le),
    Real.div_rpow hδ.le hr.le,Real.rpow_neg hr.le]; ring)

end
end Falconer
