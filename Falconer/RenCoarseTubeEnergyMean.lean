import Falconer.RenGraphDualWeakRatio

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def renCoarseTubePointEnergy (δ s : ℝ) (o : Fin d→ℝ)
    (P : Finset (Fin d→ℤ)) (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (u : RenGraphNetTube d) : ℝ :=
  ∑ p∈P.filter (fun p=>u∈F p),∑ z∈P.filter (fun p=>u∈F p),
    (max δ (renGraphPairDistance o δ p z))^(-s)

/-- The exact finite graph sum of tube-wise longitudinal point
energies is bounded by the original point/tube profile. The
good-projection filter G can be arbitrary subedges, preserving
every original geometric pair witness. -/
theorem ren_coarse_tube_energy_mean
    (b : OrthonormalBasis (Fin d) ℝ E) (N : ℕ)
    (B C Kp Kt q t : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hKp : 1≤Kp) (hKt : 1≤Kt) (hq : 0≤q) (hqt : q≤t)
    (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (F G : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius N) o P Kp t)
    (hplate : renGraphPlateProfile b (renDepthRadius N) C P F D 1 Kt q)
    (hG : ∀ p∈P,G p⊆F p) :
    ∑ u∈T,renCoarseTubePointEnergy (renDepthRadius N) (t-q) o P G u≤
      (Kt*(renGraphPairPlateCost d B C)^q*D*(renDepthRadius N)^q)*
        ((1+(N+1:ℕ)*2^t)*(Kp*4^t))*(P.card:ℝ)^2 := by
  let δ := renDepthRadius N
  let A := renGraphPairPlateCost d B C
  let L := (1+(N+1:ℕ)*2^t)*(Kp*4^t)
  let a := Kt*A^q*D*δ^q
  have hδ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0≤t := hq.trans hqt
  have ha : 0≤a := by dsimp [a,A,renGraphPairPlateCost]; positivity
  have hpair (p z : Fin d→ℤ) (hp : p∈P) (hz : z∈P) :
      ((G p∩G z).card:ℝ)*(max δ (renGraphPairDistance o δ p z))^(-(t-q))≤
      a*(max δ (renGraphPairDistance o δ p z))^(-t) := by
    let r := max δ (renGraphPairDistance o δ p z)
    have hr : 0<r := hδ.trans_le (le_max_left _ _)
    obtain ⟨h1,h2⟩ := renGraph_common_pair_bounds b hδ hδ1 hB hC o P T F D hgeom q Kt hq hKt hplate p z hp hz
    have hh : ((G p∩G z).card:ℝ)≤(F p∩F z).card := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter (hG p hp) (hG z hz))
    have hc : ((G p∩G z).card:ℝ)≤a*r^(-q) := hh.trans h1
    calc
      _ ≤ (a*r^(-q))*r^(-(t-q)) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le _)
      _ = _ := by rw [mul_assoc,←Real.rpow_add hr,show -q+ -(t-q)= -t by ring]
  have henergy (p : Fin d→ℤ) (hp : p∈P) :=
    ren_dual_dyadic_energy P p (renGraphPairDistance o δ) N t (Kp*4^t) ht
      (one_le_mul_of_one_le_of_one_le hKp (Real.one_le_rpow (by norm_num) ht))
      (renGraph_pair_ball_count b hδ o P Kp t hKp ht hpoint p)
      (fun z _=>by unfold renGraphPairDistance; positivity)
  have he (u : RenGraphNetTube d) : renCoarseTubePointEnergy δ (t-q) o P G u=
      ∑ p∈P,∑ z∈P,if u∈G p∩G z then (max δ (renGraphPairDistance o δ p z))^(-(t-q)) else 0 := by
    unfold renCoarseTubePointEnergy
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h1 : u∈G p
    · simp only [h1,if_true,Finset.sum_filter,Finset.mem_inter,true_and]
    · simp [h1]
  change ∑ u∈T,renCoarseTubePointEnergy δ (t-q) o P G u≤_
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p∈P,∑ z∈P,∑ u∈T,
        if u∈G p∩G z then (max δ (renGraphPairDistance o δ p z))^(-(t-q)) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = ∑ p∈P,∑ z∈P,((G p∩G z).card:ℝ)*(max δ (renGraphPairDistance o δ p z))^(-(t-q)) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro z hz
      rw [←Finset.sum_filter]
      have he : T.filter (fun u=>u∈G p∩G z)=G p∩G z := by
        ext u
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun hu=>⟨(hgeom.2.2.2.2 p hp).1 (hG p hp (Finset.mem_inter.mp hu).1),hu⟩⟩
      rw [he,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ p∈P,∑ z∈P,a*(max δ (renGraphPairDistance o δ p z))^(-t) :=
      Finset.sum_le_sum fun p hp=>Finset.sum_le_sum fun z hz=>hpair p z hp hz
    _ = ∑ p∈P,a*∑ z∈P,(max δ (renGraphPairDistance o δ p z))^(-t) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
    _ ≤ ∑ _p∈P,a*(L*P.card) := Finset.sum_le_sum fun p hp=>mul_le_mul_of_nonneg_left (henergy p hp) ha
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; dsimp [L,a]; ring

end
end Falconer
