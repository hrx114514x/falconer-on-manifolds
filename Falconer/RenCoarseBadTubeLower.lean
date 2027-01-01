import Falconer.RenGraphDualWeakRatio
import Falconer.RenDualIncidenceVariable

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Any bad tube family incident with degree at least L₀ to a
positive fraction of the original coarse points has lower cardinality
forced by actual geometric common-edge counts. No equal-degree
re-thinning of the bad subgraph is necessary. -/
theorem ren_coarse_bad_tube_lower
    (b : OrthonormalBasis (Fin d) ℝ E) (N : ℕ)
    (B C Kp Kt q t : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hKp : 1≤Kp) (hKt : 1≤Kt) (hq : 0≤q) (hqt : q≤t)
    (o : Fin d→ℝ) (P Pbad : Finset (Fin d→ℤ)) (T Bad : Finset (RenGraphNetTube d))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius N) o P Kp t)
    (hplate : renGraphPlateProfile b (renDepthRadius N) C P F D 1 Kt q)
    (hsub : Pbad⊆P) (a₀ D₀ : ℝ) (ha : 0≤a₀) (hD₀ : 0≤D₀)
    (hPbad : a₀*P.card≤(Pbad.card:ℝ))
    (hdegree : ∀ p∈Pbad,D₀≤((F p∩Bad).card:ℝ)) :
    (a₀*D₀)^2≤(Bad.card:ℝ)*(Kt*(renGraphPairPlateCost d B C)^q*D*(renDepthRadius N)^q)*
      ((1+(N+1:ℕ)*2^t)*(Kp*4^t)) := by
  let δ := renDepthRadius N
  let A := renGraphPairPlateCost d B C
  let L := (1+(N+1:ℕ)*2^t)*(Kp*4^t)
  let a := Kt*A^q*D*δ^q
  let G := fun p=>F p∩Bad
  have hδ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0≤t := hq.trans hqt
  have ha' : 0≤a := by dsimp [a,A,renGraphPairPlateCost]; positivity
  have hL : 0≤L := by dsimp [L]; positivity
  have hP0 : 0<(P.card:ℝ) := by exact_mod_cast hgeom.1.card_pos
  have hpair (p z : Fin d→ℤ) (hp : p∈P) (hz : z∈P) :
      ((G p∩G z).card:ℝ)≤a*(max δ (renGraphPairDistance o δ p z))^(-t) := by
    let r := max δ (renGraphPairDistance o δ p z)
    have hr : 0<r := hδ.trans_le (le_max_left _ _)
    have hr1 : r≤1 := max_le hδ1 (min_le_left _ _)
    obtain ⟨h1,h2⟩ := renGraph_common_pair_bounds b hδ hδ1 hB hC o P T F D hgeom q Kt hq hKt hplate p z hp hz
    have hh : ((G p∩G z).card:ℝ)≤(F p∩F z).card := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left)
    have hc : ((G p∩G z).card:ℝ)≤a*r^(-q) := hh.trans h1
    exact hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) ha')
  have henergy (p : Fin d→ℤ) (hp : p∈P) :=
    ren_dual_dyadic_energy P p (renGraphPairDistance o δ) N t (Kp*4^t) ht
      (one_le_mul_of_one_le_of_one_le hKp (Real.one_le_rpow (by norm_num) ht))
      (renGraph_pair_ball_count b hδ o P Kp t hKp ht hpoint p)
      (fun z _=>by unfold renGraphPairDistance; positivity)
  have hsum : ∑ p∈Pbad,∑ z∈Pbad,((G p∩G z).card:ℝ)≤a*L*(P.card:ℝ)^2 := by
    calc
      _ ≤ ∑ p∈Pbad,∑ z∈Pbad,a*(max δ (renGraphPairDistance o δ p z))^(-t) :=
        Finset.sum_le_sum fun p hp=>Finset.sum_le_sum fun z hz=>hpair p z (hsub hp) (hsub hz)
      _ ≤ ∑ p∈Pbad,∑ z∈P,a*(max δ (renGraphPairDistance o δ p z))^(-t) :=
        Finset.sum_le_sum fun p _=>Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _=>by positivity)
      _ ≤ ∑ p∈P,∑ z∈P,a*(max δ (renGraphPairDistance o δ p z))^(-t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>Finset.sum_nonneg fun z _=>by positivity)
      _ = ∑ p∈P,a*∑ z∈P,(max δ (renGraphPairDistance o δ p z))^(-t) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
      _ ≤ ∑ _p∈P,a*(L*P.card) := Finset.sum_le_sum fun p hp=>mul_le_mul_of_nonneg_left (henergy p hp) ha'
      _ = _ := by simp; ring
  have hCS := ren_dual_incidence_energy_variable Pbad Bad G (fun p hp=>Finset.inter_subset_right)
  have hdeg : (a₀*D₀)*P.card≤∑ p∈Pbad,((G p).card:ℝ) := by
    calc
      _ = (a₀*P.card)*D₀ := by ring
      _ ≤ (Pbad.card:ℝ)*D₀ := mul_le_mul_of_nonneg_right hPbad hD₀
      _ = ∑ _p∈Pbad,D₀ := by simp
      _ ≤ _ := Finset.sum_le_sum hdegree
  have hh := (pow_le_pow_left₀ (show 0≤(a₀*D₀)*P.card by positivity) hdeg 2).trans
    (hCS.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)))
  apply le_of_mul_le_mul_right _ (pow_pos hP0 2)
  exact (show (a₀*D₀)^2*(P.card:ℝ)^2=((a₀*D₀)*P.card)^2 by ring).le.trans
    (hh.trans_eq (by dsimp only [a,L]; ring))

end
end Falconer
