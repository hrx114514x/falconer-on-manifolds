import Falconer.RenCoarseTubeEnergyMean
import Falconer.RenCoarseBadTubeLower

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual Claim 2 of Ren §4.3: discard high longitudinal-energy
tube labels and retain half original coarse points, each still with
a quarter of the original degree of good-projection labels. -/
theorem ren_coarse_low_energy_refine
    (b : OrthonormalBasis (Fin d) ℝ E) (N : ℕ)
    (B C Kp Kt q t : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hKp : 1≤Kp) (hKt : 1≤Kt) (hq : 0≤q) (hqt : q≤t)
    (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (F G : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius N) o P Kp t)
    (hplate : renGraphPlateProfile b (renDepthRadius N) C P F D 1 Kt q)
    (hG : ∀ p∈P,G p⊆F p ∧ (D:ℝ)≤2*(G p).card) :
    let δ := renDepthRadius N
    let M := (Kt*(renGraphPairPlateCost d B C)^q*D*δ^q)*((1+(N+1:ℕ)*2^t)*(Kp*4^t))
    let Λ := 128*M^2*(P.card:ℝ)^2/(D:ℝ)^2
    ∃ P' : Finset (Fin d→ℤ), ∃ G' : (Fin d→ℤ)→Finset (RenGraphNetTube d),
      P'⊆P ∧ (P.card:ℝ)≤2*P'.card ∧
      ∀ p∈P', G' p⊆G p ∧ (D:ℝ)≤4*(G' p).card ∧
        ∀ u∈G' p, renCoarseTubePointEnergy δ (t-q) o P G u≤Λ := by
  dsimp only
  let δ := renDepthRadius N
  let M := (Kt*(renGraphPairPlateCost d B C)^q*D*δ^q)*((1+(N+1:ℕ)*2^t)*(Kp*4^t))
  let Λ := 128*M^2*(P.card:ℝ)^2/(D:ℝ)^2
  let e := fun u=>renCoarseTubePointEnergy δ (t-q) o P G u
  let Bad := T.filter fun u=>Λ<e u
  let Pbad := P.filter fun p=>(D:ℝ)/4≤((F p∩Bad).card:ℝ)
  let P' := P.filter fun p=>¬(D:ℝ)/4≤((F p∩Bad).card:ℝ)
  let G' := fun p=>(G p).filter fun u=>¬Λ<e u
  have hδ := renDepthRadius_pos N
  have hP0 : 0<(P.card:ℝ) := by exact_mod_cast hgeom.1.card_pos
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hgeom.2.1
  have hM : 0<M := by dsimp [M,renGraphPairPlateCost]; positivity
  have hΛ : 0<Λ := by dsimp [Λ]; positivity
  have hmean := ren_coarse_tube_energy_mean b N B C Kp Kt q t hB hC hKp hKt hq hqt o P T F G D hgeom hpoint hplate
    (fun p hp=>(hG p hp).1)
  have he0 (u : RenGraphNetTube d) : 0≤e u := by
    unfold e renCoarseTubePointEnergy
    exact Finset.sum_nonneg fun p _=>Finset.sum_nonneg fun z _=>Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _
  have hBad : Λ*(Bad.card:ℝ)≤M*(P.card:ℝ)^2 := by
    calc
      _ = ∑ _u∈Bad,Λ := by simp [mul_comm]
      _ ≤ ∑ u∈Bad,e u := Finset.sum_le_sum fun u hu=>(Finset.mem_filter.mp hu).2.le
      _ ≤ ∑ u∈T,e u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u _ _=>he0 u)
      _ ≤ _ := hmean
  have hsmall : ¬(P.card:ℝ)≤2*Pbad.card := by
    intro hbad
    have hh := ren_coarse_bad_tube_lower b N B C Kp Kt q t hB hC hKp hKt hq hqt o P Pbad T Bad F D hgeom hpoint hplate
      (Finset.filter_subset _ _) (1/2) ((D:ℝ)/4) (by norm_num) (by positivity)
      (by linarith) (fun p hp=>(Finset.mem_filter.mp hp).2)
    have hh' : ((1/2:ℝ)*(D/4))^2≤(Bad.card:ℝ)*M := hh.trans_eq (by dsimp [M]; ring)
    have hpay := (mul_le_mul_of_nonneg_left hh' hΛ.le).trans
      (show Λ*((Bad.card:ℝ)*M)≤M*(M*(P.card:ℝ)^2) by
        rw [show Λ*((Bad.card:ℝ)*M)=M*(Λ*Bad.card) by ring]
        exact mul_le_mul_of_nonneg_left hBad hM.le)
    have he : Λ*((1/2:ℝ)*(D/4))^2=2*(M^2*(P.card:ℝ)^2) := by
      dsimp [Λ]
      field_simp [hD0.ne']
      ring
    rw [he] at hpay
    nlinarith [show 0<M^2*(P.card:ℝ)^2 by positivity]
  have hcard : Pbad.card+P'.card=P.card := Finset.filter_card_add_filter_neg_card_eq_card (s:=P) _
  have hcard' : (Pbad.card:ℝ)+P'.card=P.card := by exact_mod_cast hcard
  have hsize : (P.card:ℝ)≤2*P'.card := by linarith [lt_of_not_ge hsmall]
  refine ⟨P',G',Finset.filter_subset _ _,hsize,?_⟩
  intro p hp
  obtain ⟨hpP,hpbad⟩ := Finset.mem_filter.mp hp
  have hGsub := (hG p hpP).1
  have hGdeg := (hG p hpP).2
  let H := (G p).filter fun u=>Λ<e u
  have hHsub : H⊆F p∩Bad := by
    intro u hu
    obtain ⟨huG,huB⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_inter.mpr ⟨hGsub huG,Finset.mem_filter.mpr ⟨(hgeom.2.2.2.2 p hpP).1 (hGsub huG),huB⟩⟩
  have hH : (H.card:ℝ)≤(F p∩Bad).card := by exact_mod_cast Finset.card_le_card hHsub
  have hcnt : H.card+(G' p).card=(G p).card := Finset.filter_card_add_filter_neg_card_eq_card (s:=G p) _
  have hcnt' : (H.card:ℝ)+(G' p).card=(G p).card := by exact_mod_cast hcnt
  refine ⟨Finset.filter_subset _ _,?_,?_⟩
  · linarith [lt_of_not_ge hpbad]
  · intro u hu
    exact le_of_not_gt (Finset.mem_filter.mp hu).2

end
end Falconer
