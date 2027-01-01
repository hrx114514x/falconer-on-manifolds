import Falconer.RenScalarPlanarGeometry

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι κ ω : Type*} [Fintype ι] [Fintype κ] [Fintype ω]

def renPlanarProductPoint (S : ℝ) (x : ι → ℝ) (y : κ → ℝ) (p : ι×κ) : E :=
  renPlanarVec (x p.1/S) (y p.2/S)

theorem renPlanarProductPoint_norm {S R : ℝ} (hS : 0 < S) (hRS : 2*R  ≤  S)
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀i,|x i|  ≤  R) (hy : ∀j,|y j|  ≤  R) (p : ι×κ) :
    ‖renPlanarProductPoint S x y p‖  ≤  1 := by
  apply (renPlanar_norm_le _).trans
  unfold renPlanarProductPoint
  simp only [renPlanarVec_zero,renPlanarVec_one,abs_div,abs_of_pos hS]
  rw [←add_div,div_le_one hS]
  linarith [hx p.1,hy p.2]

theorem renPlanarProductPoint_sep {S h : ℝ} (hS : 0 < S) (hh : 0 < h)
    (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀i j,i≠j → h  ≤  |x i-x j|) (hy : ∀i j,i≠j → h  ≤  |y i-y j|)
    (p q : ι×κ) (hpq : p≠q) :
    h/S  ≤  dist (renPlanarProductPoint S x y p) (renPlanarProductPoint S x y q) := by
  let P:=renPlanarProductPoint S x y p
  let Q:=renPlanarProductPoint S x y q
  have H (i : Fin 2) : |P i-Q i|  ≤  dist P Q := by
    have H := PiLp.norm_apply_le (P-Q) i
    simpa [PiLp.sub_apply,Real.norm_eq_abs,dist_eq_norm] using H
  by_cases h₀ : p.1=q.1
  · have h₁ : p.2≠q.2 := fun he=>hpq (Prod.ext h₀ he)
    have H' := H 1
    change |y p.2/S-y q.2/S|  ≤  dist P Q at H'
    rw [←sub_div,abs_div,abs_of_pos hS] at H'
    exact (div_le_div_of_nonneg_right (hy _ _ h₁) hS.le).trans H'
  · have H' := H 0
    change |x p.1/S-x q.1/S|  ≤  dist P Q at H'
    rw [←sub_div,abs_div,abs_of_pos hS] at H'
    exact (div_le_div_of_nonneg_right (hx _ _ h₀) hS.le).trans H'

theorem renPlanarProductPoint_injective {S h : ℝ} (hS : 0 < S) (hh : 0 < h)
    (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀i j,i≠j → h  ≤  |x i-x j|) (hy : ∀i j,i≠j → h  ≤  |y i-y j|) :
    Function.Injective (renPlanarProductPoint S x y) := by
  intro p q he
  by_contra hn
  have H := renPlanarProductPoint_sep hS hh x y hx hy p q hn
  rw [he,dist_self] at H
  exact (not_le_of_gt (div_pos hh hS)) H

theorem renPlanarProduct_cover_eq {S h : ℝ} (hS : 0 < S) (hh : 0 < h)
    (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀i j,i≠j → h  ≤  |x i-x j|) (hy : ∀i j,i≠j → h  ≤  |y i-y j|)
    (G : Finset (ι×κ)) :
    renBSGBallNum (h/(4*S)) ((G.image (renPlanarProductPoint S x y)):Set E)=G.card := by
  rw [renBSGBallNum_metric_separated _ (by positivity)]
  · exact Finset.card_image_of_injective _ (renPlanarProductPoint_injective hS hh x y hx hy)
  · intro p hp q hq hpq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    have H := renPlanarProductPoint_sep hS hh x y hx hy a b (fun he=>hpq (congrArg _ he))
    apply lt_of_lt_of_le _ H
    calc
      _ = (h/S)/2 := by ring
      _ < h/S := by linarith [div_pos hh hS]

theorem renPlanarProduct_ball_cap {S h C α : ℝ} (hS : 0 < S) (hh : 0 < h)
    (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀i j,i≠j → h  ≤  |x i-x j|) (hy : ∀i j,i≠j → h  ≤  |y i-y j|)
    (hball : ∀r≥h,∀c,((Finset.univ.filter (fun i : ι=>|x i-c|  ≤  r)).card:ℝ)  ≤
      C*r^α*Fintype.card ι)
    (r : ℝ) (hr : h/(4*S)  ≤  r) (c : E) :
    let K := (Finset.univ : Finset (ι×κ)).image (renPlanarProductPoint S x y)
    (renBSGBallNum (h/(4*S)) (↑(K.filter (fun p=>dist p c  ≤  r)):Set E):ℝ)
      ≤   C*(4*S)^α*r^α*((Fintype.card ι:ℝ)*Fintype.card κ) := by
  dsimp only
  let G := (Finset.univ : Finset (ι×κ)).filter (fun p=>dist (renPlanarProductPoint S x y p) c  ≤  r)
  let K := (Finset.univ : Finset (ι×κ)).image (renPlanarProductPoint S x y)
  have hG : G.image (renPlanarProductPoint S x y)=K.filter (fun p=>dist p c  ≤  r) := by
    ext z
    simp only [G,K,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,rfl⟩,hp⟩
    · rintro ⟨⟨p,rfl⟩,hp⟩
      exact ⟨p,hp,rfl⟩
  change (renBSGBallNum (h/(4*S)) (↑(K.filter (fun p=>dist p c  ≤  r)):Set E):ℝ)  ≤  _
  rw [←hG,renPlanarProduct_cover_eq hS hh x y hx hy]
  have hS4 : 0 < 4*S := by positivity
  have hr0 : 0 < r := (by positivity : 0 < h/(4*S)).trans_le hr
  have hhr : h  ≤  4*S*r := by have H := (div_le_iff₀ hS4).mp hr; linarith
  let I := Finset.univ.filter (fun i : ι=>|x i-S*c 0|  ≤  4*S*r)
  have hsub : G⊆I.product (Finset.univ : Finset κ) := by
    intro p hp
    have H := (mem_filter.mp hp).2
    have H' := PiLp.norm_apply_le (renPlanarProductPoint S x y p-c) 0
    have Hd : |x p.1/S-c 0|  ≤  r := by
      apply le_trans _ H
      simpa [renPlanarProductPoint,PiLp.sub_apply,Real.norm_eq_abs,dist_eq_norm] using H'
    have he : x p.1-S*c 0=S*(x p.1/S-c 0) := by field_simp [hS.ne'] <;> ring
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    rw [he,abs_mul,abs_of_pos hS]
    exact (mul_le_mul_of_nonneg_left Hd hS.le).trans (by nlinarith [mul_pos hS hr0])
  have hcard : (G.card:ℝ)  ≤  I.card*Fintype.card κ := by
    exact_mod_cast (show G.card ≤ I.card*Fintype.card κ by simpa using Finset.card_le_card hsub)
  apply hcard.trans
  calc
    _   ≤   C*(4*S*r)^α*Fintype.card ι*Fintype.card κ :=
      mul_le_mul_of_nonneg_right (hball _ hhr _) (Nat.cast_nonneg _)
    _ = _ := by rw [Real.mul_rpow hS4.le hr0.le]; ring

theorem renPlanarProduct_projection {S h a : ℝ} (hS : 0 < S) (hh : 0 < h)
    (x : ι → ℝ) (y : κ → ℝ) (G : Finset (ι×κ)) :
    let K := G.image (renPlanarProductPoint S x y)
    let P := G.image (fun p=>x p.1+a*y p.2)
    renBSGBallNum (h/(4*S)) (K.image (renPlanarProjection (renPlanarSlopeAxis a)):Set ℝ)
        ≤   4*renBSGBallNum h (P:Set ℝ) := by
  dsimp only
  let A:=Real.sqrt (1+a^2)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hA1 : 1  ≤  A := by unfold A; exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg a])
  let K := G.image (renPlanarProductPoint S x y)
  let P := G.image (fun p=>x p.1+a*y p.2)
  let Q := K.image (renPlanarProjection (renPlanarSlopeAxis a))
  have hProj (p : ι×κ) : renPlanarProjection (renPlanarSlopeAxis a) (renPlanarProductPoint S x y p)=
      (x p.1+a*y p.2)/(S*A) := by
    unfold renPlanarProjection renPlanarSlopeAxis renPlanarProductPoint A
    simp only [renPlanarVec_zero,renPlanarVec_one]
    ring
  have hQ : Q=P.image (fun z=>z/(S*A)) := by
    unfold Q K P
    rw [Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    exact fun p _=>hProj p
  have hP : renBSGFiniteBallCover h (P:Set ℝ) P := fun p hp=>⟨p,hp,by simpa using hh.le⟩
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained h (P:Set ℝ) ⟨P,hP⟩
  let D := C.image (fun z=>z/(S*A))
  have hD : renBSGFiniteBallCover (h/S) (Q:Set ℝ) D := by
    intro z hz
    rw [hQ] at hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨c,hc,hd⟩ := hC p hp
    refine ⟨c/(S*A),mem_image.mpr ⟨c,hc,rfl⟩,?_⟩
    rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos (mul_pos hS hA)]
    rw [Real.dist_eq] at hd
    apply (div_le_div_of_nonneg_right hd (mul_pos hS hA).le).trans
    apply div_le_div_of_nonneg_left hh.le hS
    nlinarith [mul_nonneg hS.le (sub_nonneg.mpr hA1)]
  have H : renBSGBallNum (h/S) (Q:Set ℝ)  ≤  renBSGBallNum h (P:Set ℝ) :=
    ((renBSGBallNum_le _ _ D hD).trans Finset.card_image_le).trans_eq hcard
  have H1 := renLi_cover_double Q (δ:=h/(4*S)) (by positivity)
  have H2 := renLi_cover_double Q (δ:=h/(2*S)) (by positivity)
  rw [show 2*(h/(4*S))=h/(2*S) by ring] at H1
  rw [show 2*(h/(2*S))=h/S by ring] at H2
  apply H1.trans
  apply (Nat.mul_le_mul_left 2 H2).trans
  change 2*(2*renBSGBallNum (h/S) (Q:Set ℝ)) ≤ 4*renBSGBallNum h (P:Set ℝ)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 H

theorem renPlanarSchubert_probability (u y : ω → ℝ) (hu : ∀j,0  ≤  u j) {B S h F α : ℝ}
    (hB : 1  ≤  B) (hS : 0 < S) (hh : 0 < h) (hF : 0  ≤  F)
    (hy : ∀j,|y j|  ≤  B)
    (hball : ∀r≥h,∀c,renFiniteBallMass u y r c  ≤  F*r^α)
    (r : ℝ) (hr : h/(4*S)  ≤  r) (w : E) (hw : ‖w‖=1) :
    (∑j,if |renPlanarDet (renPlanarSlopeAxis (y j)) w|  ≤  r then u j else 0)  ≤
      F*(renPlanarSchubertCost B+4*S)^α*r^α := by
  let D := renPlanarSchubertCost B+4*S
  have hD : 0 < D := by unfold D renPlanarSchubertCost; positivity
  have hr0 : 0 < r := (by positivity : 0 < h/(4*S)).trans_le hr
  have hhr : h  ≤  D*r := by
    have H := (div_le_iff₀ (show 0 < 4*S by positivity)).mp hr
    exact H.trans (by unfold D renPlanarSchubertCost; nlinarith [mul_nonneg (show 0  ≤  2*B*(B+1)^2 by positivity) hr0.le])
  let c := renPlanarSchubertCenter B w
  have H := hball (D*r) hhr c
  apply le_trans _ (H.trans_eq (by rw [Real.mul_rpow hD.le hr0.le]; ring))
  unfold renFiniteBallMass
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : |renPlanarDet (renPlanarSlopeAxis (y j)) w|  ≤  r
  · have H' := renPlanarSchubert_det_cap hB (hy j) hr0.le w hw hj
    have H'' : |y j-c|  ≤  D*r := H'.trans (by unfold D; nlinarith [mul_pos hS hr0])
    simp [hj,H'']
  · rw [if_neg hj]
    split <;> simp [hu j]

end
end Falconer
