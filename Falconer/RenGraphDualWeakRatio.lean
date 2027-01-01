import Falconer.RenGraphCommonPairBounds
import Falconer.RenDualIncidenceEnergy

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Original coordinate-ball counts transferred to the actual
half-open cell cube profile at side 4r; clipping at one covers all
pairs in the bounded working box. -/
theorem renGraph_pair_ball_count (b : OrthonormalBasis (Fin d) ℝ E)
    {δ : ℝ} (hδ : 0<δ) (o : Fin d → ℝ) (P : Finset (Fin d → ℤ))
    (K t : ℝ) (hK : 1≤K) (ht : 0≤t)
    (hpoint : renGraphPointProfile b δ o P K t)
    (p : Fin d → ℤ) (r : ℝ) (hrδ : δ≤r) (hr1 : r≤1) :
    ((P.filter fun z=>renGraphPairDistance o δ p z≤r).card:ℝ)≤(K*4^t)*P.card*r^t := by
  let x := RenGraphNetTube.gridPoint o δ p
  let c := fun i => x i-2*r
  have hr : 0<r := hδ.trans_le hrδ
  by_cases hsmall : 4*r≤1
  · have hsub : P.filter (fun z=>renGraphPairDistance o δ p z≤r)⊆
        P.filter (fun z => (renPhysicalCell b o δ z ∩
          {y | ∀ i, c i≤b.repr y i ∧ b.repr y i<c i+4*r}).Nonempty) := by
      intro z hz
      obtain ⟨hz,hd⟩ := Finset.mem_filter.mp hz
      have hr' : r<1 := by linarith
      have hdist : ‖RenGraphNetTube.gridPoint o δ z-x‖≤r := by
        change min 1 ‖RenGraphNetTube.gridPoint o δ z-x‖≤r at hd
        exact (min_le_iff.mp hd).resolve_left (not_le_of_gt hr')
      let y := renSampleCellCorner b o δ z
      have hy (i : Fin d) : b.repr y i=RenGraphNetTube.gridPoint o δ z i := renGraphLift_coord _ _ _
      refine Finset.mem_filter.mpr ⟨hz,y,?_,?_⟩
      · apply (renPhysicalCell_iff b o hδ z y).mpr
        intro i
        rw [hy]
        exact ⟨le_rfl,by linarith⟩
      · intro i
        rw [hy]
        have h := norm_le_pi_norm (RenGraphNetTube.gridPoint o δ z-x) i
        change ‖RenGraphNetTube.gridPoint o δ z i-x i‖≤_ at h
        rw [Real.norm_eq_abs] at h
        obtain ⟨hl,hu⟩ := abs_le.mp (h.trans hdist)
        dsimp [c]
        constructor <;> linarith
    have hct := hpoint c (4*r) (by linarith) hsmall
    have hh : ((P.filter fun z=>renGraphPairDistance o δ p z≤r).card:ℝ)≤
      renGraphPointCubeCount b o δ P c (4*r) := by exact_mod_cast Finset.card_le_card hsub
    exact hh.trans (hct.trans_eq (by rw [Real.mul_rpow (by norm_num) hr.le]; ring))
  · have hh : ((P.filter fun z=>renGraphPairDistance o δ p z≤r).card:ℝ)≤P.card := by exact_mod_cast Finset.card_filter_le _ _
    have hK' : 1≤K*(4*r)^t := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (le_of_not_ge hsmall) ht)
    calc
      _ ≤ _ := hh
      _ ≤ (K*(4*r)^t)*P.card := by simpa using mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hr.le]; ring

/-- Elementary interpolation of the two incidence bounds, using the
same common-edge count, with the exact Ren exponent θ. -/
theorem ren_dual_pair_interpolate {a b r q t m w : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hr : 0<r) (hq : q≤t) (ht : t ≤ m) (hqm : q < m)
    (hw : 0≤w) (h1 : w≤a*r^(-q)) (h2 : w≤b*r^(-m)) :
    let θ := (m-t)/(m-q)
    w≤a^θ*b^(1-θ)*r^(-t) := by
  let θ := (m-t)/(m-q)
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr hqm).le
  have hθ1 : θ≤1 := (div_le_one (sub_pos.mpr hqm)).mpr (by linarith)
  have hθe : q*θ+m*(1-θ)=t := by
    dsimp [θ]
    field_simp [(sub_ne_zero.mpr hqm.ne')]
    ring
  change w≤_
  calc
    _ = w^θ*w^(1-θ) := by rw [←Real.rpow_add_of_nonneg hw hθ (sub_nonneg.mpr hθ1),show θ+(1-θ)=1 by ring,Real.rpow_one]
    _ ≤ (a*r^(-q))^θ*(b*r^(-m))^(1-θ) := mul_le_mul
      (Real.rpow_le_rpow hw h1 hθ) (Real.rpow_le_rpow hw h2 (sub_nonneg.mpr hθ1))
        (Real.rpow_nonneg hw _) (Real.rpow_nonneg (mul_nonneg ha (Real.rpow_nonneg hr.le _)) _)
    _ = a^θ*b^(1-θ)*(r^((-q)*θ)*r^((-m)*(1-θ))) := by
      rw [Real.mul_rpow ha (Real.rpow_nonneg hr.le _), Real.mul_rpow hb (Real.rpow_nonneg hr.le _),
        ←Real.rpow_mul hr.le,←Real.rpow_mul hr.le]
      ring
    _ = _ := by rw [←Real.rpow_add hr,show (-q)*θ+(-m)*(1-θ)= -t by linarith]

set_option maxHeartbeats 1500000 in
/-- Actual improved weak dual Ren Corollary 2.10 with the
degree factor, explicit chart constants and dyadic logarithm.
No deep sum-product, incidence, or generic geometric premise. -/
theorem renGraph_dual_weak_ratio
    (b : OrthonormalBasis (Fin d) ℝ E) (N : ℕ)
    (B C Kp Kt q t : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hKp : 1≤Kp) (hKt : 1≤Kt)
    (hq : 0≤q) (hqt : q≤t) (htm : t≤(d-1:ℕ)) (hqm : q<(d-1:ℕ))
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius N) o P Kp t)
    (hplate : renGraphPlateProfile b (renDepthRadius N) C P F D 1 Kt q) :
    let δ := renDepthRadius N
    let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
    let A := renGraphPairPlateCost d B C
    let H := renGraphPairPackingCost d C
    (D:ℝ)*δ^(-q)*((D:ℝ)*δ^q)^(1-θ) ≤
      (1+(N+1:ℕ)*2^t)*(Kp*4^t)*(Kt*A^q)^θ*H^(1-θ)*T.card := by
  dsimp only
  let δ := renDepthRadius N
  let m : ℝ := (d-1:ℕ)
  let θ := (m-t)/(m-q)
  let A := renGraphPairPlateCost d B C
  let H := renGraphPairPackingCost d C
  let E₀ := (D:ℝ)*δ^q
  let a := Kt*A^q*E₀
  let L := (1+(N+1:ℕ)*2^t)*(Kp*4^t)
  have hδ : 0<δ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0≤t := hq.trans hqt
  have hA : 0≤A := by dsimp [A,renGraphPairPlateCost]; positivity
  have hH : 0≤H := by dsimp [H,renGraphPairPackingCost]; positivity
  have ha : 0≤a := by dsimp [a,E₀]; positivity
  have hL : 0≤L := by dsimp [L]; positivity
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr htm) (sub_pos.mpr hqm).le
  have hθ1 : θ≤1 := (div_le_one (sub_pos.mpr hqm)).mpr (by linarith)
  have hP : P.Nonempty := hgeom.1
  have hD : 0<D := hgeom.2.1
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hD
  have hE : 0<E₀ := by dsimp [E₀]; positivity
  have hP0 : 0<(P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hPair (p p' : Fin d → ℤ) (hp : p∈P) (hp' : p'∈P) :
      ((F p∩F p').card:ℝ) ≤ a^θ*H^(1-θ)*(max δ (renGraphPairDistance o δ p p'))^(-t) := by
    obtain ⟨h1,h2⟩ := renGraph_common_pair_bounds b hδ hδ1 hB hC o P T F D hgeom q Kt hq hKt hplate p p' hp hp'
    let r := max δ (renGraphPairDistance o δ p p')
    have hr : 0<r := hδ.trans_le (le_max_left _ _)
    have h1' : ((F p∩F p').card:ℝ)≤a*r^(-q) := h1.trans_eq (by dsimp [a,E₀]; ring)
    exact ren_dual_pair_interpolate ha hH hr hqt htm hqm (Nat.cast_nonneg _) h1' h2
  have hcoeff : 0≤a^θ*H^(1-θ) := by positivity
  have hsum (p : Fin d → ℤ) (hp : p∈P) :
      ∑ p'∈P,((F p∩F p').card:ℝ)≤(a^θ*H^(1-θ))*(L*P.card) := by
    have henergy := ren_dual_dyadic_energy P p (renGraphPairDistance o δ) N t (Kp*4^t) ht
      (one_le_mul_of_one_le_of_one_le hKp (Real.one_le_rpow (by norm_num) ht))
      (renGraph_pair_ball_count b hδ o P Kp t hKp ht hpoint p)
      (fun z _=>by unfold renGraphPairDistance; positivity)
    calc
      _ ≤ ∑ p'∈P,a^θ*H^(1-θ)*(max δ (renGraphPairDistance o δ p p'))^(-t) :=
        Finset.sum_le_sum fun p' hp' => hPair p p' hp hp'
      _ = _ * ∑ p'∈P,(max δ (renGraphPairDistance o δ p p'))^(-t) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy hcoeff
  have hCS := ren_dual_incidence_energy P T F D (fun p hp=>⟨(hgeom.2.2.2.2 p hp).1,(hgeom.2.2.2.2 p hp).2.1⟩)
  have hmain : (D:ℝ)^2≤(L*(a^θ*H^(1-θ)))*T.card := by
    have hsum' : ∑ p∈P,∑ p'∈P,((F p∩F p').card:ℝ)≤(a^θ*H^(1-θ))*(L*P.card)*P.card := by
      calc
        _ ≤ ∑ _p∈P,(a^θ*H^(1-θ))*(L*P.card) := Finset.sum_le_sum hsum
        _ = _ := by simp; ring
    have hh := hCS.trans (mul_le_mul_of_nonneg_left hsum' (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right _ (pow_pos hP0 2)
    calc
      _ = ((P.card:ℝ)*D)^2 := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  have haeq : a^θ=(Kt*A^q)^θ*E₀^θ := by
    dsimp only [a]
    exact Real.mul_rpow (by positivity) hE.le
  rw [haeq] at hmain
  have hmul := mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hE.le (-θ))
  have he : E₀^θ*E₀^(-θ)=1 := by rw [←Real.rpow_add hE,add_neg_cancel,Real.rpow_zero]
  have hleft : (D:ℝ)^2*E₀^(-θ)=D*δ^(-q)*E₀^(1-θ) := by
    rw [Real.rpow_sub hE,Real.rpow_one,Real.rpow_neg hE.le]
    have hEeq : δ^(-q)*E₀=D := by dsimp only [E₀]; rw [show δ^(-q)*(D*δ^q)=(D:ℝ)*(δ^(-q)*δ^q) by ring,←Real.rpow_add hδ,neg_add_cancel,Real.rpow_zero,mul_one]
    rw [show (D:ℝ)*δ^(-q)*(E₀/(E₀^θ))=D*(δ^(-q)*E₀)*(E₀^θ)⁻¹ by ring,hEeq]
    ring
  rw [hleft] at hmul
  exact hmul.trans_eq (by
    rw [show (L*(((Kt*A^q)^θ*E₀^θ)*H^(1-θ))*T.card)*E₀^(-θ)=
       L*(Kt*A^q)^θ*H^(1-θ)*T.card*(E₀^θ*E₀^(-θ)) by ring,he,mul_one]
    )

end
end Falconer
