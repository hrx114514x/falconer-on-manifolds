import Falconer.RenProjectionPairMean

namespace Falconer
noncomputable section
open Classical Set Metric
variable {X : Type*} [DecidableEq X]

/-- Finite Markov selection retaining at least one half of the
original label law, with arbitrary nonnegative energy value. -/
theorem ren_finite_markov_half
    (P : Finset X) (f : X → ℝ) (K : ℝ) (hK : 0<K)
    (hf : ∀ p∈P,0≤f p) (hmean : ∑ p∈P,f p≤K*P.card) :
    let G := P.filter (fun p=>f p≤2*K)
    (P.card:ℝ)≤2*G.card := by
  let G := P.filter (fun p=>f p≤2*K)
  let B := P.filter (fun p=>¬f p≤2*K)
  have hd : G.card+B.card=P.card := Finset.filter_card_add_filter_neg_card_eq_card (s:=P) _
  have hb : (2*K)*B.card≤K*P.card := by
    calc
      _ = ∑ _p∈B,2*K := by simp [mul_comm]
      _ ≤ ∑ p∈B,f p := Finset.sum_le_sum fun p hp=>(le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2))
      _ ≤ ∑ p∈P,f p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _=>hf p hp)
      _ ≤ _ := hmean
  have hd' : (G.card:ℝ)+B.card=P.card := by exact_mod_cast hd
  have hb' : 2*(B.card:ℝ)≤P.card := by
    apply le_of_mul_le_mul_left _ hK
    exact (show K*(2*(B.card:ℝ))=2*K*B.card by ring).le.trans hb
  change (P.card:ℝ)≤2*G.card
  linarith

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem ren_projection_pair_energy_nonneg (δ q : ℝ) (hδ : 0<δ)
    (P : Finset X) (x : X → E) (u : E) :
    0≤renProjectionPairEnergy δ q P x u := by
  unfold renProjectionPairEnergy
  exact Finset.sum_nonneg fun p _=>Finset.sum_nonneg fun z _=>Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _

theorem ren_projection_pair_energy_subset (δ q : ℝ) (hδ : 0<δ)
    (P P' : Finset X) (hsub : P'⊆P) (x : X → E) (u : E) :
    renProjectionPairEnergy δ q P' x u≤renProjectionPairEnergy δ q P x u := by
  unfold renProjectionPairEnergy
  have hn (p z : X) : 0≤(max δ ‖renPerpendicular u (x z-x p)‖)^(-q) :=
    Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _
  calc
    _ ≤ ∑ p∈P',∑ z∈P,(max δ ‖renPerpendicular u (x z-x p)‖)^(-q) :=
      Finset.sum_le_sum fun p _=>Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _=>hn p z)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>Finset.sum_nonneg fun z _=>hn p z)

/-- Every large original subset has a further half-size subset
whose projected original label law obeys a ball Frostman count.
Works uniformly over every center and every radius ≥δ. -/
theorem ren_projection_pair_robust_trim
    (δ q K a : ℝ) (hδ : 0<δ) (hq : 0≤q) (hK : 0<K) (ha : 0<a)
    (P P' : Finset X) (hP' : P'.Nonempty) (hsub : P'⊆P)
    (hlarge : a*P.card≤(P'.card:ℝ))
    (x : X → E) (u : E)
    (henergy : renProjectionPairEnergy δ q P x u≤K*(P.card:ℝ)^2) :
    ∃ S : Finset X, S⊆P' ∧ (P'.card:ℝ)≤2*S.card ∧
      ∀ c : E,∀ r≥δ,
        ((S.filter fun z=>‖renPerpendicular u (x z)-c‖≤r).card:ℝ)≤
          (4*K/a^2)*S.card*(2*r)^q := by
  let f := fun p : X => ∑ z∈P',(max δ ‖renPerpendicular u (x z-x p)‖)^(-q)
  let C := K/a^2
  have hC : 0<C := by dsimp [C]; positivity
  have hP0 : 0<(P'.card:ℝ) := by exact_mod_cast hP'.card_pos
  have hp : (P.card:ℝ)≤P'.card/a := (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hlarge)
  have hmean : ∑ p∈P',f p≤(C*P'.card)*P'.card := by
    calc
      _ ≤ _ := (ren_projection_pair_energy_subset δ q hδ P P' hsub x u).trans henergy
      _ ≤ K*((P'.card:ℝ)/a)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2) hK.le
      _ = _ := by dsimp [C]; ring
  let S := P'.filter (fun p=>f p≤2*(C*P'.card))
  have hS := ren_finite_markov_half P' f (C*P'.card) (mul_pos hC hP0)
    (fun p _=>Finset.sum_nonneg fun z _=>Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _) hmean
  refine ⟨S,Finset.filter_subset _ _,hS,?_⟩
  intro c r hr
  let A := S.filter fun z=>‖renPerpendicular u (x z)-c‖≤r
  have hr0 : 0<r := hδ.trans_le hr
  by_cases hA : A.Nonempty
  · obtain ⟨p,hp⟩ := hA
    have hpS := (Finset.mem_filter.mp hp).1
    have hpc := (Finset.mem_filter.mp hp).2
    have hrow : f p≤2*(C*P'.card) := (Finset.mem_filter.mp hpS).2
    have hA' : A⊆P' := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hdist (z : X) (hz : z∈A) : ‖renPerpendicular u (x z-x p)‖≤2*r := by
      rw [←renPerpendicular_sub u (x z) (x p),show renPerpendicular u (x z)-renPerpendicular u (x p)=
        (renPerpendicular u (x z)-c)-(renPerpendicular u (x p)-c) by abel]
      exact (norm_sub_le _ _).trans (by linarith [(Finset.mem_filter.mp hz).2])
    have hct : (A.card:ℝ)*(2*r)^(-q)≤f p := by
      calc
        _ = ∑ _z∈A,(2*r)^(-q) := by simp [mul_comm]
        _ ≤ ∑ z∈A,(max δ ‖renPerpendicular u (x z-x p)‖)^(-q) := by
          exact Finset.sum_le_sum fun z hz=>Real.rpow_le_rpow_of_nonpos (hδ.trans_le (le_max_left _ _))
            (max_le (by linarith) (hdist z hz)) (neg_nonpos.mpr hq)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA' (fun z _ _=>Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _)
    have hbound := (hct.trans hrow).trans (show 2*(C*P'.card)≤4*C*S.card by nlinarith [mul_le_mul_of_nonneg_left hS hC.le])
    have hh := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (by positivity : 0≤2*r) q)
    rw [mul_assoc,←Real.rpow_add (by positivity : 0<2*r),neg_add_cancel,Real.rpow_zero,mul_one] at hh
    exact hh.trans_eq (by dsimp [C]; ring)
  · have he : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change (A.card:ℝ)≤_
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

end
end Falconer
