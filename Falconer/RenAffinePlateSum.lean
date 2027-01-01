import Falconer.RenAffinePlateCount

/-! Dyadic summation of the original finite affine-band incidences.
The logarithmic bin factor is retained, including at κ=1. -/
namespace Falconer
noncomputable section
open Set Finset
variable {d : ℕ} {α β W : Type*} [DecidableEq α] [DecidableEq β]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem renPlate_dyadic_choice (a r : ℝ) (J : ℕ)
    (h : a≤r*(2:ℝ)^J) :
    a≤r ∨ ∃ j<J, r*(2:ℝ)^j<a ∧ a≤r*(2:ℝ)^(j+1) := by
  induction J with
  | zero => left; simpa using h
  | succ J ih =>
    by_cases hh : a≤r*(2:ℝ)^J
    · rcases ih hh with h0|⟨j,hj,hj₁,hj₂⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j,by omega,hj₁,hj₂⟩
    · exact Or.inr ⟨J,by omega,lt_of_not_ge hh,h⟩

theorem renPlate_bin_power {w κ : ℝ} (hw : 0<w) (hκ : κ≤1) (j : ℕ) :
    ((2:ℝ)^j)⁻¹*(w*(2:ℝ)^(j+1))^κ ≤ w^κ*(2:ℝ)^κ := by
  have hpow : (0:ℝ) ≤ (2:ℝ)^(j+1) := by positivity
  rw [Real.mul_rpow hw.le hpow, ← Real.rpow_natCast (2:ℝ) j,
    ← Real.rpow_natCast (2:ℝ) (j+1), ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_neg (by norm_num : (0:ℝ)≤2), mul_left_comm,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hw.le _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (Nat.cast_nonneg (α:=ℝ) j)]

def renPlateBandEdges (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W)
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (α × β) := by
  classical
  exact E.filter fun pt => pt.1∈P ∧ pt.2∈T ∧ ‖L (x pt.1-h)‖ ≤ r

def renPlateActive (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W)
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset β := by
  classical
  exact T.filter fun t => (renPlateNeighbours P E t x L h r).Nonempty

/-- Count the actual original band edges as a sum over active original
tubes. No putative spatial incidences are introduced. -/
theorem renPlateBandEdges_le_sum (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W)
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (renPlateBandEdges P T E x L h r).card ≤
      ∑ t∈renPlateActive P T E x L h r, (renPlateNeighbours P E t x L h r).card := by
  classical
  let A := renPlateActive P T E x L h r
  let Q := fun t => renPlateNeighbours P E t x L h r
  have hsub : renPlateBandEdges P T E x L h r ⊆
      A.biUnion (fun t => (Q t).image (fun p => (p,t))) := by
    intro pt hpt
    obtain ⟨he,hP,hT,hband⟩ := Finset.mem_filter.mp hpt
    have hq : pt.1∈Q pt.2 := Finset.mem_filter.mpr ⟨hP,he,hband⟩
    exact Finset.mem_biUnion.mpr ⟨pt.2,Finset.mem_filter.mpr ⟨hT,⟨pt.1,hq⟩⟩,
      Finset.mem_image.mpr ⟨pt.1,hq,rfl⟩⟩
  apply (Finset.card_le_card hsub).trans
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

def renPlateTubeBand (T : Finset β) (b v : β → EuclideanSpace ℝ (Fin d)) (e : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (h : EuclideanSpace ℝ (Fin d))
    (w : ℝ) : Finset β := by
  classical
  exact T.filter fun t => renPlateTubeInside (b t) (v t) e L h w

/-- Above width one the trivial original tube count supplies the same
bound. The genuine plate premise is needed only for radii up to one. -/
theorem renPlateTubeBand_all_widths (T : Finset β)
    (b v : β → EuclideanSpace ℝ (Fin d)) (e : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (h : EuclideanSpace ℝ (Fin d))
    (K κ : ℝ) (hK : (T.card:ℝ)≤K) (hκ : 0≤κ)
    (hsmall : ∀ w : ℝ, 0<w → w≤1 → ((renPlateTubeBand T b v e L h w).card:ℝ)≤K*w^κ) :
    ∀ w : ℝ, 0<w → ((renPlateTubeBand T b v e L h w).card:ℝ)≤K*w^κ := by
  classical
  intro w hw
  by_cases hw1 : w≤1
  · exact hsmall w hw hw1
  · have hc : ((renPlateTubeBand T b v e L h w).card:ℝ) ≤ T.card := by
      exact_mod_cast Finset.card_filter_le T _
    have hK0 : 0≤K := (Nat.cast_nonneg _).trans hK
    exact hc.trans (hK.trans ((mul_one K).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow (le_of_not_ge hw1) hκ) hK0)))

set_option maxHeartbeats 1000000 in
/-- Derive the actual affine incidence bound on P from the original
tube plate estimate. J is any sufficient dyadic bin count (for r≥δ,
it suffices to take the dyadic depth of δ); κ=1 retains linear J. -/
theorem renPlate_affine_incidence {δ r : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hrδ : δ≤r)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H J : ℕ) (hJ : 1≤r*(2:ℝ)^J)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s| ≤ 1 ∧ ‖x p-(b t+s • v t)‖ ≤ (H:ℝ)*δ)
    (K κ : ℝ) (hK : 0≤K) (hκ : 0≤κ) (hκ1 : κ≤1)
    (hPlate : ∀ w : ℝ, 0<w →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤K*w^κ) :
    ((renPlateBandEdges P T E x L h r).card:ℝ) ≤
      (renPlateCellConstant d H/δ)*K*((2*(H:ℝ)+3)*r)^κ*(1+(J:ℝ)*(2:ℝ)^κ) := by
  classical
  let A := renPlateActive P T E x L h r
  let Q := fun t => renPlateNeighbours P E t x L h r
  let a := fun t => ‖L (v t)‖
  let w : ℝ := (2*(H:ℝ)+3)*r
  let C : ℝ := renPlateCellConstant d H/δ
  let S₀ := A.filter fun t => a t≤r
  let S := fun j : ℕ => A.filter fun t => r*(2:ℝ)^j<a t ∧ a t≤r*(2:ℝ)^(j+1)
  have hr : 0<r := hδ.trans_le hrδ
  have hw : 0<w := by positivity
  have hC : 0≤C := by dsimp [C,renPlateCellConstant]; positivity
  have hT : A⊆T := Finset.filter_subset _ _
  have hA (t) (ht : t∈A) : (Q t).Nonempty := (Finset.mem_filter.mp ht).2
  have ha (t) (ht : t∈A) : a t≤1 := (renPlate_normal_contract L hL (v t)).trans (hv t (hT ht))
  have hWhole (t) (ht : t∈A) : renPlateTubeInside (b t) (v t) ((H:ℝ)*δ) L h
      (r+2*(H:ℝ)*δ+2*a t) :=
    renPlate_neighbours_inside H P E t x (b t) (v t) h L hL (hInc t (hT ht)) (hA t ht)
  have hCard (t) (ht : t∈A) :
      (Q t).card ≤ C ∧ (0<a t → ((Q t).card:ℝ)≤C*(r/a t)) := by
    have ht' := renPlate_neighbours_count hδ hδ1 hrδ H P E t x hinj (b t) (v t) h L
      hL (hv t (hT ht)) (hInc t (hT ht))
    exact ⟨ht'.1,fun hh => (ht'.2 hh).trans_eq (by dsimp [C,a]; ring)⟩
  have hLowSub : S₀⊆renPlateTubeBand T b v ((H:ℝ)*δ) L h w := by
    intro t ht
    obtain ⟨htA,htbound⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hT htA,?_⟩
    refine (renPlateTubeInside_mono (b t) (v t) ((H:ℝ)*δ) L h ?_) (hWhole t htA)
    dsimp [w]
    nlinarith [Nat.cast_nonneg (α:=ℝ) H]
  have hLowCard : (S₀.card:ℝ)≤K*w^κ :=
    (by exact_mod_cast Finset.card_le_card hLowSub : (S₀.card:ℝ)≤
      (renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card).trans (hPlate w hw)
  have hHighSub (j : ℕ) : S j ⊆ renPlateTubeBand T b v ((H:ℝ)*δ) L h (w*2^(j+1)) := by
    intro t ht
    obtain ⟨htA,ht₁,ht₂⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hT htA,?_⟩
    refine (renPlateTubeInside_mono (b t) (v t) ((H:ℝ)*δ) L h ?_) (hWhole t htA)
    have hp : (1:ℝ)≤2^(j+1) := one_le_pow₀ (by norm_num)
    have hrr : r≤r*(2:ℝ)^(j+1) := by nlinarith
    dsimp [w]
    nlinarith [mul_le_mul_of_nonneg_left (hrδ.trans hrr) (Nat.cast_nonneg (α:=ℝ) H)]
  have hHighCard (j : ℕ) : ((S j).card:ℝ)≤K*(w*2^(j+1))^κ :=
    (by exact_mod_cast Finset.card_le_card (hHighSub j) : ((S j).card:ℝ)≤
      (renPlateTubeBand T b v ((H:ℝ)*δ) L h (w*2^(j+1))).card).trans (hPlate _ (by positivity))
  have hHighCount (j : ℕ) (t : β) (ht : t∈S j) :
      ((Q t).card:ℝ)≤C*((2:ℝ)^j)⁻¹ := by
    obtain ⟨htA,ht₁,ht₂⟩ := Finset.mem_filter.mp ht
    have ha0 : 0<a t := (by positivity : 0<r*(2:ℝ)^j).trans ht₁
    apply ((hCard t htA).2 ha0).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply (div_le_iff₀ ha0).mpr
    have hpos : (0:ℝ)<2^j := by positivity
    apply (le_inv_mul_iff₀ hpos).mpr
    simpa [mul_comm] using ht₁.le
  have hLowSum : (∑ t∈S₀, ((Q t).card:ℝ))≤C*K*w^κ := by
    calc
      _ ≤ ∑ _t∈S₀, C := Finset.sum_le_sum fun t ht => (hCard t (Finset.mem_filter.mp ht).1).1
      _ = (S₀.card:ℝ)*C := by simp
      _ ≤ (K*w^κ)*C := mul_le_mul_of_nonneg_right hLowCard hC
      _ = _ := by ring
  have hHighSum (j : ℕ) : (∑ t∈S j, ((Q t).card:ℝ))≤C*K*w^κ*(2:ℝ)^κ := by
    calc
      _ ≤ ∑ _t∈S j, C*((2:ℝ)^j)⁻¹ := Finset.sum_le_sum fun t ht => hHighCount j t ht
      _ = ((S j).card:ℝ)*(C*((2:ℝ)^j)⁻¹) := by simp
      _ ≤ (K*(w*2^(j+1))^κ)*(C*((2:ℝ)^j)⁻¹) :=
        mul_le_mul_of_nonneg_right (hHighCard j) (by positivity)
      _ = (C*K)*(((2:ℝ)^j)⁻¹*(w*2^(j+1))^κ) := by ring
      _ ≤ (C*K)*(w^κ*2^κ) := mul_le_mul_of_nonneg_left (renPlate_bin_power hw hκ1 j) (mul_nonneg hC hK)
      _ = _ := by ring
  have hcover : A⊆S₀ ∪ (Finset.range J).biUnion S := by
    intro t ht
    rcases renPlate_dyadic_choice (a t) r J ((ha t ht).trans hJ) with h0|⟨j,hj,hj₁,hj₂⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr hj,Finset.mem_filter.mpr ⟨ht,hj₁,hj₂⟩⟩)
  have hLowDisj : Disjoint S₀ ((Finset.range J).biUnion S) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨j,hj,hjt⟩ := Finset.mem_biUnion.mp ht'
    have hta := (Finset.mem_filter.mp ht).2
    have htb := (Finset.mem_filter.mp hjt).2.1
    have hp : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
    nlinarith
  have hHighDisj : PairwiseDisjoint (↑(Finset.range J):Set ℕ) S := by
    intro j hj k hk hjk
    change Disjoint (S j) (S k)
    apply Finset.disjoint_left.mpr
    intro t htj htk
    obtain ⟨_,hjt₁,hjt₂⟩ := Finset.mem_filter.mp htj
    obtain ⟨_,hkt₁,hkt₂⟩ := Finset.mem_filter.mp htk
    rcases lt_or_gt_of_ne hjk with hlt|hgt
    · have hpow : (2:ℝ)^(j+1)≤2^k := pow_le_pow_right₀ (by norm_num) hlt
      linarith [mul_le_mul_of_nonneg_left hpow hr.le]
    · have hpow : (2:ℝ)^(k+1)≤2^j := pow_le_pow_right₀ (by norm_num) hgt
      linarith [mul_le_mul_of_nonneg_left hpow hr.le]
  have hfirst : ((renPlateBandEdges P T E x L h r).card:ℝ) ≤ ∑ t∈A, ((Q t).card:ℝ) := by
    exact_mod_cast renPlateBandEdges_le_sum P T E x L h r
  calc
    _ ≤ ∑ t∈A, ((Q t).card:ℝ) := hfirst
    _ ≤ ∑ t∈S₀ ∪ (Finset.range J).biUnion S, ((Q t).card:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ = (∑ t∈S₀, ((Q t).card:ℝ))+
        ∑ t∈(Finset.range J).biUnion S, ((Q t).card:ℝ) :=
      Finset.sum_union hLowDisj
    _ = (∑ t∈S₀, ((Q t).card:ℝ))+
        ∑ j∈Finset.range J, ∑ t∈S j, ((Q t).card:ℝ) := by
      rw [Finset.sum_biUnion hHighDisj]
    _ ≤ (C*K*w^κ)+∑ _j∈Finset.range J, C*K*w^κ*2^κ :=
      add_le_add hLowSum (Finset.sum_le_sum fun j _ => hHighSum j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; dsimp [C,w]; ring

end
end Falconer
