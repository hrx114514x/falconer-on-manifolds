import Falconer.RenAffinePlateCut
import Falconer.RenActualBushPcut

namespace Falconer
noncomputable section
open Set Finset
variable {d : ℕ} {α β W : Type*} [DecidableEq α] [DecidableEq β]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! Mesh-aware versions: no tests below the actual discrete scale.
Only the widths w=(2H+3)r≥δ and their dyadic multiples are used. -/
theorem renPlateTubeBand_mesh_widths (T : Finset β)
    (b v : β → EuclideanSpace ℝ (Fin d)) (e : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (h : EuclideanSpace ℝ (Fin d))
    (δ K κ : ℝ) (hK : (T.card:ℝ)≤K) (hκ : 0≤κ)
    (hsmall : ∀ w : ℝ, δ≤w → w≤1 → ((renPlateTubeBand T b v e L h w).card:ℝ)≤K*w^κ) :
    ∀ w : ℝ, δ≤w → ((renPlateTubeBand T b v e L h w).card:ℝ)≤K*w^κ := by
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
theorem renPlate_affine_incidence_mesh {δ r : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hrδ : δ≤r)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H J : ℕ) (hJ : 1≤r*(2:ℝ)^J)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s| ≤ 1 ∧ ‖x p-(b t+s • v t)‖ ≤ (H:ℝ)*δ)
    (K κ : ℝ) (hK : 0≤K) (hκ : 0≤κ) (hκ1 : κ≤1)
    (hPlate : ∀ w : ℝ, δ≤w →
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
  have hδw : δ≤w := by
    dsimp [w]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) hr.le]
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
      (renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card).trans (hPlate w hδw)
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
      (renPlateTubeBand T b v ((H:ℝ)*δ) L h (w*2^(j+1))).card).trans (hPlate _ (hδw.trans (by simpa using mul_le_mul_of_nonneg_left (show (1:ℝ)≤(2:ℝ)^(j+1) from one_le_pow₀ (by norm_num)) hw.le)))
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

theorem renPlate_affine_incidence_mesh_dyadic {r : ℝ} (N : ℕ)
    (δ : ℝ) (hδeq : δ=(2:ℝ)^(-(N:ℝ))) (hrδ : δ≤r)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H : ℕ)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s| ≤ 1 ∧ ‖x p-(b t+s • v t)‖ ≤ (H:ℝ)*δ)
    (A ε κ : ℝ) (hA : 1≤A) (hε : 0≤ε) (hκ : 0≤κ) (hκ1 : κ≤1)
    (hPlate : ∀ w : ℝ, δ≤w → w≤1 →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤
        A*δ^(-ε)*(T.card:ℝ)*w^κ) :
    ((renPlateBandEdges P T E x L h r).card:ℝ) ≤
      renPlateCellConstant d H*(2*(H:ℝ)+3)*A*(T.card:ℝ)*
        δ^(-1-ε)*r^κ*(1+2*(N:ℝ)) := by
  have hδ : 0<δ := by rw [hδeq]; positivity
  have hδ1 : δ≤1 := by
    rw [hδeq,← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hJ : 1≤r*(2:ℝ)^N := by
    calc
      _ = δ*(2:ℝ)^N := by
        rw [hδeq,← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ)<2),neg_add_cancel,Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hrδ (by positivity)
  let K := A*δ^(-ε)*(T.card:ℝ)
  have hK : (T.card:ℝ)≤K := by
    have hpow : 1≤δ^(-ε) := by
      rw [← Real.rpow_zero δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hh : 1≤A*δ^(-ε) := one_le_mul_of_one_le_of_one_le hA hpow
    simpa [K] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) T.card)
  have hK0 : 0≤K := (Nat.cast_nonneg _).trans hK
  have hp := renPlate_affine_incidence_mesh hδ hδ1 hrδ P T E x hinj b v h L hL hv H N hJ hInc
    K κ hK0 hκ hκ1 (renPlateTubeBand_mesh_widths T b v ((H:ℝ)*δ) L h δ K κ hK hκ hPlate)
  apply hp.trans
  let C := renPlateCellConstant d H
  let M : ℝ := 2*(H:ℝ)+3
  have hC : 0≤C := by dsimp [C,renPlateCellConstant]; positivity
  have hM : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hr : 0<r := hδ.trans_le hrδ
  have hMκ : M^κ≤M := by
    have h := Real.rpow_le_rpow_of_exponent_le hM hκ1
    simpa using h
  have h2κ : (2:ℝ)^κ≤2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hκ1
  change (C/δ)*K*(M*r)^κ*(1+(N:ℝ)*2^κ) ≤
      C*M*A*(T.card:ℝ)*δ^(-1-ε)*r^κ*(1+2*(N:ℝ))
  rw [Real.mul_rpow (by linarith : 0≤M) hr.le]
  calc
    _ ≤ (C/δ)*K*(M*r^κ)*(1+2*(N:ℝ)) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hMκ (Real.rpow_nonneg hr.le _)
      · nlinarith [mul_le_mul_of_nonneg_left h2κ (Nat.cast_nonneg (α:=ℝ) N)]
      · positivity
      · positivity
    _ = _ := by
      dsimp [K]
      rw [show -1-ε=(-1:ℝ)+(-ε) by ring,Real.rpow_add hδ,Real.rpow_neg_one,div_eq_mul_inv]
      ring

theorem renPlatePcut_mesh_absolute {r R δ : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N)
    (hδeq : δ=R⁻¹) (hrδ : δ≤r)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (hP : P.Nonempty) (hT : T.Nonempty)
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H : ℕ)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s| ≤ 1 ∧ ‖x p-(b t+s • v t)‖ ≤ (H:ℝ)*δ)
    (A ε κ : ℝ) (hA : 1≤A) (hε : 0≤ε) (hκ : 0≤κ) (hκ1 : κ≤1)
    (hRich : (T.card:ℝ)*R^(1-ε)≤renBushInc P T (fun p t => (p,t)∈E))
    (hPlate : ∀ w : ℝ, δ≤w → w≤1 →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤
        A*δ^(-ε)*(T.card:ℝ)*w^κ) :
    ((renPlatePointBand (renBushPcut P T (fun p t => (p,t)∈E)) x L h r).card:ℝ)≤
      renPlateAbsoluteConstant d H A*(P.card:ℝ)*R^(2*ε)*(1+Real.log R)*r^κ := by
  classical
  have hR0 : 0<R := by rw [hRN]; positivity
  have hR1 : 1≤R := by rw [hRN]; exact one_le_pow₀ (by norm_num)
  have hδ : 0<δ := by rw [hδeq]; positivity
  have hr : 0<r := hδ.trans_le hrδ
  have hδN : δ=(2:ℝ)^(-(N:ℝ)) := by rw [hδeq,hRN,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  let J := renPlateCellConstant d H*(2*(H:ℝ)+3)*A*(T.card:ℝ)*
      δ^(-1-ε)*r^κ*(1+2*(N:ℝ))
  have hJ0 : 0≤J := by dsimp [J,renPlateCellConstant]; positivity
  have hJ := renPlate_affine_incidence_mesh_dyadic N δ hδN hrδ P T E x hinj b v h L hL hv H hInc
    A ε κ hA hε hκ hκ1 hPlate
  rw [renPlateBandEdges_bushInc] at hJ
  let I := renBushInc P T (fun p t => (p,t)∈E)
  have ht : 0<(T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hden : 0<(T.card:ℝ)*R^(1-ε) := by positivity
  have hI : 0<I := hden.trans_le hRich
  have hcut := renBushPcut_band_card_upper P T (fun p t => (p,t)∈E)
    (fun p => ‖L (x p-h)‖≤r) hP hI hJ
  change ((renPlatePointBand (renBushPcut P T (fun p t => (p,t)∈E)) x L h r).card:ℝ)
    ≤ 4*(P.card:ℝ)*J/I at hcut
  apply hcut.trans
  calc
    _ ≤ 4*(P.card:ℝ)*J/((T.card:ℝ)*R^(1-ε)) :=
      div_le_div_of_nonneg_left (by positivity) hden hRich
    _ = (4*renPlateCellConstant d H*(2*(H:ℝ)+3)*A)*(P.card:ℝ)*R^(2*ε)*(1+2*(N:ℝ))*r^κ := by
      have hpow : δ^(-1-ε)=R^(1+ε) := by
        rw [hδeq,← Real.rpow_neg_one R,← Real.rpow_mul hR0.le]
        congr 1
        ring
      have hp : R^(1+ε)/R^(1-ε)=R^(2*ε) := by
        rw [← Real.rpow_sub hR0]
        congr 1
        ring
      dsimp [J]
      rw [hpow, ← hp]
      field_simp [ht.ne', (Real.rpow_pos_of_pos hR0 (1-ε)).ne']
      ring
    _ ≤ _ := by
      unfold renPlateAbsoluteConstant
      have hlog : 1+2*(N:ℝ) ≤ (1+2/Real.log 2)*(1+Real.log R) := by
        rw [hRN]
        exact renPlate_dyadic_log N
      have hcoef : 0≤4*renPlateCellConstant d H*(2*(H:ℝ)+3)*A*(P.card:ℝ)*R^(2*ε) := by
        unfold renPlateCellConstant
        positivity
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hcoef)
        (Real.rpow_nonneg hr.le κ)
      convert hh using 1 <;> ring

/-- Actual selected-radius bound with A=9+4d: the exponent closure now
uses the derived absolute original-edge count, not assumed
nonconcentration of P′. -/
theorem renPlatePcut_mesh_selected {R δ : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N)
    (hδeq : δ=R⁻¹)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (hP : P.Nonempty) (hT : T.Nonempty)
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H : ℕ)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s|≤1 ∧ ‖x p-(b t+s • v t)‖≤(H:ℝ)*δ)
    (A ε κ s CP : ℝ) (hA : 1≤A) (hε : 0<ε) (hκ : 0<κ) (hκ1 : κ≤1) (hCP : 0≤CP)
    (hsmall : renFurstPlateChoice (2*(d:ℝ))*ε/κ ≤ 1)
    (hRich : (T.card:ℝ)*R^(1-ε)≤renBushInc P T (fun p t => (p,t)∈E))
    (hPlarge : (P.card:ℝ)≤CP*R^(s+1+ε))
    (hPlate : ∀ w : ℝ, δ≤w → w≤1 →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤
        A*δ^(-ε)*(T.card:ℝ)*w^κ) :
    let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
    ((renPlatePointBand (renBushPcut P T (fun p t => (p,t)∈E)) x L h ρ).card:ℝ)≤
      (renPlateAbsoluteConstant d H A*CP*(1+ε⁻¹))*
        R^(s+1-(renFurstBushLoss (2*(d:ℝ))+1)*ε) := by
  have hR1 : 1≤R := by rw [hRN]; exact one_le_pow₀ (by norm_num)
  have hρδ : δ≤R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ) := by
    rw [hδeq,← Real.rpow_neg_one R]
    apply Real.rpow_le_rpow_of_exponent_le hR1
    linarith [show -(renFurstPlateChoice (2*(d:ℝ))*ε/κ) = -renFurstPlateChoice (2*(d:ℝ))*ε/κ by ring]
  have hC0 : 0≤renPlateAbsoluteConstant d H A := by
    unfold renPlateAbsoluteConstant renPlateCellConstant
    positivity
  exact renFurst_plate_small hR1 hκ hε hC0 hCP hPlarge
    (renPlatePcut_mesh_absolute N hRN hδeq hρδ P T E hP hT x hinj b v h L hL hv H hInc
      A ε κ hA hε.le hκ.le hκ1 hRich hPlate)

end
end Falconer

namespace Falconer
noncomputable section
open Set Submodule Finset
open scoped RealInnerProductSpace BigOperators
open Classical
variable {d m : ℕ}

theorem renBushGraphPcut_mesh_selected
    (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
    (G : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (o : Fin d → ℝ)
    {R δ C : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N) (hδeq : δ=R⁻¹) (hC : 0 ≤ C)
    (hP : P.Nonempty) (hS : S.Nonempty)
    (hbound : ∀ p ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ p‖ ≤ 1)
    (hHit : ∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (A ε κ s CP : ℝ) (hA : 1≤A) (hε : 0<ε) (hκ : 0<κ) (hκ1 : κ≤1) (hCP : 0≤CP)
    (hsmall : renFurstPlateChoice (2*(d:ℝ))*ε/κ ≤ 1)
    (hRich : (S.card:ℝ)*R^(1-ε)≤renBushInc P S (fun p t => (p,t)∈G))
    (hPsize : (P.card:ℝ)≤CP*R^(s+1+ε))
    (hPlate : ∀ p ∈ P, ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
      ∀ w : ℝ, δ ≤ w → w ≤ 1 →
      ((renPlateTubeBand S (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
        (fun t => t.physicalAxis (renBushStdFrame d) δ)
        ((⌈2*(d:ℝ)*C⌉₊:ℝ)*δ) Vᗮ.orthogonalProjection
        (renBushPhysicalCenter (renBushStdFrame d) o δ p) w).card:ℝ) ≤
          A*δ^(-ε)*(S.card:ℝ)*w^κ)
    (p : Fin d → ℤ) (hp : p ∈ P) (V : Submodule ℝ (RenKakeyaSpace d))
    (hV : Module.finrank ℝ V = m-1) :
    let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
    (((renBushPcut P S (fun p t => (p,t)∈G)).filter (fun q =>
      ∃ u ∈ V, ‖renBushPhysicalCenter (renBushStdFrame d) o δ q -
        renBushPhysicalCenter (renBushStdFrame d) o δ p-u‖ < ρ)).card:ℝ) ≤
      (renPlateAbsoluteConstant d ⌈2*(d:ℝ)*C⌉₊ A*CP*(1+ε⁻¹))*
        R^(s+1-(renFurstBushLoss (2*(d:ℝ))+1)*ε) := by
  classical
  let x := renBushPhysicalCenter (renBushStdFrame d) o δ
  let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
  let L := Vᗮ.orthogonalProjection
  let H := ⌈2*(d:ℝ)*C⌉₊
  have hR : 0<R := by rw [hRN]; positivity
  have hδ : 0<δ := by rw [hδeq]; positivity
  have hL : ‖L‖ ≤ 1 := Submodule.orthogonalProjection_norm_le _
  have hb := renPlatePcut_mesh_selected N hRN hδeq P S G hP hS x
    (renBushStdCenter_addr_injective o hδ).injOn
    (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
    (fun t => t.physicalAxis (renBushStdFrame d) δ) (x p) L hL
    (fun t _ => (RenGraphNetTube.physicalAxis_unit _ _ t).le) H
    (fun t ht q hq he => renBushGraph_bounded_line_parameter _ o q t hδ hC
      (hbound q hq) (hHit q hq t ht he))
    A ε κ s CP hA hε hκ hκ1 hCP hsmall hRich hPsize (hPlate p hp V hV)
  let Pcut := renBushPcut P S (fun p t => (p,t)∈G)
  let Bad := Pcut.filter (fun q => ∃ u ∈ V, ‖x q-x p-u‖ < ρ)
  change (Bad.card:ℝ) ≤ _
  have hBad : Bad ⊆ renPlatePointBand Pcut x L (x p) ρ := by
    intro q hq
    obtain ⟨hq',u,hu,hu'⟩ := Finset.mem_filter.mp hq
    have hu0 : L u = 0 := by
      apply Submodule.orthogonalProjection_eq_zero_iff.mpr
      simpa using hu
    have he : L (x q-x p-u) = L (x q-x p) := by rw [map_sub,hu0,sub_zero]
    have hnorm : ‖L (x q-x p)‖ ≤ ‖x q-x p-u‖ := by
      rw [← he]
      exact (L.le_opNorm _).trans (by
        simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (x q-x p-u)))
    exact Finset.mem_filter.mpr ⟨hq',hnorm.trans hu'.le⟩
  exact (show (Bad.card:ℝ) ≤ ((renPlatePointBand Pcut x L (x p) ρ).card:ℝ) by
    exact_mod_cast Finset.card_le_card hBad).trans hb

end
end Falconer
