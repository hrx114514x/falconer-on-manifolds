import Falconer.RenWedgeAngularMean

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem ren_clipped_product_min {δ a b : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (ha : 0≤a) (hb : 0≤b) :
    max δ (min 1 a)*max δ (min 1 b)≤ max δ (min 1 (a*b)) := by
  have hA : max δ (min 1 a)≤1 := max_le hδ1 (min_le_left _ _)
  have hB : max δ (min 1 b)≤1 := max_le hδ1 (min_le_left _ _)
  have hprod : max δ (min 1 a)*max δ (min 1 b)≤1 := by nlinarith [mul_le_mul hA hB (show 0≤ max δ (min 1 b) by positivity) (by norm_num : (0:ℝ)≤1)]
  have hh := ren_clipped_projection_factor hδ hδ1 ha (le_min (by norm_num) hb) (min_le_left _ _)
  have h2 := hh.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) ha))
  by_cases h : a*b≤1
  · rwa [min_eq_right h]
  · rw [min_eq_left (le_of_not_ge h),max_eq_right hδ1]
    exact hprod

theorem ren_wedge_cons_factor {n : ℕ} (u : E) (v : Fin n → E) :
    let W := Submodule.span ℝ (Set.range v)
    renWedgeMagnitude (Fin.cons u v)=renWedgeMagnitude v*‖Wᗮ.orthogonalProjection u‖ := by
  unfold renWedgeMagnitude
  rw [renGram_cons_span_normal]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),mul_comm]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The original point tuple energy is controlled by actual affine
plane counts through its original anchor. The factorization uses
one actual normal Gram residual at a time. Clipping never excludes
diagonal or dependent tuples. -/
theorem ren_point_wedge_energy
    (x : X → E) (c : E) (N k : ℕ) (β K : ℝ)
    (hβ : 0≤β) (hK : 1≤K) (hk : k≤d)
    (hX : Nonempty X)
    (hplane : ∀ W : Submodule ℝ E, Module.finrank ℝ W=k →
      ∀ r,renDepthRadius N≤r → r≤1 →
      ((Finset.univ.filter fun p : X=>‖Wᗮ.orthogonalProjection (x p-c)‖≤r).card:ℝ)≤K*(Fintype.card X)*r^β)
    (n : ℕ) (hn : n≤k+1) :
    ∑ v : Fin n → X,(max (renDepthRadius N) (min 1 (renWedgeMagnitude (fun i=>x (v i)-c))))^(-β)≤
      (((1+(N+1:ℕ)*2^β)*K*(Fintype.card X))^n : ℝ) := by
  let δ := renDepthRadius N
  let L : ℝ := (1+(N+1:ℕ)*(2:ℝ)^β)*K*(Fintype.card X)
  have hδ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hL : 0≤L := by dsimp [L]; positivity
  induction n with
  | zero =>
    have hz (v : Fin 0 → X) : renWedgeMagnitude (fun i=>x (v i)-c)=1 := by
      unfold renWedgeMagnitude
      simp
    simp [hz,max_eq_right (show renDepthRadius N≤1 from hδ1),Fintype.card_fun]
  | succ n ih =>
    have hs (v : Fin n → X) :
        ∑ p : X,(max δ (min 1 (renWedgeMagnitude (fun i=>x ((Fin.cons p v : Fin (n+1) → X) i)-c))))^(-β)≤
        (max δ (min 1 (renWedgeMagnitude (fun i=>x (v i)-c))))^(-β)*L := by
      let v' := fun i=>x (v i)-c
      let V := Submodule.span ℝ (Set.range v')
      obtain ⟨W,hVW,hW⟩ := renSpan_extend_rank V k ((renSpan_range_finrank_le v').trans (by omega)) (by simpa using hk)
      let ρ := fun (_ : X) p=>min 1 ‖Wᗮ.orthogonalProjection (x p-c)‖
      obtain ⟨p₀⟩ := hX
      have hball : ∀ r,δ≤r → r≤1 →
          ((Finset.univ.filter fun p : X=>ρ p₀ p≤r).card:ℝ)≤K*(Fintype.card X)*r^β := by
        intro r hr hr1
        by_cases hr' : r<1
        · have he : (Finset.univ.filter fun p : X=>ρ p₀ p≤r)=Finset.univ.filter fun p : X=>‖Wᗮ.orthogonalProjection (x p-c)‖≤r := by
            ext p
            simp only [Finset.mem_filter,Finset.mem_univ,true_and,ρ,min_le_iff]
            exact or_iff_right (not_le_of_gt hr')
          rw [he]
          exact hplane W hW r hr hr1
        · have he : r=1 := le_antisymm hr1 (le_of_not_gt hr')
          rw [he,Real.one_rpow,mul_one]
          exact (show ((Finset.univ.filter fun p : X=>ρ p₀ p≤1).card:ℝ)≤Fintype.card X by exact_mod_cast Finset.card_filter_le _ _).trans
            (by simpa using mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (Fintype.card X)))
      have henergy := ren_dual_dyadic_energy (Finset.univ : Finset X) p₀ ρ N β K hβ hK
        (by simpa using hball) (fun p _=>le_min (by norm_num) (norm_nonneg _))
      let R := max δ (min 1 (renWedgeMagnitude v'))
      have hR : 0<R := hδ.trans_le (le_max_left _ _)
      have hpair (p : X) : (max δ (min 1 (renWedgeMagnitude (fun i=>x ((Fin.cons p v : Fin (n+1) → X) i)-c))))^(-β)≤
          R^(-β)*(max δ (ρ p₀ p))^(-β) := by
        have he : (fun i=>x ((Fin.cons p v : Fin (n+1) → X) i)-c)=Fin.cons (x p-c) v' := by
          funext i
          refine Fin.cases ?_ (fun j=>?_) i <;> rfl
        rw [he,ren_wedge_cons_factor]
        have hv : 0≤renWedgeMagnitude v' := Real.sqrt_nonneg _
        have hnrm := ren_normal_projection_antitone V W hVW (x p-c)
        have hh := ren_clipped_product_min hδ hδ1 hv (norm_nonneg (Wᗮ.orthogonalProjection (x p-c)))
        have hh' := hh.trans (max_le_max le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_left hnrm hv)))
        have he' := Real.rpow_le_rpow_of_nonpos (show 0<R*max δ (ρ p₀ p) by positivity) hh' (neg_nonpos.mpr hβ)
        exact he'.trans_eq (Real.mul_rpow hR.le (by positivity))
      calc
        _ ≤ ∑ p : X,R^(-β)*(max δ (ρ p₀ p))^(-β) := Finset.sum_le_sum fun p _=>hpair p
        _ = R^(-β)*∑ p : X,(max δ (ρ p₀ p))^(-β) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [L] using henergy) (Real.rpow_nonneg hR.le _)
    let e := (Fin.consEquiv (fun _ : Fin (n+1)=>X)).symm
    calc
      _ = ∑ pv : X×(Fin n→X),(max δ (min 1 (renWedgeMagnitude (fun i=>x ((Fin.cons pv.1 pv.2 : Fin (n+1) → X) i)-c))))^(-β) := by
        apply Fintype.sum_equiv e
        intro v
        simp [e,δ]
      _ = ∑ v : Fin n→X,∑ p : X,(max δ (min 1 (renWedgeMagnitude (fun i=>x ((Fin.cons p v : Fin (n+1) → X) i)-c))))^(-β) := by rw [Fintype.sum_prod_type_right]
      _ ≤ ∑ v : Fin n→X,(max δ (min 1 (renWedgeMagnitude (fun i=>x (v i)-c))))^(-β)*L :=
        Finset.sum_le_sum fun v _=>hs v
      _ = (∑ v : Fin n→X,(max δ (min 1 (renWedgeMagnitude (fun i=>x (v i)-c))))^(-β))*L := by rw [Finset.sum_mul]
      _ ≤ L^n*L := mul_le_mul_of_nonneg_right (ih (by omega)) hL
      _ = _ := by rw [pow_succ]

end
end Falconer
