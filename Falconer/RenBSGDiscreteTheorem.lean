import Falconer.RenBSGDiscretized
import Falconer.RenBSGFinite

/-! Edge-preserving discretized BSG using occupied half-open cubes.
The original relation may be uncountable; all lifted points are
original points and each retained cell edge still has an original
witness. Constants below are explicit in dimension. -/
namespace Falconer
noncomputable section
open Set Finset

theorem renBSG_discrete_occupied {d : ℕ} (δ : ℝ)
    (A B : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (P Q S : Finset (Fin d → ℤ))
    (hP : renBSGAddr δ '' A = (P : Set (Fin d → ℤ)))
    (hQ : renBSGAddr δ '' B = (Q : Set (Fin d → ℤ)))
    {K : ℝ} (hK : 1 ≤ K)
    (hedge : (P.card:ℝ)*Q.card/K ≤ (renBSGCellGraph δ A B R P Q).card)
    (hsmall : (S.card:ℝ) ≤ K*Real.sqrt ((P.card:ℝ)*Q.card))
    (hS : ∀ x ∈ A, ∀ y ∈ B, R x y → renBSGAddr δ (x+y) ∈ S) :
    ∃ P' ⊆ P, ∃ Q' ⊆ Q,
      (P.card:ℝ)/(16*((2:ℝ)^d*K)^2) ≤ P'.card ∧
      (Q.card:ℝ)/(16*((2:ℝ)^d*K)^2) ≤ Q'.card ∧
      renBSGAddr δ '' renBSGLift δ A P' = (P' : Set (Fin d → ℤ)) ∧
      renBSGAddr δ '' renBSGLift δ B Q' = (Q' : Set (Fin d → ℤ)) ∧
      (P.card:ℝ)*Q.card/(16*((2:ℝ)^d*K)^2) ≤
        (renBSGCellGraph δ (renBSGLift δ A P') (renBSGLift δ B Q') R P' Q').card ∧
      ∃ S' : Finset (Fin d → ℤ),
        (S'.card:ℝ) ≤ (2:ℝ)^d*4096*((2:ℝ)^d*K)^8*Real.sqrt ((P.card:ℝ)*Q.card) ∧
        (S' : Set (Fin d → ℤ)) =
          {a | ∃ x ∈ renBSGLift δ A P', ∃ y ∈ renBSGLift δ B Q', renBSGAddr δ (x+y) = a} := by
  classical
  let E := renBSGCellGraph δ A B R P Q
  let K' := (2:ℝ)^d*K
  have hKp : 0 < K := by linarith
  have hpow : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  have hKK : K ≤ K' := by dsimp [K']; nlinarith
  have hK' : 1 ≤ K' := hK.trans hKK
  have hE : E ⊆ P.product Q := by
    intro p hp
    exact mem_product.mpr ((renBSGCellGraph_mem δ A B R P Q p).mp hp).1
  have hedge' : (P.card:ℝ)*Q.card/K' ≤ E.card :=
    (div_le_div_of_nonneg_left (by positivity) hKp hKK).trans hedge
  have hsmall' : ((E.image fun p => p.1+p.2).card:ℝ) ≤ K'*Real.sqrt ((P.card:ℝ)*Q.card) := by
    have hh := renBSGCellGraph_sum_card δ A B R S P Q hS
    calc
      _ ≤ (S.card:ℝ)*(2:ℝ)^d := by exact_mod_cast hh
      _ ≤ (K*Real.sqrt ((P.card:ℝ)*Q.card))*(2:ℝ)^d :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by dsimp [K']; ring
  obtain ⟨P',hPP,Q',hQQ,ha,hb,hs,he⟩ := renBSG_finite_edges P Q E hE hK' hedge' hsmall'
  have hE' : renBSGCellGraph δ A B R P' Q' = E ∩ P'.product Q' := by
    ext p
    simp only [E,renBSGCellGraph_mem,Finset.mem_inter,Finset.mem_product]
    constructor
    · intro h
      exact ⟨⟨⟨hPP h.1.1,hQQ h.1.2⟩,h.2⟩,Finset.mem_product.mpr h.1⟩
    · intro h
      exact ⟨Finset.mem_product.mp h.2,h.1.2⟩
  have hpimage : renBSGAddr δ '' renBSGLift δ A P' = (P' : Set (Fin d → ℤ)) :=
    renBSGLift_addr_image δ A P' (fun a ha => by
      have h : a ∈ renBSGAddr δ '' A := by rw [hP]; exact hPP ha
      exact h)
  have hqimage : renBSGAddr δ '' renBSGLift δ B Q' = (Q' : Set (Fin d → ℤ)) :=
    renBSGLift_addr_image δ B Q' (fun b hb => by
      have h : b ∈ renBSGAddr δ '' B := by rw [hQ]; exact hQQ hb
      exact h)
  refine ⟨P',hPP,Q',hQQ,ha,hb,hpimage,hqimage,?_,?_⟩
  · rw [renBSGCellGraph_lift,hE']
    exact he
  · obtain ⟨W,hW,hcover⟩ := renBSGLift_sum_cover δ A B P' Q'
    let S' := W.filter (fun a => ∃ x ∈ renBSGLift δ A P', ∃ y ∈ renBSGLift δ B Q', renBSGAddr δ (x+y) = a)
    refine ⟨S',?_,?_⟩
    · calc
        _ ≤ (W.card:ℝ) := by exact_mod_cast card_filter_le _ _
        _ ≤ (((P'.product Q').image fun p => p.1+p.2).card:ℝ)*(2:ℝ)^d := by exact_mod_cast hW
        _ ≤ (4096*K'^8*Real.sqrt ((P.card:ℝ)*Q.card))*(2:ℝ)^d :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by dsimp [K']; ring
    · ext a
      simp only [S',mem_coe,mem_filter,mem_setOf_eq]
      constructor
      · exact fun h => h.2
      · rintro ⟨x,hx,y,hy,rfl⟩
        exact ⟨hcover x hx y hy,⟨x,hx,y,hy,rfl⟩⟩

end
end Falconer
