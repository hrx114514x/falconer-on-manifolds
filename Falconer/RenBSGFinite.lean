import Falconer.RenBSGSelect
import Falconer.RenBSGWalks
import Falconer.RenBSGSumset

/-! Ren Appendix A.1, finite edge-preserving Balog--Szemerédi--Gowers.
The selected edges are actual members of the original relation.
The proof uses deterministic double counting and length-three walks,
including repeated vertices. No probability or sum-product premise. -/
namespace Falconer
noncomputable section
open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem renBSG_edges_le_product (A B : Finset G) (R : G → G → Prop)
    [DecidableRel R] : ((bsgEdges A B R).card : ℝ) ≤ (A.card:ℝ)*B.card := by
  have h := card_filter_le (A.product B) (fun p : G × G => R p.1 p.2)
  have hh : (bsgEdges A B R).card ≤ A.card*B.card := h.trans_eq (Finset.card_product _ _)
  exact_mod_cast hh

theorem renBSG_walks_eq (A B : Finset G) (R : G → G → Prop)
    [DecidableRel R] (a b : G) :
    bsgWalks A B R a b = renBSGWalkPairs A B R a b := by
  ext p
  simp [bsgWalks,renBSGWalkPairs,and_assoc,and_left_comm,and_comm]

/-- Exact constants in the finite statement; any additive commutative
group suffices. -/
theorem renBSG_finite (A B : Finset G) (R : G → G → Prop)
    [DecidableRel R] {K : ℝ} (hK : 1 ≤ K)
    (hedge : (A.card:ℝ)*B.card/K ≤ (bsgEdges A B R).card)
    (hsmall : (renBSGRestrictedSums A B R).card ≤ K*Real.sqrt ((A.card:ℝ)*B.card)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (A.card:ℝ)/(16*K^2) ≤ A'.card ∧
      (B.card:ℝ)/(16*K^2) ≤ B'.card ∧
      (((A'.product B').image fun p => p.1+p.2).card:ℝ) ≤
        4096*K^8*Real.sqrt ((A.card:ℝ)*B.card) ∧
      (A.card:ℝ)*B.card/(16*K^2) ≤ (bsgEdges A' B' R).card := by
  classical
  have hK0 : 0 < K := by linarith
  have hD : 1 ≤ 16*K^2 := by nlinarith
  have hD0 : 0 < 16*K^2 := by positivity
  have hself (a : ℝ) (ha : 0 ≤ a) : a/(16*K^2) ≤ a :=
    (div_le_iff₀ hD0).mpr (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hD)])
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · have hrows := hedge
      rw [bsgEdges_card_rows,Nat.cast_sum] at hrows
      obtain ⟨A',hA',hcard,hrow,hbad⟩ := renBSG_select A B R hK ha hb hrows
      let B' := bsgSecond A A' B R K
      have hB' : B' ⊆ B := bsgSecond_subset A A' B R K
      have hE : (A.card:ℝ)*B.card/(16*K^2) ≤ (bsgEdges A' B' R).card :=
        bsgSecond_edges A A' B R hK0 hcard hrow
      have hwalk : ∀ a ∈ A', ∀ b ∈ B', (A.card:ℝ)*B.card/(4096*K^5) ≤
          (renBSGWalkPairs A B R a b).card := by
        intro a ha' b hb'
        have hh := bsgWalks_lower A A' B R hK0 hbad a ha' b hb'
        rw [renBSG_walks_eq] at hh
        have hm : renBSGWalkPairs A' B R a b ⊆ renBSGWalkPairs A B R a b := by
          intro p hp
          obtain ⟨hm,hr⟩ := mem_filter.mp hp
          obtain ⟨hpa,hpb⟩ := mem_product.mp hm
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hA' hpa,hpb⟩,hr⟩
        exact hh.trans (by exact_mod_cast card_le_card hm)
      have hAcard : (A'.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card hA'
      have hBcard : (B'.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card hB'
      have hApos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
      have hBpos : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
      have hAB := renBSG_edges_le_product A' B' R
      have hAlower : (A.card:ℝ)/(16*K^2) ≤ A'.card := by
        apply le_of_mul_le_mul_right _ hBpos
        rw [div_mul_eq_mul_div]
        exact (hE.trans hAB).trans (mul_le_mul_of_nonneg_left hBcard (Nat.cast_nonneg _))
      have hBlower : (B.card:ℝ)/(16*K^2) ≤ B'.card := by
        apply le_of_mul_le_mul_left _ hApos
        rw [← mul_div_assoc]
        exact (hE.trans hAB).trans (mul_le_mul_of_nonneg_right hAcard (Nat.cast_nonneg _))
      exact ⟨A',hA',B',hB',hAlower,hBlower,
        renBSG_sumset_bound A B A' B' R hA' hB' hK ha hb hwalk hsmall,hE⟩
    · have hbe : B = ∅ := not_nonempty_iff_eq_empty.mp hb
      subst B
      exact ⟨A,subset_rfl,∅,subset_rfl,hself _ (Nat.cast_nonneg _),by simp,by simp,
        by simp [bsgEdges]⟩
  · have hae : A = ∅ := not_nonempty_iff_eq_empty.mp ha
    subst A
    exact ⟨∅,subset_rfl,B,subset_rfl,by simp,hself _ (Nat.cast_nonneg _),by simp,
      by simp [bsgEdges]⟩

/-- Relation given explicitly as a finite edge set P, rather than an
abstract predicate. The restricted sums and retained edge set are exact. -/
theorem renBSG_finite_edges (A B : Finset G) (P : Finset (G × G))
    (hP : P ⊆ A.product B) {K : ℝ} (hK : 1 ≤ K)
    (hedge : (A.card:ℝ)*B.card/K ≤ P.card)
    (hsmall : (P.image fun p => p.1+p.2).card ≤ K*Real.sqrt ((A.card:ℝ)*B.card)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (A.card:ℝ)/(16*K^2) ≤ A'.card ∧ (B.card:ℝ)/(16*K^2) ≤ B'.card ∧
      (((A'.product B').image fun p => p.1+p.2).card:ℝ) ≤
        4096*K^8*Real.sqrt ((A.card:ℝ)*B.card) ∧
      (A.card:ℝ)*B.card/(16*K^2) ≤ (P ∩ A'.product B').card := by
  let R := fun a b : G => (a,b) ∈ P
  letI : DecidableRel R := fun a b => inferInstanceAs (Decidable ((a,b) ∈ P))
  have hE : bsgEdges A B R = P := by
    ext p
    rcases p with ⟨a,b⟩
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨hP h,h⟩⟩
  have hs : renBSGRestrictedSums A B R = P.image (fun p => p.1+p.2) := by
    change (bsgEdges A B R).image _ = _
    rw [hE]
  rw [← hE] at hedge
  rw [← hs] at hsmall
  obtain ⟨A',hA',B',hB',ha,hb,hS,hp⟩ := renBSG_finite A B R hK hedge hsmall
  have he : bsgEdges A' B' R = P ∩ A'.product B' := by
    ext p
    rcases p with ⟨a,b⟩
    exact ⟨fun h => mem_inter.mpr ⟨(mem_filter.mp h).2,(mem_filter.mp h).1⟩,
      fun h => mem_filter.mpr ⟨(mem_inter.mp h).2,(mem_inter.mp h).1⟩⟩
  exact ⟨A',hA',B',hB',ha,hb,hS,he ▸ hp⟩

end
end Falconer
