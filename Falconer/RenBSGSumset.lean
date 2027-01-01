import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Counting length-three walks in a finite bipartite relation by their
three restricted sums, with different endpoint sums in disjoint fibers.
This works over any additive commutative group, including diagonal walks. -/
namespace Falconer
noncomputable section
open Finset
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def renBSGRestrictedSums (A B : Finset G) (R : G → G → Prop)
    [DecidableRel R] : Finset G :=
  ((A.product B).filter fun p => R p.1 p.2).image fun p => p.1+p.2

def renBSGWalkPairs (A B : Finset G) (R : G → G → Prop)
    [DecidableRel R] (a b : G) : Finset (G × G) :=
  (A.product B).filter fun p => R a p.2 ∧ R p.1 p.2 ∧ R p.1 b

theorem renBSGRestricted_mem (A B : Finset G) (R : G → G → Prop)
    [DecidableRel R] {a b : G} (ha : a ∈ A) (hb : b ∈ B) (hR : R a b) :
    a+b ∈ renBSGRestrictedSums A B R := by
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hR⟩,rfl⟩

theorem renBSG_walk_fiber_bound (A B : Finset G) (R : G → G → Prop)
    [DecidableRel R] {a b : G} (ha : a ∈ A) (hb : b ∈ B) :
    (renBSGWalkPairs A B R a b).card ≤
      (((renBSGRestrictedSums A B R).product
        ((renBSGRestrictedSums A B R).product (renBSGRestrictedSums A B R))).filter
       fun t => t.1 - t.2.1 + t.2.2 = a+b).card := by
  let f : G × G → G × (G × G) := fun p => (a+p.2,(p.1+p.2,p.1+b))
  have hi : Set.InjOn f (↑(renBSGWalkPairs A B R a b) : Set (G × G)) := by
    intro p hp q hq he
    apply Prod.ext
    · exact add_right_cancel (congrArg (fun t : G × (G × G) => t.2.2) he)
    · exact add_left_cancel (congrArg (fun t : G × (G × G) => t.1) he)
  rw [← Finset.card_image_of_injOn hi]
  apply card_le_card
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,h1,h2,h3⟩ := mem_filter.mp hp
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨renBSGRestricted_mem A B R ha hp2 h1,
    mem_product.mpr ⟨renBSGRestricted_mem A B R hp1 hp2 h2,
      renBSGRestricted_mem A B R hp1 hb h3⟩⟩,?_⟩
  dsimp [f]
  abel

theorem renBSG_walk_mono_left (A A' B : Finset G) (R : G → G → Prop)
    [DecidableRel R] (h : A' ⊆ A) (a b : G) :
    renBSGWalkPairs A' B R a b ⊆ renBSGWalkPairs A B R a b := by
  intro p hp
  obtain ⟨hp,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h ha,hb⟩,hr⟩

/-- Every endpoint sum has at least L distinct triples of restricted
sums, and the alternating sum identifies its fiber. -/
theorem renBSG_walk_sumset_count (A B A' B' : Finset G) (R : G → G → Prop)
    [DecidableRel R] (hA : A' ⊆ A) (hB : B' ⊆ B) {L : ℝ}
    (hwalk : ∀ a∈A', ∀ b∈B', L ≤ (renBSGWalkPairs A B R a b).card) :
    ((((A'.product B').image fun p => p.1+p.2).card):ℝ)*L ≤
      ((renBSGRestrictedSums A B R).card:ℝ)^3 := by
  let S := (A'.product B').image fun p => p.1+p.2
  let V := renBSGRestrictedSums A B R
  let cube := V.product (V.product V)
  let alt : G × (G × G) → G := fun t => t.1-t.2.1+t.2.2
  calc
    _ = ∑ _z ∈ S, L := by simp [S]
    _ ≤ ∑ z ∈ S, ((cube.filter fun t => alt t = z).card:ℝ) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      exact (hwalk a ha b hb).trans (by exact_mod_cast renBSG_walk_fiber_bound A B R (hA ha) (hB hb))
    _ = (((cube.filter fun t => alt t ∈ S).card):ℝ) := by
      exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter cube S alt
    _ ≤ (cube.card:ℝ) := by exact_mod_cast Finset.card_filter_le cube _
    _ = _ := by simp [cube, V, pow_succ]; ring

theorem renBSG_sumset_bound (A B A' B' : Finset G) (R : G → G → Prop)
    [DecidableRel R] (hA : A' ⊆ A) (hB : B' ⊆ B)
    {K : ℝ} (hK : 1 ≤ K) (ha : A.Nonempty) (hb : B.Nonempty)
    (hwalk : ∀ a∈A', ∀ b∈B', (A.card:ℝ)*B.card/(4096*K^5) ≤
      (renBSGWalkPairs A B R a b).card)
    (hsmall : (renBSGRestrictedSums A B R).card ≤ K*Real.sqrt ((A.card:ℝ)*B.card)) :
    (((A'.product B').image fun p => p.1+p.2).card:ℝ) ≤
        4096*K^8*Real.sqrt ((A.card:ℝ)*B.card) := by
  have hp : 0 < (A.card:ℝ)*B.card := mul_pos (by exact_mod_cast card_pos.mpr ha)
    (by exact_mod_cast card_pos.mpr hb)
  have hKp : 0 < K := by linarith
  have hden : 0 < 4096*K^5 := by positivity
  have hs := renBSG_walk_sumset_count A B A' B' R hA hB hwalk
  have hcube : ((renBSGRestrictedSums A B R).card:ℝ)^3 ≤
      (K*Real.sqrt ((A.card:ℝ)*B.card))^3 :=
    pow_le_pow_left₀ (by positivity) hsmall 3
  have hprod := (div_le_iff₀ hden).mp (show
      (((A'.product B').image fun p => p.1+p.2).card:ℝ) * ((A.card:ℝ)*B.card) /
        (4096*K^5) ≤ (K*Real.sqrt ((A.card:ℝ)*B.card))^3 by
      rw [mul_div_assoc]; exact hs.trans hcube)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ (K*Real.sqrt ((A.card:ℝ)*B.card))^3 * (4096*K^5) := hprod
    _ = _ := by
      have hsquare := Real.sq_sqrt hp.le
      calc
        _ = 4096*K^8*(Real.sqrt ((A.card:ℝ)*B.card))^3 := by ring
        _ = _ := by
          have hc : (Real.sqrt ((A.card:ℝ)*B.card))^3 =
              ((A.card:ℝ)*B.card)*Real.sqrt ((A.card:ℝ)*B.card) := by
            rw [pow_succ,hsquare]
          rw [hc]; ring

/-- Internal walks using only the selected left vertices suffice for
the full restricted-sum bound. -/
theorem renBSG_sumset_bound_internal (A B A' B' : Finset G) (R : G → G → Prop)
    [DecidableRel R] (hA : A' ⊆ A) (hB : B' ⊆ B)
    {K : ℝ} (hK : 1 ≤ K) (ha : A.Nonempty) (hb : B.Nonempty)
    (hwalk : ∀ a∈A', ∀ b∈B', (A.card:ℝ)*B.card/(4096*K^5) ≤
      (renBSGWalkPairs A' B R a b).card)
    (hsmall : (renBSGRestrictedSums A B R).card ≤ K*Real.sqrt ((A.card:ℝ)*B.card)) :
    (((A'.product B').image fun p => p.1+p.2).card:ℝ) ≤
        4096*K^8*Real.sqrt ((A.card:ℝ)*B.card) := by
  apply renBSG_sumset_bound A B A' B' R hA hB hK ha hb _ hsmall
  intro a ha b hb
  exact (hwalk a ha b hb).trans
    (by exact_mod_cast card_le_card (renBSG_walk_mono_left A A' B R hA a b))

/-- A single edge admits its diagonal length-three walk; the map never
requires the two left or the two right vertices to be distinct. -/
theorem renBSG_single_edge_smoke :
    (renBSGWalkPairs ({0}:Finset ℤ) {0} (fun _ _ => True) 0 0).card = 1 := by
  simp [renBSGWalkPairs]


end
end Falconer
