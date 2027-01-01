import Falconer.RadialFullHitTree
import Falconer.RadialOuterContact
import Falconer.RadialOriginalMassLabels
import Falconer.RadialMiddleCover
import Falconer.RadialMiddleTaylor

/-! At fixed resolution the selected contact depths need not agree between
original-mass classes. This module performs the actual three-factor cap
assembly and pays local score deletions on original classes, without
renormalizing witness masses or charging the number of classes. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

variable {X P E I J : Type*} [MeasurableSpace X] [MeasurableSpace P]
  [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def radialActualContactFactor (R q A B c θ : ℝ) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (R^(-q*(1-B)+θ))
  | 1 => ENNReal.ofReal (R^(-(q+c/2)*(B-A)))
  | _ => ENNReal.ofReal (R^(-q*A+θ))

/-- The middle interval's extra exponent survives both outer losses. -/
theorem radialActualContactFactor_product {R q A B c θ h : ℝ}
    (hR : 1 < R) (hc : 0 ≤ c) (hh : h ≤ B-A) :
    (∏ k ∈ Finset.range 3, radialActualContactFactor R q A B c θ k) ≤
      ENNReal.ofReal (R^(-q-c*h/2+2*θ)) := by
  rw [Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_succ]
  simp only [Finset.prod_range_zero,one_mul,radialActualContactFactor]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by linarith : 0<R),← Real.rpow_add (by linarith : 0<R)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le hR.le
  nlinarith [mul_le_mul_of_nonneg_left hh hc]

/-- Choosing theta = c*h/20 gives the uniform gain 2*c*h/5. -/
theorem radialActualContactFactor_gain {R q A B c h : ℝ}
    (hR : 1 < R) (hc : 0 ≤ c) (hh : h ≤ B-A) :
    (∏ k ∈ Finset.range 3, radialActualContactFactor R q A B c (c*h/20) k) ≤
      ENNReal.ofReal (R^(-(q+2*c*h/5))) := by
  apply (radialActualContactFactor_product hR hc hh).trans
  rw [show -q-c*h/2+2*(c*h/20) = -(q+2*c*h/5) by ring]

def radialActualBadParent (μ : Measure X) (C Q : Set X)
    (Γ : Set (X × P)) (π : P × X → E) (r : ℝ) (a : ℝ≥0∞) :
    Set (X × P) :=
  (Γ ∩ Prod.fst ⁻¹' (C ∩ Q)) ∩
    {zp | a < (μ.restrict C) (Q ∩ {y | dist (π (zp.2,zp.1)) (π (zp.2,y)) ≤ r}) /
      (μ.restrict C) Q}

theorem radialActualBadParent_measurable (μ : Measure X) [IsFiniteMeasure μ]
    (C Q : Set X) (hC : MeasurableSet C) (hQ : MeasurableSet Q)
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ) (π : P × X → E) (hπ : Measurable π)
    (r : ℝ) (a : ℝ≥0∞) :
    MeasurableSet (radialActualBadParent μ C Q Γ π r a) := by
  unfold radialActualBadParent
  apply (hΓ.inter (measurable_fst (hC.inter hQ))).inter
  exact measurable_swap (radial_actual_local_deletion_measurable
    (μ.restrict C) Q hQ π hπ r a)

/-- Bad scores at a selected level are paid on full original class parent
masses. No extra factor for the number of parents. -/
theorem radialActualLevel_payment (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν]
    (C : Set X) (Q : J → Set X) (parents : Finset J)
    (hC : MeasurableSet C) (hQ : ∀ n, MeasurableSet (Q n))
    (hdisj : PairwiseDisjoint (↑parents : Set J) Q)
    (Γ : Set (X × P)) (π : P × X → E) (r : ℝ) (a ε : ℝ≥0∞)
    (hpayment : ∀ n ∈ parents,
      (μ.prod ν) (radialActualBadParent μ C (Q n) Γ π r a) ≤ ε * (μ.restrict C) (Q n)) :
    (μ.prod ν) (⋃ n ∈ parents, radialActualBadParent μ C (Q n) Γ π r a) ≤ ε * μ C := by
  apply (measure_biUnion_finset_le parents _).trans
  calc
    _ ≤ ∑ n ∈ parents, ε * (μ.restrict C) (Q n) := Finset.sum_le_sum hpayment
    _ = ε * ∑ n ∈ parents, (μ.restrict C) (Q n) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * μ C := by
      rw [← measure_biUnion_finset hdisj (fun n _ => hQ n)]
      apply mul_le_mul_left'
      exact (measure_mono (subset_univ _)).trans_eq (by simp [Measure.restrict_apply_univ])

def radialActualClassGood (μ : Measure X) (C : Set X)
    (Q : J → Set X) (parents : ℕ → Finset J) (Γ : Set (X × P))
    (π : P × X → E) (r : ℕ → ℝ) (a : ℕ → ℝ≥0∞) : Set (X × P) :=
  (Γ ∩ Prod.fst ⁻¹' C) \ ⋃ k ∈ Finset.range 3,
    ⋃ n ∈ parents k, radialActualBadParent μ C (Q n) Γ π (r k) (a k)

theorem radialActualClassGood_measurable (μ : Measure X) [IsFiniteMeasure μ]
    (C : Set X) (hC : MeasurableSet C) (Q : J → Set X) (hQ : ∀ n, MeasurableSet (Q n))
    (parents : ℕ → Finset J) (Γ : Set (X × P)) (hΓ : MeasurableSet Γ)
    (π : P × X → E) (hπ : Measurable π) (r : ℕ → ℝ) (a : ℕ → ℝ≥0∞) :
    MeasurableSet (radialActualClassGood μ C Q parents Γ π r a) := by
  apply (hΓ.inter (measurable_fst hC)).diff
  exact (Finset.range 3).measurableSet_biUnion fun k _ =>
    (parents k).measurableSet_biUnion fun n _ =>
      radialActualBadParent_measurable μ C (Q n) hC (hQ n) Γ hΓ π hπ (r k) (a k)

theorem radialActualClassGood_payment (μ : Measure X) (ν : Measure P)
    [IsFiniteMeasure μ] [SFinite ν]
    (C : Set X) (hC : MeasurableSet C) (Q : J → Set X) (hQ : ∀ n, MeasurableSet (Q n))
    (parents : ℕ → Finset J)
    (hdisj : ∀ k < 3, PairwiseDisjoint (↑(parents k) : Set J) Q)
    (Γ : Set (X × P)) (π : P × X → E) (r : ℕ → ℝ)
    (a ε : ℕ → ℝ≥0∞)
    (hpayment : ∀ k < 3, ∀ n ∈ parents k,
      (μ.prod ν) (radialActualBadParent μ C (Q n) Γ π (r k) (a k)) ≤
      ε k * (μ.restrict C) (Q n)) :
    (μ.prod ν) ((Γ ∩ Prod.fst ⁻¹' C) \ radialActualClassGood μ C Q parents Γ π r a)
      ≤ (∑ k ∈ Finset.range 3, ε k) * μ C := by
  apply (measure_mono (show (Γ ∩ Prod.fst ⁻¹' C) \ radialActualClassGood μ C Q parents Γ π r a
      ⊆ ⋃ k ∈ Finset.range 3, ⋃ n ∈ parents k, radialActualBadParent μ C (Q n) Γ π (r k) (a k) from ?_)).trans
  · apply (measure_biUnion_finset_le _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => radialActualLevel_payment μ ν C Q (parents k)
      hC hQ (hdisj k (Finset.mem_range.mp hk)) Γ π (r k) (a k) (ε k)
      (hpayment k (Finset.mem_range.mp hk))
  · intro zp hzp
    by_contra hn
    exact hzp.2 ⟨hzp.1,hn⟩

/-- The actual cap at a fixed pin is bounded by the three local score
factors; the hit argument pays all original class mass in each child. -/
theorem radialActualClassGood_cap (μ : Measure X) [IsFiniteMeasure μ]
    (C : Set X) (hC : MeasurableSet C) (Q : J → Set X) (hQ : ∀ n, MeasurableSet (Q n))
    (parents : ℕ → Finset J) (Γ : Set (X × P))
    (π : P × X → E) (r : ℕ → ℝ) (a : ℕ → ℝ≥0∞)
    (children : J → Finset J) (depth : J → ℕ) (root : J)
    (hroot : depth root = 3) (hrootQ : C ⊆ Q root)
    (hdepth : ∀ n, depth n ≤ 3)
    (hparents : ∀ k < 3, ∀ n, depth n = k+1 → n ∈ parents k)
    (hchild : ∀ k n, depth n = k+1 → ∀ j ∈ children n, depth j = k)
    (hsub : ∀ n j, j ∈ children n → Q j ⊆ Q n)
    (hcover : ∀ k n, depth n = k+1 → Q n ⊆ ⋃ j ∈ children n, Q j)
    (hdisj : ∀ n, PairwiseDisjoint (↑(children n) : Set J) Q)
    (δ : ℝ) (D : ℕ → ℝ) (hr : ∀ k < 3, 2*δ+D k ≤ r k)
    (hdiam : ∀ p k n, depth n = k+1 → ∀ j ∈ children n,
      ∀ z ∈ Q j, ∀ y ∈ Q j, dist (π (p,z)) (π (p,y)) ≤ D k)
    (p : P) (v : E) :
    μ {z | (z,p) ∈ radialActualClassGood μ C Q parents Γ π r a ∧ dist (π (p,z)) v ≤ δ}
      ≤ (∏ k ∈ Finset.range 3, a k) * μ C := by
  let W := {z | (z,p) ∈ radialActualClassGood μ C Q parents Γ π r a ∧ dist (π (p,z)) v ≤ δ}
  have hWC : W ⊆ C := fun z hz => hz.1.1.2
  have he : μ W = (μ.restrict C) W := by
    rw [Measure.restrict_apply' hC, inter_eq_left.mpr hWC]
  rw [show {z | (z,p) ∈ radialActualClassGood μ C Q parents Γ π r a ∧ dist (π (p,z)) v ≤ δ} = W from rfl,he]
  have hc := radial_full_hit_cap_product (μ.restrict C) Q children W (fun z => π (p,z))
    v δ D a depth (fun z hz => hz.2) hchild hsub hcover (hdiam p) hdisj hQ ?_ 3 root hroot
  · have hwroot : W ∩ Q root = W := inter_eq_left.mpr (hWC.trans hrootQ)
    have hμroot : (μ.restrict C) (Q root) = μ C := by
      rw [Measure.restrict_apply' hC,inter_eq_right.mpr hrootQ]
    rwa [hwroot,hμroot] at hc
  · intro k n hn z hz
    by_cases hk : k < 3
    · have hgood := hz.1.1
      have hbad : (z,p) ∉ radialActualBadParent μ C (Q n) Γ π (r k) (a k) := by
        intro H
        apply hgood.2
        exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,mem_iUnion₂.mpr
          ⟨n,hparents k hk n hn,H⟩⟩
      have hs : (μ.restrict C) (Q n ∩ {y | dist (π (p,z)) (π (p,y)) ≤ r k}) /
          (μ.restrict C) (Q n) ≤ a k := by
        apply le_of_not_gt
        intro hh
        exact hbad ⟨⟨hgood.1.1, hgood.1.2,hz.2⟩,hh⟩
      have hsub' : Q n ∩ {y | dist (π (p,z)) (π (p,y)) ≤ 2*δ+D k} ⊆
          Q n ∩ {y | dist (π (p,z)) (π (p,y)) ≤ r k} := fun y hy =>
        ⟨hy.1,hy.2.trans (hr k hk)⟩
      exact (ENNReal.div_le_div_right (measure_mono hsub') _).trans hs
    · have hh := hdepth n
      omega

/-- Finite tree of original source cells at the selected class contact
depths, not at every intervening dyadic depth. -/
structure RadialActualClassTree (X J : Type*) [MeasurableSpace X] where
  cell : J → Set X
  parents : ℕ → Finset J
  children : J → Finset J
  depth : J → ℕ
  root : J
  root_depth : depth root = 3
  depth_le : ∀ n, depth n ≤ 3
  cell_measurable : ∀ n, MeasurableSet (cell n)
  parent_mem : ∀ k < 3, ∀ n, depth n = k+1 → n ∈ parents k
  parent_disjoint : ∀ k < 3, PairwiseDisjoint (↑(parents k) : Set J) cell
  child_depth : ∀ k n, depth n = k+1 → ∀ j ∈ children n, depth j = k
  child_sub : ∀ n j, j ∈ children n → cell j ⊆ cell n
  child_cover : ∀ k n, depth n = k+1 → cell n ⊆ ⋃ j ∈ children n, cell j
  child_disjoint : ∀ n, PairwiseDisjoint (↑(children n) : Set J) cell

/-- Assemble the one-sided one-scale gain for classes carrying arbitrary
different valid contact intervals. The only deep input is the local
score deletion estimate (middle linear incidence and outer annulus
bounds); the final angle cap is proved from the actual tree and relation. -/
theorem radialActualOneScale_classes (μ : Measure X) (ν : Measure P)
    [IsProbabilityMeasure μ] [SFinite ν]
    (Γ : Set (X × P)) (hΓ : MeasurableSet Γ)
    (π : P × X → E) (hπ : Measurable π)
    (classes : Finset I) (C : I → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : PairwiseDisjoint (↑classes : Set I) C)
    (hΓcover : Γ ⊆ Prod.fst ⁻¹' (⋃ i ∈ classes, C i))
    (tree : I → RadialActualClassTree X J)
    (hCroot : ∀ i ∈ classes, C i ⊆ (tree i).cell (tree i).root)
    (R q c h : ℝ) (hR : 1 < R) (hc : 0 ≤ c)
    (A B : I → ℝ) (hBA : ∀ i ∈ classes, h ≤ B i-A i)
    (δ : ℝ) (r D : I → ℕ → ℝ)
    (hr : ∀ i ∈ classes, ∀ k < 3, 2*δ+D i k ≤ r i k)
    (hdiam : ∀ i ∈ classes, ∀ p k n, (tree i).depth n = k+1 →
      ∀ j ∈ (tree i).children n, ∀ z ∈ (tree i).cell j, ∀ y ∈ (tree i).cell j,
        dist (π (p,z)) (π (p,y)) ≤ D i k)
    (hpayment : ∀ i ∈ classes, ∀ k < 3, ∀ n ∈ (tree i).parents k,
      (μ.prod ν) (radialActualBadParent μ (C i) ((tree i).cell n) Γ π (r i k)
        (radialActualContactFactor R q (A i) (B i) c (c*h/20) k)) ≤
      ENNReal.ofReal (R^(-c*h/40)) * (μ.restrict (C i)) ((tree i).cell n)) :
    ∃ G : Set (X × P), MeasurableSet G ∧ G ⊆ Γ ∧
      (μ.prod ν) (Γ \ G) ≤ 3 * ENNReal.ofReal (R^(-c*h/40)) ∧
      ∀ p v, μ {z | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} ≤
        ENNReal.ofReal (R^(-(q+2*c*h/5))) := by
  let a i := radialActualContactFactor R q (A i) (B i) c (c*h/20)
  let H i := radialActualClassGood μ (C i) (tree i).cell (tree i).parents Γ π (r i) (a i)
  let G := ⋃ i ∈ classes, H i
  let ε := ENNReal.ofReal (R^(-c*h/40))
  let b := ENNReal.ofReal (R^(-(q+2*c*h/5)))
  have hmass : (∑ i ∈ classes, μ (C i)) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj (fun i _ => hC i)]
    exact (measure_mono (subset_univ _)).trans_eq (by simp)
  refine ⟨G,classes.measurableSet_biUnion (fun i _ =>
    radialActualClassGood_measurable μ (C i) (hC i) (tree i).cell
      (tree i).cell_measurable (tree i).parents Γ hΓ π hπ (r i) (a i)),?_,?_,?_⟩
  · intro zp hz
    obtain ⟨i,hi,hzp⟩ := mem_iUnion₂.mp hz
    exact hzp.1.1
  · have hsub : Γ \ G ⊆ ⋃ i ∈ classes, (Γ ∩ Prod.fst ⁻¹' C i) \ H i := by
      intro zp hz
      obtain ⟨i,hi,hC'⟩ := mem_iUnion₂.mp (hΓcover hz.1)
      exact mem_iUnion₂.mpr ⟨i,hi,⟨hz.1,hC'⟩,fun h => hz.2 (mem_iUnion₂.mpr ⟨i,hi,h⟩)⟩
    apply (measure_mono hsub).trans
    apply (measure_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ i ∈ classes, (3*ε)*μ (C i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hp := radialActualClassGood_payment μ ν (C i) (hC i)
          (tree i).cell (tree i).cell_measurable (tree i).parents (tree i).parent_disjoint
          Γ π (r i) (a i) (fun _ => ε) (hpayment i hi)
        simpa [H,nsmul_eq_mul] using hp
      _ = (3*ε)*∑ i ∈ classes, μ (C i) := (Finset.mul_sum _ _ _).symm
      _ ≤ 3*ε := by simpa only [mul_one] using mul_le_mul_left' hmass (3*ε)
  · intro p v
    have hsub : {z | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} ⊆
        ⋃ i ∈ classes, {z | (z,p) ∈ H i ∧ dist (π (p,z)) v ≤ δ} := by
      intro z hz
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hz.1
      exact mem_iUnion₂.mpr ⟨i,hi,h,hz.2⟩
    apply (measure_mono hsub).trans
    apply (measure_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ i ∈ classes, b*μ (C i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hp := radialActualClassGood_cap μ (C i) (hC i)
          (tree i).cell (tree i).cell_measurable (tree i).parents Γ π (r i) (a i)
          (tree i).children (tree i).depth (tree i).root (tree i).root_depth
          (hCroot i hi) (tree i).depth_le (tree i).parent_mem
          (tree i).child_depth (tree i).child_sub (tree i).child_cover (tree i).child_disjoint
          δ (D i) (hr i hi) (hdiam i hi) p v
        exact hp.trans (mul_le_mul_right'
          (radialActualContactFactor_gain hR hc (hBA i hi)) _)
      _ = b*∑ i ∈ classes, μ (C i) := (Finset.mul_sum _ _ _).symm
      _ ≤ b := by simpa only [mul_one] using mul_le_mul_left' hmass b

end
end Falconer
