import Falconer.FrostmanGridLevel
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Conditional Frostman bound in the actual half-open dyadic grid.
The denominator is the true mass of the anchor, not its model weight.
All spatial masses are taken in the original class law. -/
open Set MeasureTheory Metric
open scoped ENNReal NNReal BigOperators

namespace Falconer
namespace FrostmanCube
noncomputable section

variable {d : ℕ}

theorem carrier_measurable (C : FrostmanCube d) : MeasurableSet C.carrier := by
  have h : C.carrier = ⋂ i : Fin d, (fun x : Fin d → ℝ => x i) ⁻¹' Ico (C.origin i) (C.origin i + C.side) := by
    ext x
    simp [carrier]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico

theorem card_closedBall_hit_le (C : FrostmanCube d) (P : Finset (List (Fin d → Bool)))
    (n : ℕ) (hdepth : ∀ p ∈ P, p.length = n)
    {z : Fin d → ℝ} {r : ℝ} (hr : r ≤ C.side / 2^n)
    (hHit : ∀ p ∈ P, ((C.descend p).carrier ∩ closedBall z r).Nonempty) :
    P.card ≤ 7^d := by
  classical
  have hex (p : P) : ∃ x, x ∈ (C.descend p.val).carrier ∩ closedBall z r := hHit p.val p.property
  choose x hx using hex
  apply C.card_hit_le P n hdepth x (fun p => (hx p).1)
  intro p q i
  rw [← Real.dist_eq,descend_side,hdepth p.val p.property]
  apply (dist_le_pi_dist _ _ i).trans
  have h₁ := mem_closedBall.mp (hx p).2
  have h₂ := mem_closedBall.mp (hx q).2
  linarith [dist_triangle_right (x p) (x q) z]

theorem restrict_closedBall_grid_le (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) (n : ℕ) (M : ℝ≥0∞)
    (hbudget : ∀ p : List (Fin d → Bool), p.length = n → μ (C.descend p).carrier ≤ M)
    {z : Fin d → ℝ} {r : ℝ} (hr : r ≤ C.side / 2^n) :
    μ (C.carrier ∩ closedBall z r) ≤ (7^d : ℕ) * M := by
  classical
  let P := (frontier n ([] : List (Fin d → Bool))).filter
    (fun p => ((C.descend p).carrier ∩ closedBall z r).Nonempty)
  have hdepth : ∀ p ∈ P, p.length = n := by
    intro p hp
    obtain ⟨t,ht,he⟩ := (frontier_spec n).mp (Finset.mem_filter.mp hp).1
    simpa [he] using ht
  have hcard := C.card_closedBall_hit_le P n hdepth hr
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hcover : C.carrier ∩ closedBall z r ⊆ ⋃ p ∈ P, (C.descend p).carrier := by
    intro x hx
    obtain ⟨p,hp,hxc⟩ := C.exists_descend hx.1 n
    have hmem : p ∈ P := Finset.mem_filter.mpr
      ⟨(frontier_spec n).mpr ⟨p,hp,rfl⟩,⟨x,hxc,hx.2⟩⟩
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hmem,hxc⟩⟩
  calc
    _ ≤ μ (⋃ p ∈ P, (C.descend p).carrier) := measure_mono hcover
    _ ≤ ∑ p ∈ P, μ (C.descend p).carrier := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ P, M := Finset.sum_le_sum fun p hp => hbudget p (hdepth p hp)
    _ = (P.card : ℝ≥0∞)*M := by simp
    _ ≤ _ := mul_le_mul_right' (by exact_mod_cast hcard) _

def conditionalLaw (μ : Measure (Fin d → ℝ)) (C : FrostmanCube d) :
    Measure (Fin d → ℝ) :=
  (μ C.carrier)⁻¹ • μ.restrict C.carrier

theorem conditionalLaw_univ (μ : Measure (Fin d → ℝ)) (C : FrostmanCube d)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤) :
    conditionalLaw μ C univ = 1 := by
  rw [conditionalLaw,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel hpos hfin

/-- Every level uses the actual conditional denominator once. -/
theorem conditionalLaw_closedBall_level_le (μ : Measure (Fin d → ℝ)) (C : FrostmanCube d)
    (n : ℕ) (M : ℝ≥0∞)
    (hbudget : ∀ p : List (Fin d → Bool), p.length = n →
      μ (C.descend p).carrier ≤ M * μ C.carrier)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤)
    {z : Fin d → ℝ} {r : ℝ} (hr : r ≤ C.side / 2^n) :
    conditionalLaw μ C (closedBall z r) ≤ (7^d : ℕ)*M := by
  rw [conditionalLaw,Measure.smul_apply, Measure.restrict_apply isClosed_closedBall.measurableSet,inter_comm]
  apply (mul_le_mul_left' (C.restrict_closedBall_grid_le μ n _ hbudget hr) _).trans_eq
  rw [show (μ C.carrier)⁻¹ * ((7^d : ℕ) * (M * μ C.carrier)) =
      ((7^d : ℕ) : ℝ≥0∞) * M * ((μ C.carrier)⁻¹ * μ C.carrier) by push_cast; ac_rfl,
      ENNReal.inv_mul_cancel hpos hfin,mul_one]

/-- Every radius down to the finest level has a comparable covering level
within the same finite grid. No deeper Frostman assumption is needed. -/
theorem exists_dyadic_side_bounded (C : FrostmanCube d) (N : ℕ) {r : ℝ}
    (hr : 0 < r) (hlow : C.side / 2^N ≤ r) (hhigh : r ≤ C.side) :
    ∃ n ≤ N, r ≤ C.side / 2^n ∧ C.side / 2^n < 2*r := by
  obtain ⟨n,hn,hclose⟩ := C.exists_dyadic_side hr hhigh
  by_cases h : n ≤ N
  · exact ⟨n,h,hn,hclose⟩
  · have hnN : N ≤ n := by omega
    have hs : C.side / (2:ℝ)^n ≤ C.side / 2^N :=
      div_le_div_of_nonneg_left C.pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) hnN)
    refine ⟨N,le_rfl,hn.trans hs,?_⟩
    linarith

/-- Full conditional-ball Frostman bound on the anchor, assuming its
true descendant/anchor mass ratios. -/
theorem conditionalLaw_frostman_actual (μ : Measure (Fin d → ℝ)) (C : FrostmanCube d)
    (N : ℕ) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤)
    (hbudget : ∀ p : List (Fin d → Bool), p.length ≤ N →
      μ (C.descend p).carrier ≤ ENNReal.ofReal (K*((2:ℝ)^p.length)⁻¹^S) * μ C.carrier)
    (z : Fin d → ℝ) (r : ℝ)
    (hlow : C.side / 2^N ≤ r) (hhigh : r ≤ C.side) :
    conditionalLaw μ C (closedBall z r) ≤ ENNReal.ofReal ((7:ℝ)^d * K * (2*r/C.side)^S) := by
  have hr : 0 < r := (div_pos C.pos (by positivity : 0 < (2:ℝ)^N)).trans_le hlow
  obtain ⟨n,hn,hcover,hclose⟩ := C.exists_dyadic_side_bounded N hr hlow hhigh
  have h := C.conditionalLaw_closedBall_level_le μ n
    (ENNReal.ofReal (K*((2:ℝ)^n)⁻¹^S))
    (fun p hp => by rw [← hp]; exact hbudget p (hp ▸ hn)) hpos hfin (z := z) hcover
  apply h.trans
  have hrad : ((2:ℝ)^n)⁻¹ ≤ 2*r/C.side := by
    rw [← one_div]
    apply (le_div_iff₀ C.pos).mpr
    rw [mul_comm, ← div_eq_mul_one_div]
    exact hclose.le
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hrad hS) hK) (by positivity)

/-- The anchor is rescaled to unit coordinate side. The Euclidean ball
is contained in a coordinate ball of the same radius; the actual
conditional denominator is unchanged by the pushforward. -/
theorem conditionalLaw_rescaled_euclidean_supported (μ : Measure (Fin d → ℝ))
    (C : FrostmanCube d) (N : ℕ) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤)
    (hbudget : ∀ p : List (Fin d → Bool), p.length ≤ N →
      μ (C.descend p).carrier ≤ ENNReal.ofReal (K*((2:ℝ)^p.length)⁻¹^S) * μ C.carrier) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, ‖x‖ ≤ max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)) ∧
      (∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        ν (closedBall z r) ≤ ENNReal.ofReal ((7:ℝ)^d * K * (2*r)^S)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ) := WithLp.equiv 2 _
  have hl : LipschitzWith 1 e := PiLp.lipschitzWith_equiv 2 _
  have ha : AntilipschitzWith _ e := PiLp.antilipschitzWith_equiv 2 _
  have he : Continuous e.symm := by
    apply LipschitzWith.continuous (K := ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal))
    intro x y
    simpa using ha (e.symm x) (e.symm y)
  let f (x : Fin d → ℝ) := e.symm (C.side⁻¹ • (x - C.origin))
  have hf : Measurable f := he.measurable.comp
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  let ν := (conditionalLaw μ C).map f
  refine ⟨ν,⟨?_⟩,?_,?_⟩
  · rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ]
    exact C.conditionalLaw_univ μ hpos hfin
  · have hae : ∀ᵐ x ∂conditionalLaw μ C, x ∈ C.carrier :=
      Measure.ae_smul_measure (ae_restrict_mem C.carrier_measurable) _
    apply (ae_map_iff hf.aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)).mpr
    filter_upwards [hae] with x hx
    have hdist := C.dist_le_side hx C.origin_mem
    have hnorm : ‖C.side⁻¹ • (x-C.origin)‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr C.pos),← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr C.pos.le)).trans_eq (inv_mul_cancel₀ C.pos.ne')
    have h := ha.le_mul_dist (f x) 0
    have hs : ‖f x‖ ≤ ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ) *
      ‖C.side⁻¹ • (x-C.origin)‖ := by
      have he0 : e 0 = 0 := rfl
      simpa [f,he0,edist_dist] using h
    exact (hs.trans (by simpa using mul_le_mul_of_nonneg_left hnorm (by positivity :
      0 ≤ ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)))).trans (le_max_right _ _)
  · intro r hr hru z
    rw [Measure.map_apply hf isClosed_closedBall.measurableSet]
    let w := C.origin + C.side • e z
    have hsub : f ⁻¹' closedBall z r ⊆ closedBall w (C.side*r) := by
      intro x hx
      have h := hl.dist_le_mul (f x) z
      have hd : dist (e (f x)) (e z) ≤ r := h.trans (by simpa using (mem_closedBall.mp hx))
      have heq : e (f x) = C.side⁻¹ • (x-C.origin) := e.apply_symm_apply _
      rw [heq,dist_eq_norm] at hd
      rw [mem_closedBall,dist_eq_norm]
      have hform : x-w = C.side • (C.side⁻¹ • (x-C.origin) - e z) := by
        dsimp [w]
        rw [smul_sub,smul_smul,mul_inv_cancel₀ C.pos.ne',one_smul]
        abel
      rw [hform,norm_smul,Real.norm_eq_abs,abs_of_pos C.pos]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hd) C.pos.le
    apply (measure_mono hsub).trans
    have hlow : C.side / 2^N ≤ C.side*r := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hr C.pos.le
    have hhigh : C.side*r ≤ C.side := mul_le_of_le_one_right C.pos.le hru
    have H := C.conditionalLaw_frostman_actual μ N hS hK hpos hfin hbudget w (C.side*r) hlow hhigh
    convert H using 4 <;> field_simp [C.pos.ne'] <;> ring


/-- The anchor is rescaled to unit coordinate side. The Euclidean ball
is contained in a coordinate ball of the same radius; the actual
conditional denominator is unchanged by the pushforward. -/
theorem conditionalLaw_rescaled_euclidean (μ : Measure (Fin d → ℝ))
    (C : FrostmanCube d) (N : ℕ) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤)
    (hbudget : ∀ p : List (Fin d → Bool), p.length ≤ N →
      μ (C.descend p).carrier ≤ ENNReal.ofReal (K*((2:ℝ)^p.length)⁻¹^S) * μ C.carrier) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      (∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        ν (closedBall z r) ≤ ENNReal.ofReal ((7:ℝ)^d * K * (2*r)^S)) := by
  obtain ⟨ν,hν,_,hF⟩ := C.conditionalLaw_rescaled_euclidean_supported μ N hS hK hpos hfin hbudget
  exact ⟨ν,hν,hF⟩

/-- Here m is the base-two mass profile in depth units, and A(j)=m(j)-Sj.
The projection Frostman loss is precisely the profile deficit from the
anchor to the minimum on its depth interval, times the class slack. -/
theorem conditional_profile_ratio_le (m : ℕ → ℝ) (p N n : ℕ)
    {S K Amin : ℝ} (hK : 0 ≤ K) (hn : n ≤ N)
    (hmin : ∀ j, j ≤ N → Amin ≤ m (p+j) - S*((p+j:ℕ):ℝ)) :
    K*(2:ℝ)^(m p-m (p+n)) ≤
      (K*(2:ℝ)^(m p-S*(p:ℝ)-Amin))*(((2:ℝ)^n)⁻¹)^S := by
  have hA := hmin n hn
  have hexp : m p - m (p+n) ≤ (m p-S*(p:ℝ)-Amin) + (-(n:ℝ)*S) := by
    push_cast at hA
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hexp
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)] at hpow
  have he : (2:ℝ)^(-(n:ℝ)*S) = (((2:ℝ)^n)⁻¹)^S := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rw [he] at hpow
  exact (mul_le_mul_of_nonneg_left hpow hK).trans_eq (by ring)

/-- Ready-to-use profile-based conditional Frostman: original class
ratio bounds on the actual anchor supply the finite-scale rescaled law. -/
theorem conditionalLaw_rescaled_of_profile (μ : Measure (Fin d → ℝ))
    (C : FrostmanCube d) (m : ℕ → ℝ) (p N : ℕ) {S K Amin : ℝ}
    (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤)
    (hmin : ∀ j, j ≤ N → Amin ≤ m (p+j) - S*((p+j:ℕ):ℝ))
    (hbudget : ∀ q : List (Fin d → Bool), q.length ≤ N →
      μ (C.descend q).carrier ≤ ENNReal.ofReal (K*(2:ℝ)^(m p - m (p+q.length))) * μ C.carrier) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      (∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        ν (closedBall z r) ≤ ENNReal.ofReal ((7:ℝ)^d *
          (K*(2:ℝ)^(m p-S*(p:ℝ)-Amin)) * (2*r)^S)) := by
  apply C.conditionalLaw_rescaled_euclidean μ N hS (by positivity) hpos hfin
  intro q hq
  exact (hbudget q hq).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
    (conditional_profile_ratio_le m p N q.length hK hq hmin)) _)


/-- The normalized conditional profile directly supplies a probability law
with the actual fixed-support and finite-resolution hypotheses of the
projection theorem. The constant is independent of the anchor scale. -/
theorem conditionalLaw_projection_ready (μ : Measure (Fin d → ℝ))
    (C : FrostmanCube d) (m : ℕ → ℝ) (p N : ℕ) {S K Amin : ℝ}
    (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤)
    (hmin : ∀ j, j ≤ N → Amin ≤ m (p+j) - S*((p+j:ℕ):ℝ))
    (hbudget : ∀ q : List (Fin d → Bool), q.length ≤ N →
      μ (C.descend q).carrier ≤ ENNReal.ofReal (K*(2:ℝ)^(m p - m (p+q.length))) * μ C.carrier) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, ‖x‖ ≤ max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)) ∧
      (∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        ν (closedBall z r) ≤ ENNReal.ofReal (max 1 ((7:ℝ)^d*K*(2:ℝ)^(m p-S*(p:ℝ)-Amin)*(2:ℝ)^S)*r^S)) := by
  let D := K*(2:ℝ)^(m p-S*(p:ℝ)-Amin)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hrat : ∀ q : List (Fin d → Bool), q.length ≤ N →
      μ (C.descend q).carrier ≤ ENNReal.ofReal (D*((2:ℝ)^q.length)⁻¹^S) * μ C.carrier := by
    intro q hq
    exact (hbudget q hq).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
      (conditional_profile_ratio_le m p N q.length hK hq hmin)) _)
  obtain ⟨ν,hν,hsupp,hF⟩ := C.conditionalLaw_rescaled_euclidean_supported μ N hS hD hpos hfin hrat
  refine ⟨ν,hν,hsupp,?_⟩
  intro r hr hru z
  have hrp : 0 ≤ r := (by positivity : 0 ≤ ((2:ℝ)^N)⁻¹).trans hr
  apply (hF r hr hru z).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hrp]
  calc
    _ = ((7:ℝ)^d*K*(2:ℝ)^(m p-S*(p:ℝ)-Amin)*(2:ℝ)^S)*r^S := by dsimp [D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hrp _)

end
end FrostmanCube
end Falconer
