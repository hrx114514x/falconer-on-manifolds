import Falconer.RadialMiddleParentLaw
import Falconer.RadialAllScale

/-! Pass the true dyadic conditional class estimate to every normalized
middle radius. All geometric coordinate constants stay fixed. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

theorem radialMiddle_dyadic_allRadius
    (α : Measure E) (hα : α univ ≤ 1) (n : ℕ) {D F t : ℝ}
    (hD : 0<D) (hF : 1≤F) (ht : 0≤t)
    (hdyad : ∀ l≤n, ∀ w : E,
      α (closedBall w (D*(2:ℝ)^(-(l:ℝ)))) ≤ ENNReal.ofReal (F*((2:ℝ)^(-(l:ℝ)))^t))
    (w : E) {r : ℝ} (hr : D*(2:ℝ)^(-(n:ℝ)) ≤ r) :
    α (closedBall w r) ≤ ENNReal.ofReal (F*2^t*(r/D)^t) := by
  have hr0 : 0<r := (by positivity : 0<D*(2:ℝ)^(-(n:ℝ))).trans_le hr
  have hF0 : 0≤F := by linarith
  by_cases hlarge : D≤r
  · apply ((measure_mono (subset_univ _)).trans hα).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hd : 1≤r/D := (one_le_div hD).mpr hlarge
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hF (Real.one_le_rpow (by norm_num) ht))
      (Real.one_le_rpow hd ht)
  · have hlo : (2:ℝ)^(-(n:ℝ)) ≤ r/D := (le_div_iff₀ hD).mpr (by linarith)
    have hhi : r/D ≤ (2:ℝ)^(-(0:ℕ):ℝ) := by simp; exact (div_le_one hD).mpr (le_of_not_ge hlarge)
    obtain ⟨l,hl,hl1,hl2⟩ := radial_find_enlarged_depth (Nat.zero_le n) hlo hhi
    have hrr : r≤D*(2:ℝ)^(-(l:ℝ)) := by
      have h := (div_le_iff₀ hD).mp hl1
      linarith
    apply ((measure_mono (closedBall_subset_closedBall hrr)).trans
      (hdyad l (Finset.mem_Icc.mp hl).2 w)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ F*(2*(r/D))^t := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hl2 ht) hF0
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),mul_assoc]

end

namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

theorem radialMiddleScale_parent_allRadius
    (C : FrostmanCube d) (coord : H ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0<lam) (N M : ℕ) (hN : 0<N) (hM : 0<M)
    (hgap : (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam)
    (ref : List (Fin d → Bool))
    (href : ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (ht : 0≤t) (j k : ℕ)
    (hv : C.radialFixedContactValid μ lam N ref s t q err j k)
    (parent : List (Fin d → Bool)) (hparent : parent.length = j)
    (x : Fin d → ℝ) (hxQ : x ∈ (C.descend parent).carrier)
    (hx : x ∈ C.radialFixedLabelClass μ lam N M ref)
    (hgood : x ∉ C.radialFixedLabelDensityBad μ lam N M)
    (v : H) (r : ℝ)
    (hr : (C.side/max 1 ‖coord.toContinuousLinearMap‖)*(2:ℝ)^(-((k-j:ℕ):ℝ)) ≤ r) :
    let α := Measure.map (C.radialMiddleScale coord parent j)
      (radialActualParentLaw μ (C.radialFixedLabelClass μ lam N M ref) (C.descend parent).carrier)
    α (closedBall v r) ≤ ENNReal.ofReal
      ((7:ℝ)^d * ((2:ℝ)^N)^(t/N+11*lam) * 2^t *
        (r/(C.side/max 1 ‖coord.toContinuousLinearMap‖))^t) := by
  let ρ := radialActualParentLaw μ (C.radialFixedLabelClass μ lam N M ref) (C.descend parent).carrier
  let α := Measure.map (C.radialMiddleScale coord parent j) ρ
  let D := C.side/max 1 ‖coord.toContinuousLinearMap‖
  let F := (7:ℝ)^d*((2:ℝ)^N)^(t/N+11*lam)
  have hnorm : 0 < max 1 ‖coord.toContinuousLinearMap‖ := zero_lt_one.trans_le (le_max_left _ _)
  have hD : 0<D := div_pos C.pos hnorm
  have hrho : ρ univ ≤ 1 := by
    by_cases hzero : (μ.restrict (C.radialFixedLabelClass μ lam N M ref)) (C.descend parent).carrier=0
    · simp [ρ,radialActualParentLaw,hzero]
    · haveI : IsProbabilityMeasure ρ := radialActualParentLaw_prob μ _ _ hzero
      simp
  have hα : α univ ≤ 1 := by rw [show α = Measure.map (C.radialMiddleScale coord parent j) ρ from rfl,
      Measure.map_apply (C.radialMiddleScale_measurable coord parent j) MeasurableSet.univ,preimage_univ]; exact hrho
  have hR : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hF : 1≤F := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_rpow hR (by positivity))
  change α (closedBall v r) ≤ ENNReal.ofReal (F*2^t*(r/D)^t)
  apply radialMiddle_dyadic_allRadius α hα (k-j) hD hF ht _ v hr
  intro l hl w
  have hju : j≤j+l := by omega
  have huN : j+l≤N := by
    have := hv.1
    have := hv.2.1
    omega
  have hrad : max 1 ‖coord.toContinuousLinearMap‖*(D*(2:ℝ)^(-(l:ℝ))) ≤
      C.side/(2:ℝ)^(j+l-j) := by
    rw [Nat.add_sub_cancel_left,Real.rpow_neg (by norm_num),Real.rpow_natCast]
    dsimp [D]
    have he : max 1 ‖coord.toContinuousLinearMap‖ * (C.side / max 1 ‖coord.toContinuousLinearMap‖) = C.side := by
      rw [mul_comm,div_mul_cancel₀ _ hnorm.ne']
    rw [← mul_assoc,he,div_eq_mul_inv]
  have hh := C.radialMiddleScale_parent_law_bound coord μ hroot hlam N M hN hM hgap ref href
    s t q err j k hv parent hparent x hxQ hx hgood (j+l) hju huN w _ hrad
  dsimp only at hh
  refine hh.trans_eq ?_
  have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcast : ((j+l:ℕ):ℝ)/N-(j:ℝ)/N = (l:ℝ)/N := by push_cast; ring
  have hp : ((2:ℝ)^N)^(-t*((l:ℝ)/N)) = ((2:ℝ)^(-(l:ℝ)))^t := by
    rw [← Real.rpow_natCast (2:ℝ) N,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    field_simp
    ring
  rw [hcast,show -t*((l:ℝ)/N)+t/N+11*lam = -t*((l:ℝ)/N)+(t/N+11*lam) by ring,
    Real.rpow_add (by positivity : 0<(2:ℝ)^N),hp]
  dsimp [F]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

end
end FrostmanCube
end Falconer
