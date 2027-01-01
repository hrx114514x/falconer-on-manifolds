import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Fixed loss absorption for middle contact at the actual normalized
parent scale. R=2^N, δ=2^(-(k-j)), with positive relative depth gap.
All exponents and constants are fixed before N. -/
open Filter
namespace Falconer
noncomputable section

def radialMiddleDelta (j k : ℕ) : ℝ := (2:ℝ)^(-((k-j:ℕ):ℝ))
def radialMiddleR (N : ℕ) : ℝ := (2:ℝ)^N

theorem radialMiddle_numeric_delta {j k N : ℕ} (hk : k≤N) :
    0 < radialMiddleDelta j k ∧ radialMiddleDelta j k ≤ 1 ∧
      (radialMiddleR N)⁻¹ ≤ radialMiddleDelta j k := by
  unfold radialMiddleDelta radialMiddleR
  refine ⟨by positivity,?_,?_⟩
  · rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
  · rw [←Real.rpow_natCast (2:ℝ) N,←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : ((k-j:ℕ):ℝ) ≤ N := by exact_mod_cast (Nat.sub_le k j).trans hk
    linarith

theorem radialMiddle_numeric_delta_power {j k N : ℕ} (hN : 0<N) (η : ℝ) :
    (radialMiddleDelta j k)^(-η) =
      (radialMiddleR N)^(η*((k-j:ℕ):ℝ)/N) := by
  unfold radialMiddleDelta radialMiddleR
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_natCast (2:ℝ) N,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

theorem radialMiddle_numeric_delta_ge_loss {j k N : ℕ} (hN : 0<N)
    {h η : ℝ} (hη : 0≤η) (hgap : h ≤ ((k-j:ℕ):ℝ)/N) :
    (radialMiddleR N)^(η*h) ≤ (radialMiddleDelta j k)^(-η) := by
  rw [radialMiddle_numeric_delta_power hN]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact one_le_pow₀ (by norm_num)
  · have hh := mul_le_mul_of_nonneg_left hgap hη
    convert hh using 1 <;> ring

theorem radialMiddle_numeric_choose {h η : ℝ} (hh : 0<h) (hη : 0<η) :
    ∃ lam ε β : ℝ, 0<lam ∧ 0<ε ∧ 0<β ∧
      11*lam ≤ η*h/4 ∧ ε+β ≤ η*h/4 := by
  refine ⟨η*h/44,η*h/8,η*h/8,by positivity,by positivity,by positivity,?_,?_⟩ <;> ring_nf <;> linarith

theorem radialMiddle_numeric_eventual_fixed {C t h η : ℝ}
    (hC : 0≤C) (ht : 0≤t) (hh : 0<h) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, 0<N ∧
      C ≤ (radialMiddleR N)^(η*h/4) ∧ t/(N:ℝ) ≤ η*h/4 := by
  have ha : 0<η*h/4 := by positivity
  have hbase : 1 < (2:ℝ)^(η*h/4) := Real.one_lt_rpow (by norm_num) ha
  have hpow : ∀ᶠ N : ℕ in atTop, C ≤ ((2:ℝ)^(η*h/4))^N :=
    (tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_ge_atTop C
  obtain ⟨K,hK⟩ := exists_nat_gt (t/(η*h/4))
  filter_upwards [eventually_gt_atTop (0:ℕ), hpow,eventually_ge_atTop K] with N hN hpowN hKN
  refine ⟨hN,?_,?_⟩
  · unfold radialMiddleR
    rw [←Real.rpow_natCast (2:ℝ) N, ←Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    exact hpowN
  · have hcast : (K:ℝ) ≤ N := by exact_mod_cast hKN
    have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
    apply (div_le_iff₀ hN0).mpr
    exact ((div_lt_iff₀ ha).mp (hK.trans_le hcast)).le.trans_eq (by ring)

theorem radialMiddle_numeric_point_loss {j k N : ℕ}
    (hN : 0<N) {C t h η lam : ℝ} (hC : 0≤C) (hη : 0≤η)
    (hh : 0≤h) (hgap : h ≤ ((k-j:ℕ):ℝ)/N)
    (hc : C ≤ (radialMiddleR N)^(η*h/4))
    (ht : t/(N:ℝ) ≤ η*h/4) (hlam : 11*lam ≤ η*h/4) :
    C*(radialMiddleR N)^(t/N+11*lam) ≤ (radialMiddleDelta j k)^(-η) := by
  have hR0 : 0<radialMiddleR N := by unfold radialMiddleR; positivity
  have hR : 1≤radialMiddleR N := one_le_pow₀ (by norm_num)
  have he : η*h/4+(t/N+11*lam) ≤ η*h := by linarith [mul_nonneg hη hh]
  calc
    _ ≤ (radialMiddleR N)^(η*h/4)*(radialMiddleR N)^(t/N+11*lam) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (radialMiddleR N)^(η*h/4+(t/N+11*lam)) := by rw [←Real.rpow_add hR0]
    _ ≤ (radialMiddleR N)^(η*h) := Real.rpow_le_rpow_of_exponent_le hR he
    _ ≤ _ := radialMiddle_numeric_delta_ge_loss hN hη hgap

theorem radialMiddle_numeric_angular_loss {j k N : ℕ}
    (hN : 0<N) {C h η ε β : ℝ} (hh : 0≤h) (hη : 0≤η)
    (hgap : h ≤ ((k-j:ℕ):ℝ)/N)
    (hc : C ≤ (radialMiddleR N)^(η*h/4))
    (he : ε+β ≤ η*h/4) :
    C*(radialMiddleR N)^(ε+β) ≤ (radialMiddleDelta j k)^(-η) := by
  have hR0 : 0<radialMiddleR N := by unfold radialMiddleR; positivity
  have hR : 1≤radialMiddleR N := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (radialMiddleR N)^(η*h/4)*(radialMiddleR N)^(ε+β) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (radialMiddleR N)^(η*h/4+(ε+β)) := by rw [←Real.rpow_add hR0]
    _ ≤ (radialMiddleR N)^(η*h) := Real.rpow_le_rpow_of_exponent_le hR (by linarith [mul_nonneg hη hh])
    _ ≤ _ := radialMiddle_numeric_delta_ge_loss hN hη hgap

/-- The parent estimate applies at radius max(1,D)*r when r≥δ.
The coefficient packages exactly the 7^d, dyadic 2^t, and fixed
coordinate dilation, without any extra depth loss. -/
theorem radialMiddle_numeric_point_radius {d j k N : ℕ} {D t t' h η lam r : ℝ}
    (hN : 0<N) (hk : k≤N) (hD : 0<D) (ht : 0≤t) (ht' : t'≤t)
    (hh : 0≤h) (hη : 0≤η) (hgap : h ≤ ((k-j:ℕ):ℝ)/N)
    (hc : (7:ℝ)^d*2^t*(max 1 D/D)^t ≤ (radialMiddleR N)^(η*h/4))
    (hsmall : t/(N:ℝ) ≤ η*h/4) (hlam : 11*lam ≤ η*h/4)
    (hr : radialMiddleDelta j k ≤ r) (hr1 : r≤1) :
    D*radialMiddleDelta j k ≤ max 1 D*r ∧
    (7:ℝ)^d*(radialMiddleR N)^(t/N+11*lam)*2^t*((max 1 D*r)/D)^t ≤
      (radialMiddleDelta j k)^(-η)*r^t' := by
  have hδ := radialMiddle_numeric_delta (j:=j) hk
  have hr0 : 0<r := hδ.1.trans_le hr
  have hmax : 0 < max (1:ℝ) D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨mul_le_mul (le_max_right _ _) hr hδ.1.le hmax.le,?_⟩
  have hpay := radialMiddle_numeric_point_loss hN (C := (7:ℝ)^d*2^t*(max 1 D/D)^t)
    (by positivity) hη hh hgap hc hsmall hlam
  calc
    _ = ((7:ℝ)^d*2^t*(max 1 D/D)^t)*(radialMiddleR N)^(t/N+11*lam)*r^t := by
      rw [show max (1:ℝ) D*r/D = (max 1 D/D)*r by ring,Real.mul_rpow (by positivity) hr0.le]
      ring
    _ ≤ (radialMiddleDelta j k)^(-η)*r^t := mul_le_mul_of_nonneg_right hpay (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ht') (Real.rpow_nonneg hδ.1.le _)

/-- Widening angular caps by a fixed W≥1 costs W^q only, already
absorbed into the same δ loss. This is the normalized bad law exponent
ε+β, not a second restriction or resampling of the original fibre. -/
theorem radialMiddle_numeric_angular_radius {j k N : ℕ} {W q h η ε β r : ℝ}
    (hN : 0<N) (hk : k≤N) (hW : 1≤W) (hq : 0≤q) (hh : 0≤h) (hη : 0≤η)
    (hgap : h ≤ ((k-j:ℕ):ℝ)/N)
    (hc : W^q ≤ (radialMiddleR N)^(η*h/4)) (he : ε+β ≤ η*h/4)
    (hr : radialMiddleDelta j k ≤ r) :
    radialMiddleDelta j k ≤ W*r ∧
    (radialMiddleR N)^(ε+β)*(W*r)^q ≤ (radialMiddleDelta j k)^(-η)*r^q := by
  have hδ := radialMiddle_numeric_delta (j:=j) hk
  have hr0 := hδ.1.trans_le hr
  have hW0 : 0≤W := by linarith
  refine ⟨hr.trans (by nlinarith),?_⟩
  have hpay := radialMiddle_numeric_angular_loss hN hh hη hgap hc he
  rw [Real.mul_rpow hW0 hr0.le,←mul_assoc,mul_comm ((radialMiddleR N)^(ε+β)) (W^q)]
  exact mul_le_mul_of_nonneg_right hpay (by positivity)

/-- A single cutoff N₀ absorbs both fixed widening constants and t/N;
lam, ε and β are selected before that cutoff and before j,k. -/
theorem radialMiddle_numeric_simultaneous {d : ℕ} {D W t t' q h η : ℝ}
    (hD : 0<D) (hW : 1≤W) (ht : 0≤t) (ht' : t'≤t) (hq : 0≤q)
    (hh : 0<h) (hη : 0<η) :
    ∃ lam ε β : ℝ, 0<lam ∧ 0<ε ∧ 0<β ∧
      ∀ᶠ N : ℕ in atTop, 0<N ∧ ∀ j k : ℕ, k≤N →
      h ≤ ((k-j:ℕ):ℝ)/N → ∀ r : ℝ, radialMiddleDelta j k ≤ r → r≤1 →
      D*radialMiddleDelta j k ≤ max 1 D*r ∧
      (7:ℝ)^d*(radialMiddleR N)^(t/N+11*lam)*2^t*((max 1 D*r)/D)^t ≤
        (radialMiddleDelta j k)^(-η)*r^t' ∧
      radialMiddleDelta j k ≤ W*r ∧
      (radialMiddleR N)^(ε+β)*(W*r)^q ≤ (radialMiddleDelta j k)^(-η)*r^q := by
  obtain ⟨lam,ε,β,hlam,hε,hβ,hL,hE⟩ := radialMiddle_numeric_choose hh hη
  let C := max ((7:ℝ)^d*2^t*(max 1 D/D)^t) (W^q)
  have hC : 0≤C := (by positivity : 0≤(7:ℝ)^d*2^t*(max 1 D/D)^t).trans (le_max_left _ _)
  refine ⟨lam,ε,β,hlam,hε,hβ,?_⟩
  filter_upwards [radialMiddle_numeric_eventual_fixed hC ht hh hη] with N hN
  refine ⟨hN.1,?_⟩
  intro j k hk hgap r hr hr1
  have hP := radialMiddle_numeric_point_radius hN.1 hk hD ht ht' hh.le hη.le hgap
    ((le_max_left _ _).trans hN.2.1) hN.2.2 hL hr hr1
  have hA := radialMiddle_numeric_angular_radius hN.1 hk hW hq hh.le hη.le hgap
    ((le_max_right _ _).trans hN.2.1) hE hr
  exact ⟨hP.1,hP.2,hA.1,hA.2⟩

end
end Falconer
