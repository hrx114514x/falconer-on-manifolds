import Falconer.RadialMiddleNumeric

namespace Falconer
noncomputable section

/-- Widening past the upper normalized radius 1 is harmless: use
the probability-law mass bound instead of querying a cap theorem
outside its radius domain. -/
theorem radialMiddle_numeric_wide_cap_mass {j k N : ℕ} {W q h η ε β r : ℝ}
    (hN : 0<N) (hk : k≤N) (hW : 1≤W) (hq : 0≤q) (hh : 0≤h) (hη : 0≤η)
    (hgap : h ≤ ((k-j:ℕ):ℝ)/N)
    (hc : W^q ≤ (radialMiddleR N)^(η*h/4)) (he : ε+β ≤ η*h/4)
    (he0 : 0≤ε+β) (hr : radialMiddleDelta j k ≤ r) (hwide : 1≤W*r) :
    1 ≤ (radialMiddleDelta j k)^(-η)*r^q := by
  have hR : 1≤radialMiddleR N := one_le_pow₀ (by norm_num)
  have h := radialMiddle_numeric_angular_radius hN hk hW hq hh hη hgap hc he hr
  exact (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR he0)
     (Real.one_le_rpow hwide hq)).trans h.2

end
end Falconer
