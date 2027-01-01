import Mathlib

namespace Falconer
noncomputable section

/-- A powered original-label Frostman inequality yields the usual
counting form with positive exponent, retaining the exact constant. -/
theorem ren_powered_frostman {a b K r β : ℝ} {n : ℕ}
    (ha : 0≤a) (hb : 0≤b) (hK : 0≤K) (hr : 0<r)
    (hn : 0<n) (h : a^n≤K*b^n*r^β) :
    a≤K^(1/(n:ℝ))*b*r^(β/(n:ℝ)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hh := Real.rpow_le_rpow (pow_nonneg ha _) h (one_div_nonneg.mpr hn'.le)
  rw [←Real.rpow_natCast a n,←Real.rpow_mul ha,show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one] at hh
  rw [Real.mul_rpow (mul_nonneg hK (pow_nonneg hb _)) (Real.rpow_nonneg hr.le _),
    Real.mul_rpow hK (pow_nonneg hb _),←Real.rpow_natCast b n,←Real.rpow_mul hb,
    show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one,←Real.rpow_mul hr.le,
    show β*(1/(n:ℝ))=β/(n:ℝ) by ring] at hh
  exact hh

end
end Falconer
