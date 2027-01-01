import Falconer.ActualNamedDescentExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped Topology
namespace Falconer
noncomputable section

/-- For any independent positive loss η, every fixed polynomial
in original depth N is absorbed by the actual global dyadic base.
This covers low-shell counts, branch-choice factor two and fixed
chart constants without spending a fixed σ at every low step. -/
theorem actualLiteral_dyadic_poly_absorb {C η : ℝ} (hC : 0≤C) (hη : 0<η) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀, C*((N:ℝ)+1)^k≤((2:ℝ)^N)^η := by
  have hB : 0<η*Real.log 2 := mul_pos hη (Real.log_pos (by norm_num))
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_exp_mul_div_rpow_atTop (k:ℝ) (η*Real.log 2) hB).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C*(2:ℝ)^k))
  refine ⟨max 1 N₀,?_⟩
  intro N hN
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have h := hN₀ N (by omega)
  change C*(2:ℝ)^k≤Real.exp ((η*Real.log 2)*(N:ℝ))/(N:ℝ)^(k:ℝ) at h
  rw [Real.rpow_natCast] at h
  have H := (le_div_iff₀ (pow_pos hp _)).mp h
  calc
    _ ≤ C*(2*(N:ℝ))^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
    _ = C*(2:ℝ)^k*(N:ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := H.trans_eq (by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      congr 1
      ring)

theorem actualLiteral_low_coefficient_absorb
    (Cstar dmin dmax Cf η : ℝ) (n : ℕ) (hCstar : 0≤Cstar)
    (hdmin : 0<dmin) (hdmax : 0<dmax) (hCf : 0≤Cf) (hη : 0<η) :
    ∃ N₀ : ℕ, ∀ N≥N₀, ∀ a v : ℕ, v≤N →
      (2*Cf/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2))*
        ((dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ)))≤((2:ℝ)^N)^η := by
  let Cpar := 2*Cf/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)
  let C := Cpar*(dmin^(-(n:ℝ)/2))^2*(1+Cstar)
  have hCpar : 0≤Cpar := by dsimp [Cpar]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  obtain ⟨N₀,H⟩ := actualLiteral_dyadic_poly_absorb hC hη 1
  refine ⟨N₀,?_⟩
  intro N hN a v hv
  have hcount : ((v-a:ℕ):ℝ)≤N := by exact_mod_cast (show v-a≤N by omega)
  have hinner : 1+Cstar*((v-a:ℕ):ℝ)≤(1+Cstar)*((N:ℝ)+1) := by nlinarith
  calc
    _ = Cpar*(dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ)) := by rw [mul_assoc]
    _ ≤ Cpar*(dmin^(-(n:ℝ)/2))^2*((1+Cstar)*((N:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = C*((N:ℝ)+1)^1 := by simp [C,pow_one,mul_assoc]
    _ ≤ _ := H N hN

end
end Falconer
