import Falconer.ActualLiteralFarErrNumeric
import Falconer.ActualLiteralNamedPolyAbsorb

namespace Falconer
noncomputable section

/-- Stationary and unbalanced radial orders are chosen before any
large-scale N or local state. The finite frame constants may be
chosen after those orders; they are absorbed by one subsequent
threshold in N. This gives the full far error coefficient after
the actual model normalization, with arbitrarily prescribed decay. -/
theorem actualLiteralFar_uniform_error_coeff (n d : ℕ) (σ err target : ℝ)
    (hσ : 0<σ) :
    ∃ Jstat Jrad : ℕ, ∀ (C Bc T α : ℝ), 0≤C→0≤Bc→0≤T→0≤α→
      ∃ N₀ : ℕ, ∀ N≥N₀, ∀ s : ℕ, σ*(N:ℝ)≤s →
        ∀ S:ℝ, 0≤S→S≤(2:ℝ)^N →
        let E := T*S^(n+3)*((2:ℝ)^(-(s:ℝ)))^(Jstat+1)
        let Ebad := C*Bc*(2:ℝ)^(-((s:ℝ)*Jrad))*α+(15/4)*E*α
        let Cerr := (15/4)*(E*α+(α+E)*E)+Ebad
        Cerr*((2:ℝ)^N)^((d:ℝ)+4*err)≤((2:ℝ)^N)^(-target) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((d:ℝ)+4*err+target+1)
  obtain ⟨Js,Hs⟩ := actualFar_uniform_remainder_order n M hσ
  obtain ⟨Jr,hJr⟩ := exists_nat_gt ((M:ℝ)/σ)
  refine ⟨Js,Jr,?_⟩
  intro C Bc T α hC hBc hT hα
  let A := (15/4)*(3*T*α+T^2)+C*Bc*α
  have hA : 0≤A := by dsimp [A]; positivity
  obtain ⟨N₀,hN₀⟩ := actualLiteral_dyadic_poly_absorb hA (by norm_num : (0:ℝ)<1) 0
  refine ⟨N₀,?_⟩
  intro N hN s hs S hS hS'
  dsimp only
  let R := (2:ℝ)^N
  let q := (2:ℝ)^(-(s:ℝ))
  let X := (2:ℝ)^(-((M:ℝ)*N))
  let E := T*S^(n+3)*q^(Js+1)
  let Ebad := C*Bc*(2:ℝ)^(-((s:ℝ)*Jr))*α+(15/4)*E*α
  have hX : 0≤X := by dsimp [X]; positivity
  have hX₁ : X≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hR : 0<R := by dsimp [R]; positivity
  have hR₁ : 1≤R := one_le_pow₀ (by norm_num)
  have hRX : X=R^(-(M:ℝ)) := by
    dsimp [X,R]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1; ring
  have hE : E≤T*X := by
    dsimp [E]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Hs N s hs S q hS hS' (by dsimp [q]; positivity) le_rfl) hT
  have hE₀ : 0≤E := by dsimp [E,q]; positivity
  have hE₂ : E^2≤T^2*X := by
    calc
      _ ≤ (T*X)^2 := pow_le_pow_left₀ hE₀ hE 2
      _ = T^2*(X*X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hX hX₁) (by positivity)
  have hrad : (2:ℝ)^(-((s:ℝ)*Jr))≤X := by
    have hJ := (div_lt_iff₀ hσ).mp hJr
    have h := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg Jr))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_right hJ.le (Nat.cast_nonneg N)])
  have hb : Ebad≤C*Bc*X*α+(15/4)*(T*X)*α := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad (mul_nonneg hC hBc)) hα
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) hα
  have htotal : (15/4)*(E*α+(α+E)*E)+Ebad≤A*X := by
    calc
      _ = (15/4)*(2*E*α+E^2)+Ebad := by ring
      _ ≤ (15/4)*(2*(T*X)*α+T^2*X)+(C*Bc*X*α+(15/4)*(T*X)*α) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) hα) hE₂) (by norm_num)) hb
      _ = _ := by dsimp [A]; ring
  have hAN : A≤R := by simpa [R] using hN₀ N hN
  calc
    _ ≤ A*X*R^((d:ℝ)+4*err) := mul_le_mul_of_nonneg_right htotal (by positivity)
    _ ≤ R*X*R^((d:ℝ)+4*err) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAN hX) (by positivity)
    _ = R^(1-(M:ℝ)+((d:ℝ)+4*err)) := by
      have hh : R*R^(-(M:ℝ))=R^(1-(M:ℝ)) := by
        calc
          _ = R^(1:ℝ)*R^(-(M:ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hR]; ring_nf
      rw [hRX,hh,←Real.rpow_add hR]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)

end
end Falconer
