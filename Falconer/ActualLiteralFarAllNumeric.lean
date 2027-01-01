import Falconer.ActualLiteralFarUniformErrCoeff
import Falconer.ActualLiteralFarJetScale

namespace Falconer
noncomputable section

/-- Fix stationary/radial orders first, then absorb all fixed physical
far constants and the exact occupied band count at a single N
threshold. The same lower rate for the actual integer slack pays
the two frequency conditions and the normalization of the original
fourfold measure. -/
theorem actualLiteralFar_uniform_all_numeric (n d : ℕ) (σ₀ err target : ℝ) (hσ : 0<σ₀) :
    ∃ Jstat Jrad : ℕ,
      ∀ (K C Bc T α Ustat c : ℝ) (hK : 0≤K) (hC : 0≤C) (hBc : 0≤Bc) (hT : 0≤T) (hα : 0≤α) (hc : 0<c)
        (Kdeg : ℕ),
      ∃ N₀ : ℕ,∀ N≥N₀,∀ s : ℕ,σ₀*(N:ℝ)≤s→∀ S:ℝ,0≤S→S≤(2:ℝ)^N→
        let R := (2:ℝ)^N
        let E := T*S^(n+3)*((2:ℝ)^(-(s:ℝ)))^(Jstat+1)
        let Ebad := C*Bc*(2:ℝ)^(-((s:ℝ)*Jrad))*α+(15/4)*E*α
        let Cerr := (15/4)*(E*α+(α+E)*E)+Ebad
        (2:ℝ)^(-(s:ℝ))≤c ∧ 4*max 1 Ustat≤(2:ℝ)^(19*s) ∧
        K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤R^σ₀ ∧
        (N:ℝ)+1≤R^σ₀ ∧ 2≤R^σ₀ ∧ Cerr*R^((d:ℝ)+4*err)≤R^(-target) := by
  obtain ⟨Jstat,Jrad,HE⟩ := actualLiteralFar_uniform_error_coeff n d σ₀ err target hσ
  refine ⟨Jstat,Jrad,?_⟩
  intro K C Bc T α Ustat c hK hC hBc hT hα hc Kdeg
  obtain ⟨Nerr,Herr⟩ := HE C Bc T α hC hBc hT hα
  let P := K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)
  have hP : 0≤P := by dsimp [P]; positivity
  let A := max 2 (max c⁻¹ (max (4*max 1 Ustat) P))
  have hA : 0≤A := (by norm_num : (0:ℝ)≤2).trans (le_max_left _ _)
  obtain ⟨Nfix,Hfix⟩ := actualLiteral_dyadic_poly_absorb hA hσ 0
  obtain ⟨Ncount,Hcount⟩ := actualLiteral_dyadic_poly_absorb (by norm_num : (0:ℝ)≤1) hσ 1
  refine ⟨max Nerr (max Nfix Ncount),?_⟩
  intro N hN s hs S hS hSN
  dsimp only
  have hR : ((2:ℝ)^N)^σ₀≤(2:ℝ)^s := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hs])
  have hAN : A≤((2:ℝ)^N)^σ₀ := by
    simpa using Hfix N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hcount : (N:ℝ)+1≤((2:ℝ)^N)^σ₀ := by
    simpa using Hcount N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hTwo : (2:ℝ)≤((2:ℝ)^N)^σ₀ := (le_max_left _ _).trans hAN
  have hInv : c⁻¹≤(2:ℝ)^s := (le_max_left _ _).trans ((le_max_right _ _).trans (hAN.trans hR))
  have hCscalar : (2:ℝ)^(-(s:ℝ))≤c := by
    rw [Real.rpow_neg (by positivity : 0≤(2:ℝ)),Real.rpow_natCast]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc) hInv
  have hU : 4*max 1 Ustat≤(2:ℝ)^(19*s) := by
    refine (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hAN.trans (hR.trans ?_))))
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hPoly : P≤((2:ℝ)^N)^σ₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hAN))
  exact ⟨hCscalar,hU,hPoly,hcount,hTwo,Herr N ((le_max_left _ _).trans hN) s hs S hS hSN⟩
end
end Falconer
