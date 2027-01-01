import Falconer.ActualInverseChartWords
import Falconer.ActualPositiveCapExpansion
import Falconer.ActualInverseRemainder

open Set MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators Nat
namespace Falconer
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem actualDistance_gaussian_polynomial (F : V → ℂ) (j : ℕ)
    {f h : ℝ} (hf : 0 < f) (hh : 0 < h) :
    let n := Module.finrank ℝ V
    let b := stdOrthonormalBasis ℝ V
    let G := realPhaseExp (f*h) 1 * (( (f*h)^(-(n:ℝ)/2) : ℝ) : ℂ)
    realPhaseExp f h * (((Real.pi : ℂ) / (((f/2:ℝ):ℂ)*Complex.I)) ^ ((n:ℝ)/2:ℂ) *
      ∑ s ∈ Finset.range (j+1), ((s ! : ℂ)⁻¹ * (-Complex.I/(2*(f:ℂ)))^s) *
        ∑ σ : Fin s → Fin n, gaussianDirectionWord F (s+s) (repeatedBasisDirections b σ) 0) =
    G * ∑ s ∈ Finset.range (j+1), (((f*h)⁻¹:ℝ):ℂ)^s *
      (actualDistanceFrozenScalar n s h *
        ∑ σ : Fin s → Fin n, gaussianDirectionWord F (s+s) (repeatedBasisDirections b σ) 0) := by
  dsimp only
  let n := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let word : ℕ → ℂ := fun s => (s ! : ℂ)⁻¹ *
    ∑ σ : Fin s → Fin n, gaussianDirectionWord F (s+s) (repeatedBasisDirections b σ) 0
  have H := physical_gaussian_distance_polynomial zero_lt_one hf hh 1 (Or.inl rfl) n (j+1) word
  simp only [one_mul,Complex.ofReal_one, mul_one] at H
  calc
    _ = realPhaseExp f h * (((Real.pi : ℂ) / (((f/2:ℝ):ℂ)*Complex.I)) ^ ((n:ℝ)/2:ℂ) *
        ∑ s ∈ Finset.range (j+1), (-Complex.I/(2*(f:ℂ)))^s * word s) := by
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      unfold word
      ring
    _ = _ := by
      rw [H,mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [show -((n:ℝ)/2+s) = -(n:ℝ)/2 + -(s:ℝ) by ring,
        Real.rpow_add (mul_pos hf hh),Complex.ofReal_mul,Real.rpow_neg (mul_pos hf hh).le,
        Real.rpow_natCast,← inv_pow,Complex.ofReal_pow]
      unfold actualDistanceFrozenScalar word
      ring

theorem actualDistance_gaussian_budget
    (K : Set V) (hK : IsCompact K) (j : ℕ) {H : ℝ} (hH : 0 < H) :
    ∃ C ≥ (0:ℝ), ∀ (F : V → ℂ), ContDiff ℝ ∞ F → tsupport F ⊆ K →
      ∀ {B W : ℝ}, 0 ≤ B → 1 ≤ W →
      (∀ s ≤ 2*(j+1)+(Module.finrank ℝ V+1), ∀ x ∈ K,
        ‖iteratedFDeriv ℝ s F x‖ ≤ B*W^s) →
      ∀ {f h : ℝ}, 0 < f → 0 < h → h ≤ H →
      let n := Module.finrank ℝ V
      let basis := stdOrthonormalBasis ℝ V
      let lam := f*h
      let G := realPhaseExp lam 1 * ((lam^(-(n:ℝ)/2):ℝ):ℂ)
      ‖realPhaseExp f h * (∫ x : V, F x * gaussianWeight (((f/2:ℝ):ℂ)*Complex.I) x) -
        G * ∑ s ∈ Finset.range (j+1), ((lam⁻¹:ℝ):ℂ)^s *
          (actualDistanceFrozenScalar n s h * ∑ σ : Fin s → Fin n, gaussianDirectionWord F (s+s)
            (repeatedBasisDirections basis σ) 0)‖ ≤
        ‖G‖ * C * B * (W^2/lam)^(j+1) * W^(n+2) := by
  let n := Module.finrank ℝ V
  let s : ℝ := (n:ℝ)/2 + (j+1:ℕ)
  let c := (2*Real.pi)^((n:ℝ)/2) * (2*Real.pi^2)^(j+1) *
    ((j ! : ℝ)⁻¹ * morseFourierConstant V K (2*(j+1)) 1)
  have hc : 0 ≤ c := mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (morseFourierConstant_nonneg zero_le_one))
  refine ⟨c*H^s,by positivity,?_⟩
  intro F hF hS B W hB hW hj f h hf hh hhH
  dsimp only
  have hexp := actualNear_gaussian_word_expansion
    (realPhaseExp f h * (∫ x : V, F x * gaussianWeight (((f/2:ℝ):ℂ)*Complex.I) x))
    F h f f hf.ne' rfl hF hK hS j (stdOrthonormalBasis ℝ V) hW hB hj
  dsimp only at hexp
  have he := actualDistance_gaussian_polynomial F j hf hh
  dsimp only at he
  rw [← he]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hexp ⊢
  refine hexp.trans ?_
  rw [norm_mul,norm_realPhaseExp,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (mul_pos hf hh).le _)]
  have hfac := physical_gaussian_remainder_factor hf 1 (Or.inl rfl)
    ((n:ℝ)/2) (j+1) ((j ! : ℝ)⁻¹ *
       (morseFourierConstant V K (2*(j+1)) B * W^(2*(j+1)+(n+1))))
  simp only [one_mul] at hfac
  rw [show (Real.pi / |f/2|)^((n:ℝ)/2) * ((Real.pi^2/|f/2|)^(j+1)/(j ! : ℝ)) *
    (morseFourierConstant V K (2*(j+1)) B * W^(2*(j+1)+(n+1))) =
      (Real.pi / |f/2|)^((n:ℝ)/2) * (Real.pi^2/|f/2|)^(j+1) *
       ((j ! : ℝ)⁻¹ * (morseFourierConstant V K (2*(j+1)) B * W^(2*(j+1)+(n+1)))) by ring,
    hfac,show morseFourierConstant V K (2*(j+1)) B =
      morseFourierConstant V K (2*(j+1)) 1 * B by
        simpa only [one_mul] using positiveCap_morseConstant_mul K (2*(j+1)) 1 B]
  have hfct : 0 < f*h := mul_pos hf hh
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hscale := physical_remainder_scale hh hf hhH hs (mul_nonneg hc hB)
    (show 0 ≤ W^(2*(j+1)+(n+1)) by positivity)
  change _ ≤ _
  calc
    _ = c*B*f^(-s)*W^(2*(j+1)+(n+1)) := by dsimp [c,s]; ring
    _ ≤ (c*B*H^s)*(f*h)^(-s)*W^(2*(j+1)+(n+1)) := hscale
    _ ≤ (c*B*H^s)*(f*h)^(-s)*W^(2*(j+1)+(n+2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_right₀ hW (by omega)
      · positivity
    _ = _ := by
      dsimp [s]
      rw [neg_add,Real.rpow_add hfct]
      rw [show -(n:ℝ)/2 = -((n:ℝ)/2) by ring]
      rw [Real.rpow_neg hfct.le, Real.rpow_neg hfct.le, Real.rpow_natCast]
      simp only [div_pow,pow_add,pow_mul,inv_pow,div_eq_mul_inv]
      ring
theorem repeatedBasisDirections_unit {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {j : ℕ} (σ : Fin j → ι)
    (i : Fin (j+j)) : ‖repeatedBasisDirections b σ i‖ = 1 := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp [repeatedBasisDirections,b.norm_eq_one]
  · intro k
    simpa only [repeatedBasisDirections, Fin.append_right] using b.norm_eq_one (σ k)

theorem actualDistance_gaussian_trace_norm {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (F : V → ℂ) (hF : ContDiff ℝ ∞ F)
    (j : ℕ) (x : V) :
    ‖∑ σ : Fin j → ι, gaussianDirectionWord F (j+j) (repeatedBasisDirections b σ) x‖ ≤
      ((Fintype.card ι:ℝ)^j) * ‖iteratedFDeriv ℝ (j+j) F x‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Fin j → ι, ‖iteratedFDeriv ℝ (j+j) F x‖ := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [gaussianDirectionWord_eq_jet hF]
      simpa only [repeatedBasisDirections_unit, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ (j+j) F x).le_opNorm (repeatedBasisDirections b σ)
    _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul]


/-- A coefficient bound before summing the inverse-series antidiagonals. -/
theorem actualDistance_gaussian_coefficient_norm (F : V → ℂ) (hF : ContDiff ℝ ∞ F)
    (j : ℕ) {h H : ℝ} (hh : 0 < h) (hH : h ≤ H) :
    let n := Module.finrank ℝ V
    let b := stdOrthonormalBasis ℝ V
    let C := H^((n:ℝ)/2+j) *
      ‖((Real.pi : ℂ) / (((1/2:ℝ):ℂ)*Complex.I)) ^ ((n:ℝ)/2:ℂ) *
        (((j ! : ℂ)⁻¹)*(-Complex.I/2)^j)‖ * (n:ℝ)^j
    ‖actualDistanceFrozenScalar n j h *
       ∑ σ : Fin j → Fin n, gaussianDirectionWord F (j+j)
        (repeatedBasisDirections b σ) 0‖ ≤ C * ‖iteratedFDeriv ℝ (j+j) F 0‖ := by
  dsimp only
  rw [actualDistanceFrozenScalar,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hh.le _)]
  have ht := actualDistance_gaussian_trace_norm (stdOrthonormalBasis ℝ V) F hF j 0
  simp only [Fintype.card_fin] at ht
  have hHp : 0 < H := hh.trans_le hH
  have hscale : h^((Module.finrank ℝ V:ℝ)/2+j) ≤ H^((Module.finrank ℝ V:ℝ)/2+j) :=
    Real.rpow_le_rpow hh.le hH (by positivity)
  calc
    _ ≤ (H^((Module.finrank ℝ V:ℝ)/2+j) *
      ‖((Real.pi : ℂ) / (((1/2:ℝ):ℂ)*Complex.I)) ^ ((Module.finrank ℝ V:ℝ)/2:ℂ) *
        (((j ! : ℂ)⁻¹)*(-Complex.I/2)^j)‖) *
      ((Module.finrank ℝ V:ℝ)^j * ‖iteratedFDeriv ℝ (j+j) F 0‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)) ht
          (norm_nonneg _) (by positivity)
    _ = _ := by ring


theorem actualDistance_gaussian_uniform_coefficient (J : ℕ) {H : ℝ} (hH : 0 < H) :
    ∃ D ≥ (0:ℝ), ∀ (F : V → ℂ), ContDiff ℝ ∞ F →
      ∀ {B W : ℝ}, 0 ≤ B → 1 ≤ W →
      ∀ j < J, ‖iteratedFDeriv ℝ (j+j) F 0‖ ≤ B*W^(j+j) →
      ∀ {h : ℝ}, 0 < h → h ≤ H →
      let n := Module.finrank ℝ V
      let b := stdOrthonormalBasis ℝ V
      ‖actualDistanceFrozenScalar n j h *
        ∑ σ : Fin j → Fin n, gaussianDirectionWord F (j+j)
          (repeatedBasisDirections b σ) 0‖ ≤ D*B*W^(2*j) := by
  let n := Module.finrank ℝ V
  let C := fun j : ℕ => H^((n:ℝ)/2+j) *
    ‖((Real.pi : ℂ) / (((1/2:ℝ):ℂ)*Complex.I)) ^ ((n:ℝ)/2:ℂ) *
      (((j ! : ℂ)⁻¹)*(-Complex.I/2)^j)‖ * (n:ℝ)^j
  have hc : ∀ j, 0 ≤ C j := by intro j; dsimp [C]; positivity
  refine ⟨∑ j ∈ Finset.range J, C j, Finset.sum_nonneg (fun j _ => hc j),?_⟩
  intro F hF B W hB hW j hj hjets h hh hhH
  dsimp only
  have h := actualDistance_gaussian_coefficient_norm F hF j hh hhH
  dsimp only at h
  have hjle : C j ≤ ∑ k ∈ Finset.range J, C k :=
    Finset.single_le_sum (fun k _ => hc k) (Finset.mem_range.mpr hj)
  calc
    _ ≤ C j * ‖iteratedFDeriv ℝ (j+j) F 0‖ := h
    _ ≤ (∑ k ∈ Finset.range J, C k) * (B*W^(j+j)) :=
      mul_le_mul hjle hjets (norm_nonneg _) (Finset.sum_nonneg (fun k _ => hc k))
    _ = _ := by rw [two_mul]; ring


end
end Falconer
