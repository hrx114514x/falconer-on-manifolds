import Falconer.ActualNearDistancePolynomial

open Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff Nat
namespace Falconer
noncomputable section
variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gaussian_paired_word_bound {F : V → ℂ} (hF : ContDiff ℝ ∞ F)
    (k : ℕ) (σ : Fin k → Fin (Module.finrank ℝ V)) :
    ‖gaussianDirectionWord F (k+k) (repeatedBasisDirections (stdOrthonormalBasis ℝ V) σ) 0‖ ≤
    ‖iteratedFDeriv ℝ (k+k) F 0‖ := by
  rw [gaussianDirectionWord_eq_jet hF]
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans_eq
  have h (i : Fin (k+k)) : ‖repeatedBasisDirections (stdOrthonormalBasis ℝ V) σ i‖ = 1 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [repeatedBasisDirections, OrthonormalBasis.norm_eq_one]
    · rw [repeatedBasisDirections, Fin.append_right]
      exact OrthonormalBasis.norm_eq_one _ _
  simp [h]

/-- Exact physical coefficient of either genuine stationary cap has
its own order (2k) derivative budget, not the order of the remainder. -/
theorem actualNearDistanceCoefficient_bound
    (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (ρ : ℝ) (A : P × V → ℝ) (K : Set P)
    (k : ℕ) (s : ℝ) (H : ℝ) (hH : 0 < H) :
    ∃ C ≥ (0:ℝ), ∀ p a h S B, 0 < h → h ≤ H → 1 ≤ S → 0 ≤ B →
      (p ∈ K → ContDiff ℝ ∞ (actualNearWeightedFiber e T m b ρ A p a s) ∧
        ‖iteratedFDeriv ℝ (k+k) (actualNearWeightedFiber e T m b ρ A p a s) 0‖ ≤ B*S^(k+k)) →
      ‖actualNearDistanceCoefficient e T m b ρ A K p a h s k‖ ≤ C*B*S^(k+k) := by
  classical
  let n := Module.finrank ℝ V
  let z : ℂ := ((Real.pi : ℂ) / (((s /2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ)
  let w : ℂ := (-Complex.I / (2 * (s:ℂ))) ^ k
  let t : ℂ := (k ! : ℂ)⁻¹
  let C := H ^ ((n:ℝ)/2+k) * ‖z‖ * ‖w‖ * ‖t‖ * (Fintype.card (Fin k → Fin n) : ℝ)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hc,?_⟩
  intro p a h S B hh hhH hS hB hj
  by_cases hp : p ∈ K
  · obtain ⟨hsmooth,hjet⟩ := hj hp
    let F := actualNearWeightedFiber e T m b ρ A p a s
    have hsum : ‖∑ σ : Fin k → Fin n, gaussianDirectionWord F (k+k) (repeatedBasisDirections (stdOrthonormalBasis ℝ V) σ) 0‖ ≤
        (Fintype.card (Fin k → Fin n) : ℝ)*(B*S^(k+k)) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _σ : Fin k → Fin n, B*S^(k+k) := Finset.sum_le_sum fun σ _ =>
          (gaussian_paired_word_bound hsmooth k σ).trans hjet
        _ = _ := by simp
    unfold actualNearDistanceCoefficient
    simp only [dif_pos hp, if_pos hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg hh.le _)]
    have hrpow : h ^ ((n:ℝ)/2+k) ≤ H ^ ((n:ℝ)/2+k) :=
      Real.rpow_le_rpow hh.le hhH (by positivity)
    change h ^ ((n:ℝ)/2+k) * (‖z‖ * (‖w‖ * (‖t‖ * _))) ≤ _
    calc
      _ ≤ H ^ ((n:ℝ)/2+k) * (‖z‖ * (‖w‖ * (‖t‖ * ((Fintype.card (Fin k → Fin n):ℝ)*(B*S^(k+k)))))) := by
        gcongr
      _ = _ := by dsimp [C]; ring
  · simp [actualNearDistanceCoefficient,hp]
    positivity

theorem actualNear_frame_coefficient_budget
    (J : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (ho : ∀ v, ⟪e,T v⟫_ℝ = 0)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x : P) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x ρ)
    (hb : ContDiffOn ℝ ∞ b (ball x ρ))
    (hD : ball x ρ ×ˢ ball (0:V) (3*ρ) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x ρ ×ˢ ball (0:V) (3*ρ)))
    (hpres : ∀ z ∈ ball x ρ ×ˢ ball (0:V) (3*ρ), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x ρ ×ˢ ball (0:V) (3*ρ)) ⊆ W) (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × V → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*ρ))))
    {H : ℝ} (hH : 0 < H) :
    ∃ C ≥ (0:ℝ), ∀ p a h S B, ContDiff ℝ ∞ a →
      0 < h → h ≤ H → 1 ≤ S → 0 ≤ B →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ J+J, ‖iteratedFDeriv ℝ i a w‖ ≤ B*S^i) →
      ∀ k ≤ J, ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ‖actualNearDistanceCoefficient e T m b ρ A K p a h s k‖ ≤ C*B*S^(k+k) := by
  classical
  obtain ⟨D,hDc,HD⟩ := actualNear_ambient_scaled_fiber_budget e T he ho (Module.finrank ℝ E)
    m b x hρ hK hKx hb hD hm hpres hW hmW hforward A hAs hA (J+J)
  choose Cp hCp Hp using fun k : Fin (J+1) =>
    actualNearDistanceCoefficient_bound e T m b ρ A K k 1 H hH
  choose Cm hCm Hm using fun k : Fin (J+1) =>
    actualNearDistanceCoefficient_bound e T m b ρ A K k (-1) H hH
  let C := D * ∑ k : Fin (J+1), (Cp k + Cm k)
  have hsum : 0 ≤ ∑ k : Fin (J+1), (Cp k + Cm k) :=
    Finset.sum_nonneg (fun k _ => add_nonneg (hCp k) (hCm k))
  refine ⟨C,mul_nonneg hDc hsum,?_⟩
  intro p a h S B ha hh hhH hS hB hj k hk s hs
  let k' : Fin (J+1) := ⟨k,by omega⟩
  have hCp' : Cp k' ≤ ∑ i : Fin (J+1), (Cp i + Cm i) :=
    (le_add_of_nonneg_right (hCm k')).trans
      (Finset.single_le_sum (fun i _ => add_nonneg (hCp i) (hCm i)) (Finset.mem_univ k'))
  have hCm' : Cm k' ≤ ∑ i : Fin (J+1), (Cp i + Cm i) :=
    (le_add_of_nonneg_left (hCp k')).trans
      (Finset.single_le_sum (fun i _ => add_nonneg (hCp i) (hCm i)) (Finset.mem_univ k'))
  rcases hs with rfl | rfl
  · apply (Hp k' p a h S (D*B) hh hhH hS (mul_nonneg hDc hB) ?_).trans
    · dsimp [C,k']; calc
        _ ≤ (∑ i : Fin (J+1), (Cp i + Cm i))*(D*B)*S^(k+k) := by gcongr
        _ = _ := by ring
    · intro hp
      have H := HD p hp (LinearIsometry.id : E →ₗᵢ[ℝ] E) a ha hS hB hj
      dsimp only at H
      exact ⟨by simpa [actualNearWeightedFiber, actualMorseChartDensity] using H.1,
        by simpa [actualNearWeightedFiber, actualMorseChartDensity,k'] using H.2.2 (k+k) (by omega) 0⟩
  · apply (Hm k' p a h S (D*B) hh hhH hS (mul_nonneg hDc hB) ?_).trans
    · dsimp [C,k']; calc
        _ ≤ (∑ i : Fin (J+1), (Cp i + Cm i))*(D*B)*S^(k+k) := by gcongr
        _ = _ := by ring
    · intro hp
      have H := HD p hp (LinearIsometryEquiv.neg ℝ (E := E)).toLinearIsometry a ha hS hB hj
      dsimp only at H
      exact ⟨by simpa [actualNearWeightedFiber, actualMorseChartDensity] using H.1,
        by simpa [actualNearWeightedFiber, actualMorseChartDensity,k'] using H.2.2 (k+k) (by omega) 0⟩

end
end Falconer
