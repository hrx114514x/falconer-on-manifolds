import Falconer.ActualNearShellPairing

/-! The genuine near state transition on the original independent-angle
shell transforms. All original masses and symbols stay in the same
integrals. Only the input class occupancy/model profile and child
energy bound are assumed; the near branch has zero direction cost. -/
open Set MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Falconer
noncomputable section

variable {Z E : Type} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

def nearShellTensor (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (X Y : Set E) (μ ν : Measure E)
    (N₁ N₂ : ℝ) (Φ Ψ : Z × E → ℝ) (m n : Z × E → ℂ)
    (i : NearShellGridPair d) (z : Z) : ℂ :=
  nearShellTransform μ (nearShellCell b o₁ h X i.1) N₁ Φ m z *
  nearShellTransform ν (nearShellCell b o₂ h Y i.2) N₂ Ψ n z

theorem nearShellTensor_measurable (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (X Y : Set E) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (N₁ N₂ : ℝ) (Φ Ψ : Z × E → ℝ) (m n : Z × E → ℂ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hm : Measurable m) (hn : Measurable n)
    (i : NearShellGridPair d) :
    Measurable (nearShellTensor b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n i) :=
  (nearShellTransform_measurable μ _ N₁ Φ m hΦ hm).mul
    (nearShellTransform_measurable ν _ N₂ Ψ n hΨ hn)

theorem nearShellTensor_squared_integrable (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (X Y : Set E) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (N₁ N₂ B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (Φ Ψ : Z × E → ℝ) (m n : Z × E → ℂ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hm : Measurable m) (hn : Measurable n)
    (hmB : ∀ z, ‖m z‖ ≤ B₁) (hnB : ∀ z, ‖n z‖ ≤ B₂)
    (i : NearShellGridPair d) :
    Integrable (fun z => ‖nearShellTensor b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n i z‖^2) σ := by
  let C₁ := |N₁|⁻¹*(B₁*μ.real univ)
  let C₂ := |N₂|⁻¹*(B₂*ν.real univ)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hmeas := nearShellTensor_measurable b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n hΦ hΨ hm hn i
  apply (integrable_const ((C₁*C₂)^2)).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [nearShellTensor,norm_mul]
  exact mul_le_mul
    (nearShellTransform_bound μ _ N₁ B₁ hB₁ Φ m hmB z)
    (nearShellTransform_bound ν _ N₂ B₂ hB₂ Ψ n hnB z) (norm_nonneg _) hC₁

/-- The true parent energy splits exactly into near and far at the
physical scale. Reached masks are not removed from either side
during this equality. -/
theorem nearShellParent_decomposition (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) {h : ℝ} (hh : 0 < h) (k : ℕ)
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (s₁ s₂ : Finset (Fin d → ℤ))
    (hs₁ : ∀ x ∈ X, nearShellAddress b o₁ h x ∈ s₁)
    (hs₂ : ∀ y ∈ Y, nearShellAddress b o₂ h y ∈ s₂)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ N₁ N₂ B₁ B₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (Φ Ψ : Z × E → ℝ) (m n : Z × E → ℂ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hm : Measurable m) (hn : Measurable n)
    (hmB : ∀ z, ‖m z‖ ≤ B₁) (hnB : ∀ z, ‖n z‖ ≤ B₂) (z : Z) :
    let f := fun i => nearShellTensor b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n i z
    ‖nearShellTransform μ X M₁ Φ m z‖^2 * ‖nearShellTransform ν Y M₂ Ψ n z‖^2 =
      ((N₁/M₁)*(N₂/M₂))^2 *
      (nearShellTerm b o₁ o₂ h k s₁ s₂ f + farShellTerm b o₁ o₂ h k s₁ s₂ f).re := by
  dsimp only
  rw [nearShellTerm_add_far]
  simp only [Complex.ofReal_re]
  rw [nearShellTransform_split b o₁ hh X hX s₁ hs₁ μ M₁ N₁ B₁ hN₁ Φ m hΦ hm hmB z,
    nearShellTransform_split b o₂ hh Y hY s₂ hs₂ ν M₂ N₂ B₂ hN₂ Ψ n hΨ hn hnB z]
  have he : (∑ i ∈ s₁ ×ˢ s₂, nearShellTensor b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n i z) =
      (∑ i ∈ s₁, nearShellTransform μ (nearShellCell b o₁ h X i) N₁ Φ m z) *
      (∑ j ∈ s₂, nearShellTransform ν (nearShellCell b o₂ h Y j) N₂ Ψ n z) := by
    rw [Finset.sum_product]
    simp only [nearShellTensor,← Finset.mul_sum,Finset.sum_mul]
  rw [he]
  simp [norm_mul,Complex.norm_real,abs_of_nonneg (div_nonneg hN₁.le hM₁.le),
    abs_of_nonneg (div_nonneg hN₂.le hM₂.le),abs_of_pos hN₁,abs_of_pos hN₂,abs_of_pos hM₁,abs_of_pos hM₂]
  ring

/-- The actual model-normalized near term at depth h has the exponent
-2(A_h-A_a) plus occupancy slack only. Its dimensional degree is a
fixed bounded grid adjacency constant. -/
theorem nearShell_actual_transition (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) {h : ℝ} (hh : 0 < h) (k : ℕ)
    (X Y : Set E) (s₁ s₂ : Finset (Fin d → ℤ))
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (M₁ M₂ N₁ N₂ B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (Φ Ψ : Z × E → ℝ) (m n : Z × E → ℂ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hm : Measurable m) (hn : Measurable n)
    (hmB : ∀ z, ‖m z‖ ≤ B₁) (hnB : ∀ z, ‖n z‖ ≤ B₂)
    {R I A loss₁ loss₂ a hdepth v dstep H : ℝ}
    (hR : 0 < R) (hH : 0 ≤ H)
    (hr₁ : N₁/M₁ = R^(-I)) (hr₂ : N₂/M₂ = R^(-I))
    (hcard₁ : (s₁.card:ℝ) ≤ R^(I+loss₁))
    (hcard₂ : (s₂.card:ℝ) ≤ R^(I+loss₂))
    (hstep : (2:ℝ)^((d:ℝ)*(hdepth-a)) = R^dstep)
    (hA : A = I-dstep/2)
    (hchild : ∀ i ∈ s₁ ×ˢ s₂,
      (2:ℝ)^((d:ℝ)*(v-hdepth)) *
        (∫ z, ‖nearShellTensor b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n i z‖^2 ∂σ) ≤ H) :
    (2:ℝ)^((d:ℝ)*(v-a))*((N₁/M₁)*(N₂/M₂))^2 *
      ‖∫ z, nearShellTerm b o₁ o₂ h k s₁ s₂
        (fun i => nearShellTensor b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n i z) ∂σ‖ ≤
      (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R^(-2*A+loss₁+loss₂)*H := by
  let C : ℝ := ((2*k+1:ℕ)^(2*d):ℕ)
  let S : ℝ := (2:ℝ)^((d:ℝ)*(v-hdepth))
  have hS : 0 < S := by dsimp [S]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh' := nearShellTerm_integrated b o₁ o₂ hh k s₁ s₂ σ
    (nearShellTensor b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n)
    (fun i _ => nearShellTensor_measurable b o₁ o₂ h X Y μ ν N₁ N₂ Φ Ψ m n hΦ hΨ hm hn i)
    (fun i _ => nearShellTensor_squared_integrable b o₁ o₂ h X Y μ ν σ N₁ N₂ B₁ B₂
      hB₁ hB₂ Φ Ψ m n hΦ hΨ hm hn hmB hnB i) (H/S)
    (fun i hi => (le_div_iff₀ hS).mpr (by simpa [S,mul_comm] using hchild i hi))
  rw [hr₁,hr₂]
  calc
    _ ≤ (2:ℝ)^((d:ℝ)*(v-a))*(R^(-I)*R^(-I))^2 *
          (C*(s₁.card:ℝ)*(s₂.card:ℝ)*(H/S)) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ ≤ (2:ℝ)^((d:ℝ)*(v-a))*(R^(-I)*R^(-I))^2 *
          (C*R^(I+loss₁)*R^(I+loss₂)*(H/S)) := by gcongr
    _ = _ := by
      have he : (2:ℝ)^((d:ℝ)*(v-a)) = R^dstep*S := by
        rw [← hstep]
        dsimp [S]
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      rw [he]
      have hS0 : S ≠ 0 := hS.ne'
      rw [show R^(-I)*R^(-I) = R^(-2*I) by rw [← Real.rpow_add hR]; congr 1; ring]
      rw [← Real.rpow_mul_natCast hR.le]
      have hpow : R^dstep*R^((-2*I)*2)*R^(I+loss₁)*R^(I+loss₂) =
          R^(-2*A+loss₁+loss₂) := by
        rw [← Real.rpow_add hR,← Real.rpow_add hR,← Real.rpow_add hR,hA]
        congr 1
        ring
      calc
        _ = C*(R^dstep*R^((-2*I)*2)*R^(I+loss₁)*R^(I+loss₂))*H := by field_simp [hS0]; ring
        _ = _ := by rw [hpow]

end
end Falconer
