import Falconer.SmoothPatchKernelIBP
import Falconer.SmoothPatchFrozenMinor

/-! Actual mixed-minor phase geometry drives the one-coordinate IBP
bound. The coordinate is selected from the frozen derivative, before
any integration. Slice phase germs and integrable product-coordinate
representations are explicit, allowing local extensions without a
measurable selection of extensions or coordinates. -/
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Interval BigOperators
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One finite family of output jets suffices for every coordinate. -/
theorem patchKernel_uniform_outputJets {n : ℕ}
    (φ : (Fin n → ℝ) × E → ℝ) (p₀ : Fin n → ℝ) (u₀ : E)
    {R δ : ℝ} (hδ : δ < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R)) :
    ∃ Q : ℕ → ℝ, (∀ j, 0 ≤ Q j) ∧
      ∀ i : Fin n, ∀ j, ∀ p ∈ closedBall p₀ δ,
        ∀ u ∈ closedBall u₀ δ, ∀ v ∈ closedBall u₀ δ,
        ‖smoothPatchOutputJet φ i (j+1) (p,v) -
          smoothPatchOutputJet φ i (j+1) (p,u)‖ ≤ ‖v-u‖ * Q j := by
  have h : ∀ i : Fin n, ∀ j : ℕ, ∃ C ≥ (0:ℝ), ∀ p ∈ closedBall p₀ δ,
      ∀ u ∈ closedBall u₀ δ, ∀ v ∈ closedBall u₀ δ,
      ‖smoothPatchOutputJet φ i (j+1) (p,v) -
        smoothPatchOutputJet φ i (j+1) (p,u)‖ ≤ C*‖v-u‖ :=
    fun i j => smoothPatch_outputJet_difference φ p₀ u₀ hδ hφ i (j+1)
  choose C hC hbound using h
  let Q j := ∑ i : Fin n, C i j
  refine ⟨Q,fun j => Finset.sum_nonneg (fun i _ => hC i j),?_⟩
  intro i j p hp u hu v hv
  refine (hbound i j p hp u hu v hv).trans ?_
  rw [mul_comm (C i j)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => C i j) (fun k _ => hC k j) (Finset.mem_univ i))
    (norm_nonneg _)

/-- A smooth extension of the phase difference along the selected line
has the exact output jet; only agreement of local germs is needed. -/
theorem patchKernel_slice_jet_from_germ {n : ℕ}
    (φ : (Fin n → ℝ) × E → ℝ) {U : Set ((Fin n → ℝ) × E)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (i : Fin n) (p : Fin n → ℝ) (u v : E) (P : ℝ → ℝ)
    (t : ℝ) (hPu : (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),u) ∈ U)
    (hPv : (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),v) ∈ U)
    (hP : P =ᶠ[𝓝 t] fun s => φ (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),v) -
        φ (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),u)) (j : ℕ) :
    iteratedDeriv j P t =
      smoothPatchOutputJet φ i j (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),v) -
        smoothPatchOutputJet φ i j (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),u) := by
  rw [hP.iteratedDeriv_eq j]
  exact smoothPatch_outputJet_line_difference φ hU hφ p i u v j t hPu hPv

/-- The actual frozen mixed minor selects a coordinate and sign that
work for every scalar section of the entire smaller output ball.
Uniform amplitude jets and endpoint vanishing are the only remaining
analytic section conditions. The measures may be the coordinate
decompositions of Lebesgue measure; product integrability is retained
explicitly. -/
theorem patchKernel_frozen_product {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SFinite (μ i)] (S : Fin n → Set X)
    (hS : ∀ i, μ i (S i) < ⊤)
    (φ : (Fin n → ℝ) × E → ℝ) (p₀ : Fin n → ℝ) (u₀ : E)
    (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀)))
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (J : ℕ) :
    ∃ δ > (0:ℝ), δ < R ∧ ∃ C ≥ (0:ℝ),
      ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ, u ≠ v →
      ∃ i : Fin n, ∀ {a b r : ℝ}, a ≤ b →
      ∀ (p : X → Fin n → ℝ) (P : X → ℝ → ℝ) (f : X → ℝ → ℂ),
        IntegrableOn (fun z : X × ℝ =>
          Complex.exp (((r : ℂ)*Complex.I) * (P z.1 z.2 : ℂ)) * f z.1 z.2)
          (S i ×ˢ Ioc a b) ((μ i).prod volume) →
        (∀ᵐ z ∂((μ i).restrict (S i)),
          ContDiff ℝ ∞ (P z) ∧ ContDiff ℝ ∞ (f z) ∧
          f z =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧ f z =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
          (∀ t ∈ [[a,b]], p z+t • (Pi.single i (1:ℝ) : Fin n → ℝ) ∈ ball p₀ δ) ∧
          (∀ t ∈ [[a,b]], P z =ᶠ[𝓝 t] fun s =>
            φ (p z+s • (Pi.single i (1:ℝ) : Fin n → ℝ),v) -
              φ (p z+s • (Pi.single i (1:ℝ) : Fin n → ℝ),u)) ∧
          (∀ t ∈ [[a,b]], ∀ j ≤ J, ‖iteratedDeriv j (f z) t‖ ≤ A j)) →
        ‖∫ z in S i ×ˢ Ioc a b,
          Complex.exp (((r : ℂ)*Complex.I) * (P z.1 z.2 : ℂ)) * f z.1 z.2 ∂((μ i).prod volume)‖ ≤
          (μ i).real (S i) * (|b-a| * C) / (1+|r| * ‖v-u‖)^J := by
  obtain ⟨ε,hε,hεR,c,hc,hfloor⟩ := smoothPatch_phase_frozen_uniform φ p₀ u₀ R hR hφ hinj
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  have hδR : δ < R := hδε.trans_le hεR
  obtain ⟨Q,hQ,hjets⟩ := patchKernel_uniform_outputJets φ p₀ u₀ hδR hφ
  choose B hB hest using (fun i : Fin n => patchKernel_product_decay (μ i) (hS i) hc A Q hA hQ J)
  let C := ∑ i : Fin n, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨δ,hδ,hδR,C,hC,?_⟩
  intro u hu v hv hne
  obtain ⟨i,σ,hσ,hsg⟩ := hfloor u (ball_subset_ball hδε.le hu) v (ball_subset_ball hδε.le hv) hne
  refine ⟨i,?_⟩
  intro a b r hab p P f hint hall
  have ht : 0 ≤ ‖v-u‖ := norm_nonneg _
  have hh := hest i (τ := ‖v-u‖) hab ht hσ P f hint ?_
  · have hbi : B i ≤ C := Finset.single_le_sum (f := B) (fun k _ => hB k) (Finset.mem_univ i)
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbi (abs_nonneg _)) ENNReal.toReal_nonneg)
      (pow_nonneg (by positivity) _))
  · filter_upwards [hall] with z hz
    rcases hz with ⟨hP,hf,ha,hb,hdom,hgerm,hfa⟩
    refine ⟨hP,hf,ha,hb,?_,hfa,?_⟩
    · intro t ht'
      let w := p z+t • (Pi.single i (1:ℝ) : Fin n → ℝ)
      have hw : w ∈ ball p₀ δ := hdom t ht'
      have hwm : w ∈ ball p₀ R := ball_subset_ball hδR.le hw
      have hu' : u ∈ ball u₀ R := ball_subset_ball hδR.le hu
      have hv' : v ∈ ball u₀ R := ball_subset_ball hδR.le hv
      have hj := patchKernel_slice_jet_from_germ φ (isOpen_ball.prod isOpen_ball) hφ
        i (p z) u v (P z) t ⟨hwm,hu'⟩ ⟨hwm,hv'⟩ (hgerm t ht') 1
      rw [iteratedDeriv_one] at hj
      rw [hj]
      exact hsg w (ball_subset_ball hδε.le hw)
    · intro t ht' j hj hjJ
      let w := p z+t • (Pi.single i (1:ℝ) : Fin n → ℝ)
      have hw : w ∈ ball p₀ δ := hdom t ht'
      have hwm : w ∈ ball p₀ R := ball_subset_ball hδR.le hw
      have hu' : u ∈ ball u₀ R := ball_subset_ball hδR.le hu
      have hv' : v ∈ ball u₀ R := ball_subset_ball hδR.le hv
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ']
      rw [patchKernel_slice_jet_from_germ φ (isOpen_ball.prod isOpen_ball) hφ
        i (p z) u v (P z) t ⟨hwm,hu'⟩ ⟨hwm,hv'⟩ (hgerm t ht') (j+1)]
      exact hjets i j w (ball_subset_closedBall hw) u (ball_subset_closedBall hu)
        v (ball_subset_closedBall hv)

end Falconer
