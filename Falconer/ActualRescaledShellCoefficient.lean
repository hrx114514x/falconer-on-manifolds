import Falconer.FixedFrameZoom
import Falconer.ActualSpatialFourierBudget
import Falconer.ActualShellBridge
import Falconer.JointFourierCoefficient
import Falconer.SmoothMorseExtension

/-! The normalized distance coefficient is smooth on a separated
cell enlargement. Keeping the displacement direction as a parameter
allows the cell scale to approach zero without differentiating a
singular reciprocal distance at the diagonal. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators Topology
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A compact rescaled pair family records the cell centre offset
in units of the cell scale. The normalized direction depends on
the offset plus the two local endpoint coordinates, not on the
possibly vanishing scale. -/
abbrev RescaledShellInput (E : Type) := ℝ × ℝ × E × E × E × E

def shellLocalDiff (p : RescaledShellInput E) : E :=
  p.2.2.2.1 + p.2.2.2.2.2 - p.2.2.2.2.1

def shellRescaledFrame (p : RescaledShellInput E) : ℝ × FixedFrameSegment E :=
  (p.1,(p.2.2.1+p.2.1 • p.2.2.2.2.1,
    p.2.1 * ‖shellLocalDiff p‖,radialNormalize (shellLocalDiff p)))

theorem contDiff_shellLocalDiff : ContDiff ℝ ∞ (shellLocalDiff : RescaledShellInput E → E) := by
  unfold shellLocalDiff
  fun_prop

theorem isOpen_shellSeparated : IsOpen {p : RescaledShellInput E | shellLocalDiff p ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage contDiff_shellLocalDiff.continuous

theorem contDiffOn_shellRescaledFrame :
    ContDiffOn ℝ ∞ (shellRescaledFrame : RescaledShellInput E → _) {p | shellLocalDiff p ≠ 0} := by
  let U : Set (RescaledShellInput E) := {p | shellLocalDiff p ≠ 0}
  have hnorm : ContDiffOn ℝ ∞ (fun p : RescaledShellInput E => ‖shellLocalDiff p‖) U :=
    contDiff_shellLocalDiff.contDiffOn.norm ℝ (fun p hp => hp)
  have hunit : ContDiffOn ℝ ∞ (fun p : RescaledShellInput E => radialNormalize (shellLocalDiff p)) U := by
    unfold radialNormalize
    exact (hnorm.inv (fun p hp => norm_ne_zero_iff.mpr hp)).smul contDiff_shellLocalDiff.contDiffOn
  unfold shellRescaledFrame
  apply contDiffOn_fst.prodMk
  apply ContDiffOn.prodMk
  · exact (by fun_prop : ContDiff ℝ ∞ (fun p : RescaledShellInput E => p.2.2.1+p.2.1 • p.2.2.2.2.1)).contDiffOn
  · exact ((contDiff_snd.fst.contDiffOn).mul hnorm).prodMk hunit

/-- The segment endpoint is exactly the second rescaled cell endpoint
(in underlying zoom coordinates), including zero cell scale. -/
theorem shellRescaledFrame_endpoint (p : RescaledShellInput E) (hp : shellLocalDiff p ≠ 0) :
    let q := (shellRescaledFrame p).2
    q.1 + q.2.1 • q.2.2 = p.2.2.1+p.2.1 • (p.2.2.2.1+p.2.2.2.2.2) := by
  dsimp [shellRescaledFrame,radialNormalize]
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp),mul_one]
  unfold shellLocalDiff
  rw [smul_sub,smul_add]
  abel

/-- The dimensionless true stationary distance ratio on the separated
region is norm of the rescaled difference times the actual stationary
value of the chord-normalized phase. -/
def shellDistanceRatio (h : ℝ × FixedFrameSegment E → ℝ) (p : RescaledShellInput E) : ℝ :=
  ‖shellLocalDiff p‖ * h (shellRescaledFrame p)

theorem contDiffOn_shellDistanceRatio
    (h : ℝ × FixedFrameSegment E → ℝ) {U : Set (RescaledShellInput E)}
    (hsep : U ⊆ {p | shellLocalDiff p ≠ 0})
    {A : Set (ℝ × FixedFrameSegment E)} (hh : ContDiffOn ℝ ∞ h A)
    (hmap : MapsTo shellRescaledFrame U A) :
    ContDiffOn ℝ ∞ (shellDistanceRatio h) U := by
  exact (contDiff_shellLocalDiff.contDiffOn.norm ℝ (fun p hp => hsep hp)).mul
    (hh.comp (contDiffOn_shellRescaledFrame.mono hsep) hmap)

/-- Uniform positivity on the compact separated parameter family gives
a legitimate smooth extension of every negative distance power on
the open separated region; there is no smoothness premise on the
diagonal. -/
theorem shellDistanceRatio_pos
    (h : ℝ × FixedFrameSegment E → ℝ) {U : Set (RescaledShellInput E)}
    (hsep : U ⊆ {p | shellLocalDiff p ≠ 0})
    (hh : ∀ p ∈ U, 0 < h (shellRescaledFrame p)) :
    ∀ p ∈ U, 0 < shellDistanceRatio h p :=
  fun p hp => mul_pos (norm_pos_iff.mpr (hsep hp)) (hh p hp)

theorem contDiffOn_shellDistanceRatio_power
    (h : ℝ × FixedFrameSegment E → ℝ) {U : Set (RescaledShellInput E)}
    (hsep : U ⊆ {p | shellLocalDiff p ≠ 0})
    {A : Set (ℝ × FixedFrameSegment E)} (hh : ContDiffOn ℝ ∞ h A)
    (hmap : MapsTo shellRescaledFrame U A) (hpos : ∀ p ∈ U, 0 < h (shellRescaledFrame p))
    (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p => (shellDistanceRatio h p)^s) U := by
  exact (contDiffOn_shellDistanceRatio h hsep hh hmap).rpow_const_of_ne
    (fun p hp => (shellDistanceRatio_pos h hsep hpos p hp).ne')

theorem shellDistanceRatio_exact
    (h : ℝ × FixedFrameSegment E → ℝ) (p : RescaledShellInput E)
    {D : ℝ} (hD : D = p.2.1 * ‖shellLocalDiff p‖ * h (shellRescaledFrame p)) :
    D = p.2.1 * shellDistanceRatio h p := by rw [hD,shellDistanceRatio,mul_assoc]

end

section CompactCoefficient
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A compact smooth geometric cutoff localizes a distance-ratio power
strictly inside its separated region. Extend by zero only after
multiplying the smooth factors, so no reciprocal at the diagonal
is ever differentiated. -/
theorem exists_shellCompactCoefficient
    {U K : Set (P × V)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (h : P × V → ℝ) (hh : ContDiffOn ℝ ∞ h U) (hpos : ∀ z ∈ U, 0 < h z)
    (A : P × V → ℂ) (hA : ContDiffOn ℝ ∞ A U) (hS : ∀ z ∈ U \ K, A z = 0)
    (s : ℝ) :
    ∃ B : P → V → ℂ, ContDiff ℝ ∞ (Function.uncurry B) ∧
      (∀ p x, (p,x) ∈ U → B p x = ((h (p,x)^s : ℝ):ℂ) * A (p,x)) ∧
      (∀ p x, (p,x) ∉ K → B p x = 0) := by
  let f : P × V → ℂ := fun z => ((h z^s:ℝ):ℂ)*A z
  have hf : ContDiffOn ℝ ∞ f U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hh.rpow_const_of_ne (fun z hz => (hpos z hz).ne'))).mul hA
  obtain ⟨B,hB,hBc,hBe,hB0⟩ := smooth_zero_extension_inside_compact hU hK hKU f hf
    (fun z hz => by simp [f,hS z hz])
  refine ⟨fun p x => B (p,x),hB,fun p x hp => hBe _ hp,?_⟩
  intro p x hx
  by_cases hux : (p,x) ∈ U
  · simp [hBe _ hux,f,hS _ ⟨hux,hx⟩]
  · exact hB0 _ hux

/-- Actual spatial Fourier separation after this compact extension,
on any fixed compact angular/extra-parameter family. The reciprocal
distance factor is part of the geometric coefficient, not either
endpoint mask. -/
theorem shellCompactCoefficient_separation
    {U K : Set (P × V)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (h : P × V → ℝ) (hh : ContDiffOn ℝ ∞ h U) (hpos : ∀ z ∈ U, 0 < h z)
    (A : P × V → ℂ) (hA : ContDiffOn ℝ ∞ A U) (hS : ∀ z ∈ U \ K, A z = 0)
    (s : ℝ) :
    ∃ B : P → V → ℂ, ContDiff ℝ ∞ (Function.uncurry B) ∧
      (∀ p x, (p,x) ∈ U → B p x = ((h (p,x)^s : ℝ):ℂ)*A (p,x)) ∧
      (∀ ξ, ContDiff ℝ ∞ (fun p => separatedCoefficient (B p) ξ)) ∧
      (∀ p x y, (p,x+y) ∈ U →
        ((h (p,x+y)^s:ℝ):ℂ)*A (p,x+y) =
          ∫ ξ, separatedCoefficient (B p) ξ * (endpointChar ξ x * endpointChar ξ y)
            ∂(separationMeasure : Measure V)) := by
  obtain ⟨B,hB,hBA,hBS⟩ := exists_shellCompactCoefficient hU hK hKU h hh hpos A hA hS s
  have hKV : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨hs,hi⟩ := actualSpatialFourier_normalized_family hKV hB
    (fun p x hx => hBS p x (fun hz => hx ⟨(p,x),hz,rfl⟩))
  exact ⟨B,hB,hBA,hs,fun p x y hp => (hBA p (x+y) hp).symm.trans (hi p x y)⟩

/-- The normalized coefficient is jointly continuous and uniformly
bounded on each compact parameter family (including all active angular
parameters), for every Fourier frequency. The bound depends solely
on the compact smooth geometric family. -/
theorem shellCompactCoefficient_uniform_normalized
    (f : P → V → ℂ) {K : Set V} (hK : IsCompact K)
    {A : Set P} (hA : IsCompact A)
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) :
    Continuous (fun p : P × V => separatedCoefficient (f p.1) p.2) ∧
    ∃ C ≥ (0:ℝ), ∀ p ∈ A, ∀ ξ : V, ‖separatedCoefficient (f p) ξ‖ ≤ C := by
  refine ⟨continuous_joint_separatedCoefficient hK hf.continuous hs,?_⟩
  let m : Fin 0 → P := fun _ => 0
  obtain ⟨C,hC,HC⟩ := angular_word_uniform_separation hK hA hf hs 0 m
  exact ⟨C,hC,fun p hp ξ => by simpa using HC p hp ξ⟩

end CompactCoefficient
end Falconer
