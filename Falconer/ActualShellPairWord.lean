import Falconer.ActualShellGeometryWord
import Falconer.MorseParameterCover

/-! The coefficient kernel for a physical cell pair, with actual fixed
gnomonic density and actual rescaled endpoint coordinates. No auxiliary
spatial cutoff or separated open collar is assumed: both are constructed
from the compact test collar and the frame's smooth positive height. -/
open Set Metric MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Topology
namespace Falconer
noncomputable section

theorem actualShell_compact_plateau {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [HasContDiffBump P] [ProperSpace P]
    {K U : Set P} (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    ∃ η : P → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ U ∧ ∀ x∈K, η x = 1 := by
  classical
  obtain ⟨N,w,hw,hwbound,hsupp,hcover⟩ :=
    exists_morse_parameter_partition_open hK (fun _ => U) (fun _ => hU) (fun x => hKU x.2)
  let η := fun x => ∑ i : Fin N, w i x
  let K' := ⋃ i : Fin N, tsupport (w i)
  have hK' : IsCompact K' := isCompact_iUnion (fun i =>
    let ⟨_,hC,_⟩ := hsupp i i.isLt
    hC)
  have hK'U : K'⊆U := by
    apply iUnion_subset
    intro i
    obtain ⟨_,_,h⟩ := hsupp i i.isLt
    exact h
  have hsupport : tsupport η ⊆ K' := by
    apply closure_minimal _ hK'.isClosed
    intro x hx
    by_contra h
    have hz : ∀ i : Fin N, w i x = 0 := by
      intro i
      by_contra hn
      exact h (mem_iUnion.mpr ⟨i,subset_closure hn⟩)
    exact hx (by simp [η,hz])
  refine ⟨η,ContDiff.sum (fun i _ => hw i),hK'.of_isClosed_subset isClosed_closure hsupport,
    hsupport.trans hK'U,?_⟩
  intro x hx
  exact (Fin.sum_univ_eq_sum_range (fun i => w i x) N).trans (hcover x hx)

section Pair
variable {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

abbrev ShellAngularParameter (E V : Type) := (ℝ × ℝ × E × E) × V

def shellAngularPairInput (p : ShellAngularParameter E V × ShellPairSpace E) :
    RescaledShellInput E :=
  shellPairInput p.1.1 p.2

theorem shellAngularPairInput_smooth :
    ContDiff ℝ ∞ (shellAngularPairInput : ShellAngularParameter E V × ShellPairSpace E → _) :=
  shellPairInput_smooth.comp ((contDiff_fst.fst : ContDiff ℝ ∞
    (fun z : ShellAngularParameter E V × ShellPairSpace E => z.1.1)).prodMk contDiff_snd)

theorem shellAngularPairFrame_smoothOn :
    ContDiffOn ℝ ∞ (fun p : ShellAngularParameter E V × ShellPairSpace E =>
      shellRescaledFrame (shellAngularPairInput p)) {p | shellLocalDiff (shellAngularPairInput p) ≠ 0} :=
  contDiffOn_shellRescaledFrame.comp shellAngularPairInput_smooth.contDiffOn
    (fun _ hp => hp)

theorem shellAngularPairFrame_open {U : Set (FixedFrameMorseParameter E)} (hU : IsOpen U) :
    IsOpen {p : ShellAngularParameter E V × ShellPairSpace E |
      shellLocalDiff (shellAngularPairInput p) ≠ 0 ∧
      shellRescaledFrame (shellAngularPairInput p) ∈ U} := by
  let O := {p : ShellAngularParameter E V × ShellPairSpace E |
    shellLocalDiff (shellAngularPairInput p) ≠ 0}
  have hO : IsOpen O := isOpen_shellSeparated.preimage shellAngularPairInput_smooth.continuous
  exact shellAngularPairFrame_smoothOn.continuousOn.isOpen_inter_preimage hO hU

/-- A fixed finite frame and fixed inverse word have an actual
compact coefficient on the complete compact cell-parameter test,
including inactive angular frames. The local stationary height is
not differentiated off its genuine open collar. -/
theorem actualShell_pair_word_separation
    [HasContDiffBump (ShellAngularParameter E V × ShellPairSpace E)]
    {J : Set (ShellAngularParameter E V × ShellPairSpace E)} (hJ : IsCompact J)
    (hsep : ∀ p∈J, shellLocalDiff (shellAngularPairInput p) ≠ 0)
    {U : Set (FixedFrameMorseParameter E)} (hU : IsOpen U)
    (h : FixedFrameMorseParameter E → ℝ) (hh : ContDiffOn ℝ ∞ h U)
    (hpos : ∀ p∈U, 0<h p)
    (χ : FixedFrameMorseParameter E → ℝ) (hχ : tsupport χ ⊆ U)
    (A : FixedFrameMorseParameter E × V → ℝ) (hA : ContDiff ℝ ∞ A)
    (hAout : ∀ p ∉ tsupport χ, ∀ z, A (p,z)=0)
    (g : FixedFrameMorseParameter E → ℂ) (hg : ContDiff ℝ ∞ g)
    (t : ℕ) :
    let geom := fun p : ShellAngularParameter E V × ShellPairSpace E =>
      ((shellDistanceRatio h (shellAngularPairInput p)^(-(t:ℝ)):ℝ):ℂ) *
      ((((Real.sqrt (1+‖p.1.2‖^2))⁻¹ ^ Module.finrank ℝ E) *
        A (shellRescaledFrame (shellAngularPairInput p),p.1.2):ℝ):ℂ) *
      g (shellRescaledFrame (shellAngularPairInput p))
    ∃ F : ShellAngularParameter E V → ShellPairSpace E → ℂ,
      ContDiff ℝ ∞ (Function.uncurry F) ∧
      (∃ K : Set (ShellAngularParameter E V × ShellPairSpace E), IsCompact K ∧
        ∀ p∉K, F p.1 p.2 = 0) ∧
      (∀ p∈J, F p.1 p.2 = geom p) ∧
      Continuous (fun p : ShellAngularParameter E V × ShellPairSpace E => separatedCoefficient (F p.1) p.2) ∧
      (∀ ξ, ContDiff ℝ ∞ (fun p => separatedCoefficient (F p) ξ)) ∧
      (∀ p u v, (p,shellEmbedLeft u+shellEmbedRight v) ∈ J →
        geom (p,shellEmbedLeft u+shellEmbedRight v) =
          ∫ ξ, separatedCoefficient (F p) ξ *
            (endpointChar ξ (shellEmbedLeft u)*endpointChar ξ (shellEmbedRight v))
              ∂(separationMeasure : Measure (ShellPairSpace E))) := by
  dsimp only
  let P := ShellAngularParameter E V
  let W := ShellPairSpace E
  let K := {p∈J | shellRescaledFrame (shellAngularPairInput p) ∈ tsupport χ}
  let O := {p : P × W | shellLocalDiff (shellAngularPairInput p) ≠ 0 ∧
    shellRescaledFrame (shellAngularPairInput p) ∈ U}
  have hO : IsOpen O := shellAngularPairFrame_open hU
  have hframe : ContinuousOn (fun p : P×W => shellRescaledFrame (shellAngularPairInput p)) J :=
    shellAngularPairFrame_smoothOn.continuousOn.mono hsep
  have hK : IsCompact K := by
    letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
    have hc : IsClosed {p : J | shellRescaledFrame (shellAngularPairInput (p:P×W)) ∈ tsupport χ} :=
      isClosed_closure.preimage (continuousOn_iff_continuous_restrict.mp hframe)
    have hcp := hc.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : J → P×W))
    convert hcp using 1
    ext p
    constructor
    · rintro ⟨hp,hpχ⟩
      exact ⟨⟨p,hp⟩,hpχ,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.2,hq⟩
  have hKO : K⊆O := fun p hp => ⟨hsep p hp.1,hχ hp.2⟩
  obtain ⟨η,hη,hηc,hηs,hη1⟩ := actualShell_compact_plateau hK hO hKO
  let L := tsupport η
  have hLO : L⊆O := hηs
  have hη0 : ∀ z ∈ O \ L, η z = 0 := by
    intro z hz
    by_contra hn
    exact hz.2 (subset_closure hn)
  let A' := fun q : FixedFrameMorseParameter E × V =>
    (Real.sqrt (1+‖q.2‖^2))⁻¹ ^ Module.finrank ℝ E * A q
  have hA' : ContDiff ℝ ∞ A' := fixedAngularDensity_cap_smooth (Module.finrank ℝ E) A hA
  obtain ⟨F,hF,hFe,hF0,hFc,hFs,hinv,_,_⟩ :=
    actualShell_word_geometric_separation hO hηc hLO shellAngularPairInput
      shellAngularPairInput_smooth.contDiffOn (fun p hp => hp.1) h hh
      (fun p hp => hp.2) (fun p hp => hpos _ hp.2)
      (Prod.snd : P → V) contDiff_snd A' hA' g hg η hη hη0 t
  dsimp only at hFe hinv
  have heq (p : P×W) (hp : p∈J) :
      F p.1 p.2 = ((shellDistanceRatio h (shellAngularPairInput p)^(-(t:ℝ)):ℝ):ℂ) *
      (A' (shellRescaledFrame (shellAngularPairInput p),p.1.2):ℂ) *
      g (shellRescaledFrame (shellAngularPairInput p)) := by
    by_cases hactive : shellRescaledFrame (shellAngularPairInput p) ∈ tsupport χ
    · have hpK : p∈K := ⟨hp,hactive⟩
      rw [hFe p.1 p.2 (hKO hpK), hη1 p hpK, one_mul]
    · have hzero : A' (shellRescaledFrame (shellAngularPairInput p),p.1.2)=0 := by
        simp [A',hAout _ hactive]
      rw [hzero,Complex.ofReal_zero,mul_zero,zero_mul]
      by_cases hpO : p∈O
      · rw [hFe p.1 p.2 hpO,hzero,mul_zero,Complex.ofReal_zero,mul_zero,zero_mul]
      · exact hF0 p.1 p.2 (fun hpL => hpO (hLO hpL))
  have hLw : IsCompact (Prod.snd '' L) := hηc.image continuous_snd
  obtain ⟨_,hFourier⟩ := actualSpatialFourier_normalized_family hLw hF
    (fun p x hx => hF0 p x (fun hz => hx ⟨(p,x),hz,rfl⟩))
  refine ⟨F,hF,⟨L,hηc,fun p hp => hF0 p.1 p.2 hp⟩,heq,hFc,hFs,?_⟩
  intro p u v hp
  exact (heq _ hp).symm.trans (hFourier p (shellEmbedLeft u) (shellEmbedRight v))

end Pair
end
end Falconer
