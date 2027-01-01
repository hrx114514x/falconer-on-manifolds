import Falconer.ActualOuterPreparedTransfer
import Falconer.SmoothPatchFullRectangleShellFourier
import Falconer.ActualShellPhysicalWord

open Set MeasureTheory Filter Metric
open scoped ENNReal ComplexConjugate
namespace Falconer
noncomputable section

/-- For the true positive law, sign of the physical frequency has no
effect on the squared norm. -/
theorem positive_physical_fourier_enorm_sign (μ : Measure ℝ) (r : ℝ) :
    ‖∫ y,realPhaseExp (-r) y ∂μ‖ₑ=‖∫ y,realPhaseExp r y ∂μ‖ₑ := by
  have h : (fun y:ℝ=>realPhaseExp (-r) y)=fun y=>star (realPhaseExp r y) := by
    funext y
    rw [←realPhaseExp_neg_conj]
    unfold realPhaseExp
    congr 2
    push_cast
    ring
  rw [h]
  change ‖∫ y,conj (realPhaseExp r y) ∂μ‖ₑ=_
  rw [integral_conj,←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]
  change ENNReal.ofReal ‖star (∫ y,realPhaseExp r y ∂μ)‖=_
  rw [norm_star]

/-- Exact change of variables in the physical positive-frequency
shell. No replacement of the original positive measure or the shell
weight; the Fourier convention pays just the fixed 2π factor. -/
theorem positive_physical_fourier_shell_rescale (μ : Measure ℝ)
    [IsFiniteMeasure μ] {R : ℝ} (hR : 0<R) :
    (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2)) =
      ENNReal.ofReal ((2*Real.pi)⁻¹)*
        ∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
          ‖∫ y,realPhaseExp r y ∂μ‖ₑ^2 := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  let g := fun r:ℝ=>‖∫ y,realPhaseExp r y ∂μ‖ₑ^2
  have hg : Measurable g := by
    have h : Measurable (fun p:ℝ×ℝ=>realPhaseExp p.1 p.2) := by
      unfold realPhaseExp
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable.enorm.pow_const _
  have he (r:ℝ) : ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2)=g (a*r) := by
    rw [smoothPatch_physical_fourier,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
    have hr : -2*Real.pi*r= -(a*r) := by dsimp [a]; ring
    rw [hr,positive_physical_fourier_enorm_sign]
  simp_rw [he]
  rw [←lintegral_indicator measurableSet_Icc]
  have hid : (fun r:ℝ=>(Icc (R/2) (2*R)).indicator (fun t=>g (a*t)) r)=
      fun r=>(Icc (a*R/2) (2*(a*R))).indicator g (a*r) := by
    funext r
    have hmem : r∈Icc (R/2) (2*R)↔a*r∈Icc (a*R/2) (2*(a*R)) := by
      constructor
      · intro h
        exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h.1 ha.le],
          by nlinarith [mul_le_mul_of_nonneg_left h.2 ha.le]⟩
      · intro h
        exact ⟨(mul_le_mul_left ha).mp (by nlinarith [h.1]),
          (mul_le_mul_left ha).mp (by nlinarith [h.2])⟩
    by_cases hr:r∈Icc (R/2) (2*R)
    · rw [indicator_of_mem hr,indicator_of_mem (hmem.mp hr)]
    · rw [indicator_of_not_mem hr,indicator_of_not_mem (fun h=>hr (hmem.mpr h))]
  rw [hid]
  have hm : Measurable (fun r:ℝ => a*r) := measurable_const.mul measurable_id
  rw [←lintegral_map (hg.indicator measurableSet_Icc) hm,
    Real.map_volume_mul_left ha.ne',abs_of_pos (inv_pos.mpr ha),lintegral_smul_measure,smul_eq_mul,
    lintegral_indicator measurableSet_Icc]

/-- Genuine original full class law with separate rectangle indicator
and actual physical angular endpoint masks, at P=M₁=M₂=1. -/
theorem actual_outer_rectangle_shell_law {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (N : ℕ) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E)
    (S T : Set E) (D : E×E→ℝ) (n : ℕ)
    (weight : ℝ→ℝ)
    (heq : ∀ᵐ p ∂μ.prod ν,0≤D p ∧ weight (D p)=(D p)^(-(n:ℝ)/2)) :
    ((μ.prod ν).withDensity ((S×ˢT).indicator
        (fun p=>ENNReal.ofReal (weight (D p))*
          actualOuterClassPairMask N b o C A A' q c 0 F F' pole w p))).map D =
      shellPositiveDistanceLaw μ ν D
        (fun p=>(S.indicator (fun _=>(1:ℝ)) p.1)*(T.indicator (fun _=>(1:ℝ)) p.2)*
          (actualOuterPhysicalEndpointMask N b o C A q c 0 F pole (p.1,w p)*
            actualOuterPhysicalEndpointMask N b o C A' q c 0 F' pole (p.2,w p))) n 1 1 1 := by
  unfold shellPositiveDistanceLaw
  congr 1
  apply withDensity_congr_ae
  filter_upwards [heq] with p hp
  by_cases hpS : p.1∈S <;> by_cases hpT : p.2∈T
  · rw [indicator_of_mem (show p∈S×ˢT from ⟨hpS,hpT⟩),indicator_of_mem hpS,indicator_of_mem hpT]
    unfold actualOuterClassPairMask
    rw [hp.2,one_mul,one_mul,one_mul,div_one,←ENNReal.ofReal_mul
      (actualOuterPhysicalEndpointMask_bounds N b o C A q c 0 F pole p.1 (w p)).1,
      ←ENNReal.ofReal_mul (Real.rpow_nonneg hp.1 _)]
  all_goals simp [hpS,hpT,indicator_of_not_mem]
/-- The exact normalized positive physical shell energy is sufficient
for the original Mathlib Fourier shell with its actual convention.
The scaling factor (2π)^{-1} is ≤1 and absorbed only once. -/
theorem original_positive_shell_fourier_bound {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (hD : Measurable D) (b : X×Y→ℝ) (hb : Measurable b) (n : ℕ)
    (hbound : ∀ᵐ p ∂μ.prod ν,0<D p ∧ 0≤b p) (R : ℝ) (hR : 0<R)
    (hfinite : IsFiniteMeasure (shellPositiveDistanceLaw μ ν D b n 1 1 1)) :
    let law := shellPositiveDistanceLaw μ ν D b n 1 1 1
    (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
      ∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
        ‖shellPhysicalTargetAggregate μ ν D (fun p=>(b p:ℂ)) n 1 r‖ₑ^2 := by
  let law := shellPositiveDistanceLaw μ ν D b n 1 1 1
  letI : IsFiniteMeasure law := hfinite
  change (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤_
  rw [positive_physical_fourier_shell_rescale law hR]
  have hpos : ∀ᵐ p ∂μ.prod ν,0≤D p ∧ 0≤b p :=
    hbound.mono (fun p hp=>⟨hp.1.le,hp.2⟩)
  have htrans (r:ℝ) : ∫ y,realPhaseExp r y ∂law=
      shellPhysicalTargetAggregate μ ν D (fun p=>(b p:ℂ)) n 1 r := by
    simpa [law] using shellPositiveDistanceLaw_transform μ ν D b hD hb n
      (P:=1) (M₁:=1) (M₂:=1) zero_lt_one zero_lt_one zero_lt_one hpos r
  simp_rw [htrans]
  refine mul_le_of_le_one_left (zero_le _) ?_
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((inv_le_one₀ (by positivity)).mpr (by linarith [Real.pi_gt_three]))

/-- Clip a physical distance power away from zero and infinity to a
globally positive bounded measurable weight; on the original compact
separated product it is exactly the physical power. -/
def clippedPhysicalDistanceWeight (n : ℕ) (d₀ d₁ : ℝ) (x : ℝ) : ℝ :=
  (max d₀ (min d₁ x))^(-(n:ℝ)/2)

theorem clippedPhysicalDistanceWeight_properties (n : ℕ) {d₀ d₁ : ℝ}
    (hd₀ : 0<d₀) (hd₁ : d₀≤d₁) :
    Measurable (clippedPhysicalDistanceWeight n d₀ d₁) ∧
    0<d₁^(-(n:ℝ)/2) ∧
    (∀ x,d₁^(-(n:ℝ)/2)≤clippedPhysicalDistanceWeight n d₀ d₁ x ∧
      clippedPhysicalDistanceWeight n d₀ d₁ x≤d₀^(-(n:ℝ)/2)) ∧
    (∀ x∈Icc d₀ d₁,clippedPhysicalDistanceWeight n d₀ d₁ x=x^(-(n:ℝ)/2)) := by
  refine ⟨(measurable_const.max (measurable_const.min measurable_id)).pow_const _,
    Real.rpow_pos_of_pos (hd₀.trans_le hd₁) _,?_,?_⟩
  · intro x
    have hpow : (-(n:ℝ)/2)≤0 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hlow : d₀ ≤ max d₀ (min d₁ x) := le_max_left _ _
    have hhigh : max d₀ (min d₁ x)≤d₁ := max_le hd₁ (min_le_left _ _)
    exact ⟨Real.rpow_le_rpow_of_nonpos (hd₀.trans_le hlow) hhigh hpow,
      Real.rpow_le_rpow_of_nonpos hd₀ hlow hpow⟩
  · intro x hx
    unfold clippedPhysicalDistanceWeight
    rw [min_eq_right hx.2,max_eq_right hx.1]

/-- The actual outer rectangle target, with no derivative ever applied
to the two spatial indicators. This amplitude is exactly real and
nonnegative at the original common stationary direction. -/
def actualOuterRectangleAmplitude {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (N : ℕ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (S T : Set E) (p : E×E) : ℝ :=
  (S.indicator (fun _=>(1:ℝ)) p.1)*(T.indicator (fun _=>(1:ℝ)) p.2)*
    (actualOuterPhysicalEndpointMask N b o C A q c 0 F pole (p.1,w p)*
      actualOuterPhysicalEndpointMask N b o C A' q c 0 F' pole (p.2,w p))

theorem actualOuterRectangleAmplitude_measurable {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (N : ℕ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (hw : Measurable w)
    (S T : Set E) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    Measurable (actualOuterRectangleAmplitude N b o C A A' q c F F' pole w S T) := by
  unfold actualOuterRectangleAmplitude
  exact (((measurable_const.indicator hS).comp measurable_fst).mul
    ((measurable_const.indicator hT).comp measurable_snd)).mul
    (((actualOuterPhysicalEndpointMask_measurable N b o C A q c 0 F pole).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp hw))).mul
      ((actualOuterPhysicalEndpointMask_measurable N b o C A' q c 0 F' pole).comp
      (measurable_snd.prodMk (measurable_subtype_coe.comp hw))))

theorem actualOuterRectangleAmplitude_bounds {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (N : ℕ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (S T : Set E) (p : E×E) :
    0≤actualOuterRectangleAmplitude N b o C A A' q c F F' pole w S T p ∧
      actualOuterRectangleAmplitude N b o C A A' q c F F' pole w S T p≤1 := by
  unfold actualOuterRectangleAmplitude
  have h₁ := actualOuterPhysicalEndpointMask_bounds N b o C A q c 0 F pole p.1 (w p)
  have h₂ := actualOuterPhysicalEndpointMask_bounds N b o C A' q c 0 F' pole p.2 (w p)
  by_cases hpS : p.1∈S <;> by_cases hpT : p.2∈T
  · simp only [indicator_of_mem hpS,indicator_of_mem hpT,one_mul]
    exact ⟨mul_nonneg h₁.1 h₂.1,by simpa using mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one⟩
  · simp [hpT]
  · simp [hpS]
  · simp [hpS]

/-- The actual original class-rectangle Fourier shell is no larger than
the physical target at the exact rescaled radial frequency; the
reciprocal physical distance weight is the fixed clipped extension
of the original same distance. This matches the outer transfer input. -/
theorem actual_outer_rectangle_fourier_bound {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (N : ℕ) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (hw : Measurable w)
    (S T : Set E) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (D : E×E→ℝ) (hD : Measurable D) (n : ℕ) {d₀ d₁ : ℝ}
    (hd₀ : 0<d₀) (hd₁ : d₀≤d₁)
    (hsupport : ∀ᵐ p ∂μ.prod ν,D p∈Icc d₀ d₁) (R : ℝ) (hR : 0<R) :
    let law := ((μ.prod ν).withDensity ((S×ˢT).indicator
        (fun p=>ENNReal.ofReal (clippedPhysicalDistanceWeight n d₀ d₁ (D p))*
          actualOuterClassPairMask N b o C A A' q c 0 F F' pole w p))).map D
    (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
      ∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
        ‖shellPhysicalTargetAggregate μ ν D (fun p=>(actualOuterRectangleAmplitude
          N b o C A A' q c F F' pole w S T p:ℂ)) n 1 r‖ₑ^2 := by
  dsimp only
  let amp := actualOuterRectangleAmplitude N b o C A A' q c F F' pole w S T
  have hweight := clippedPhysicalDistanceWeight_properties n hd₀ hd₁
  have heq : ∀ᵐ p ∂μ.prod ν,0≤D p ∧ clippedPhysicalDistanceWeight n d₀ d₁ (D p)=(D p)^(-(n:ℝ)/2) :=
    hsupport.mono (fun p hp=>⟨hd₀.le.trans hp.1,hweight.2.2.2 _ hp⟩)
  rw [actual_outer_rectangle_shell_law N μ ν b o C A A' q c F F' pole w S T D n _ heq]
  have hmeas := actualOuterRectangleAmplitude_measurable N b o C A A' q c F F' pole w hw S T hS hT
  have hbounds : ∀ᵐ p ∂μ.prod ν,d₀≤1*D p ∧ 0≤amp p ∧ amp p≤1 := by
    filter_upwards [hsupport] with p hp
    simpa only [one_mul,amp] using And.intro hp.1 (actualOuterRectangleAmplitude_bounds
      N b o C A A' q c F F' pole w S T p)
  have hfinite := shellPositiveDistanceLaw_finite μ ν D amp hD hmeas n
    (P:=1) (M₁:=1) (M₂:=1) zero_lt_one zero_lt_one zero_lt_one hd₀ zero_le_one hbounds
  exact original_positive_shell_fourier_bound μ ν D hD amp hmeas n
    (hbounds.mono (fun p hp=>⟨hd₀.trans_le (by simpa only [one_mul] using hp.1),hp.2.1⟩))
    R hR hfinite

end
end Falconer
