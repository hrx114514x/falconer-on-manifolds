import Falconer.ActualShiftedBesovMap
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d:ℕ}
/-- Same actual original rectangle, class and finite mask at N.
Only the output distance coordinate is divided by 2π to match
Mathlib's Fourier convention; the physical shell remains centered
at the literal frequency 2^N with no index shift. -/
theorem actual_outer_rectangle_fourier_bound_shifted
    (N:ℕ) (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (A A':ℕ→ℝ) (q c:ℕ) (F F':FullAnchorTests (SuffixAnchorIndex d) E)
    (pole:DirectionSphere E) (w:E×E→DirectionSphere E) (hw:Measurable w)
    (S T:Set E) (hS:MeasurableSet S) (hT:MeasurableSet T)
    (D:E×E→ℝ) (hD:Measurable D) (n:ℕ) {d₀ d₁:ℝ}
    (hd₀:0<d₀) (hd₁:d₀≤d₁)
    (hsupport:∀ᵐ p ∂μ.prod ν,D p∈Icc d₀ d₁) (R:ℝ) :
    let law := ((μ.prod ν).withDensity ((S×ˢT).indicator
      (fun p=>ENNReal.ofReal (clippedPhysicalDistanceWeight n d₀ d₁ (D p))*
        actualOuterClassPairMask N b o C A A' q c 0 F F' pole w p))).map (fun p=>(2*Real.pi)⁻¹*D p)
    (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
      ∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate μ ν D
        (fun p=>(actualOuterRectangleAmplitude N b o C A A' q c F F' pole w S T p:ℂ)) n 1 r‖ₑ^2 := by
  dsimp only
  let amp := actualOuterRectangleAmplitude N b o C A A' q c F F' pole w S T
  let law := ((μ.prod ν).withDensity ((S×ˢT).indicator
      (fun p=>ENNReal.ofReal (clippedPhysicalDistanceWeight n d₀ d₁ (D p))*
        actualOuterClassPairMask N b o C A A' q c 0 F F' pole w p))).map D
  have hm : Measurable (fun x:ℝ=>(2*Real.pi)⁻¹*x) := measurable_const.mul measurable_id
  have hMap : law.map (fun x:ℝ=>(2*Real.pi)⁻¹*x)=
      ((μ.prod ν).withDensity ((S×ˢT).indicator
      (fun p=>ENNReal.ofReal (clippedPhysicalDistanceWeight n d₀ d₁ (D p))*
        actualOuterClassPairMask N b o C A A' q c 0 F F' pole w p))).map (fun p=>(2*Real.pi)⁻¹*D p) := by
    unfold law
    rw [Measure.map_map hm hD]
    rfl
  rw [←hMap,actual_shifted_shell_map_eq]
  have hweight := clippedPhysicalDistanceWeight_properties n hd₀ hd₁
  have heq : ∀ᵐ p ∂μ.prod ν,0≤D p ∧ clippedPhysicalDistanceWeight n d₀ d₁ (D p)=(D p)^(-(n:ℝ)/2) :=
    hsupport.mono (fun p hp=>⟨hd₀.le.trans hp.1,hweight.2.2.2 _ hp⟩)
  have hLaw : law=shellPositiveDistanceLaw μ ν D amp n 1 1 1 :=
    actual_outer_rectangle_shell_law N μ ν b o C A A' q c F F' pole w S T D n _ heq
  rw [hLaw]
  have hmeas := actualOuterRectangleAmplitude_measurable N b o C A A' q c F F' pole w hw S T hS hT
  have hbounds : ∀ᵐ p ∂μ.prod ν,d₀≤1*D p ∧ 0≤amp p ∧ amp p≤1 := by
    filter_upwards [hsupport] with p hp
    simpa only [one_mul,amp] using And.intro hp.1 (actualOuterRectangleAmplitude_bounds N b o C A A' q c F F' pole w S T p)
  apply lintegral_mono
  intro r
  dsimp only
  rw [shellPositiveDistanceLaw_transform μ ν D amp hD hmeas n zero_lt_one zero_lt_one zero_lt_one
    (hbounds.mono (fun p hp=>⟨hd₀.le.trans (by simpa only [one_mul] using hp.1),hp.2.1⟩)) r]
  simp [amp]
end
end Falconer
