import Falconer.ActualIntrinsicNamedABRules
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

/-- Original shell target energy is unchanged by an a.e. identical
real distance function, even if the original global representative
was defined by a raw path infimum outside the chart. -/
theorem shellPhysicalTargetAggregate_congr_distance
    (μ ν:Measure E) (D D':E×E→ℝ) (hD:D=ᵐ[μ.prod ν] D')
    (a:E×E→ℂ) (n:ℕ) (P r:ℝ) :
    shellPhysicalTargetAggregate μ ν D a n P r=
      shellPhysicalTargetAggregate μ ν D' a n P r := by
  unfold shellPhysicalTargetAggregate
  apply integral_congr_ae
  filter_upwards [hD] with z hz
  rw [hz]

/-- For the actual high A rule, restrict to the chosen physical
chart depth and replace the raw off-chart path-infimum representative
by the actual Borel distance on the chart; all carrier and geometry
data remain unchanged. -/
theorem ActualNamedAHighRule.restrict_distance
    (n j:ℕ) (ε d₀ Cinv Cgeom:ℝ)
    (N:ℕ) (e:Fin N→E) (T:Fin N→EuclideanSpace ℝ (Fin n)→ₗᵢ[ℝ] E)
    (S:Fin N→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin n))))
    (η:Fin N→E→ℝ) (L:Fin N→(ℝ×EuclideanSpace ℝ (Fin n))≃L[ℝ] E)
    (Md:ℝ) (w₀:FixedFrameMorseParameter E→E) (Φ:ℝ→E×E→ℝ)
    (D D':FixedFrameMorseParameter E→ℝ)
    (P P':Set (ℝ×ℝ×E×E)) (K:Set (FixedFrameSegment E)) (Rloc:ℝ)
    (hA:ActualNamedAHighRule n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ D P K Rloc)
    (hsub:P'⊆P)
    (hD:∀ p∈P',0<p.1→p.1≤ε/2→0<p.2.1→
      ∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
      (shellCellFrame p (u,v)).2∈K→D (shellCellFrame p (u,v))=D' (shellCellFrame p (u,v))) :
    ActualNamedAHighRule n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ D' P' K Rloc := by
  unfold ActualNamedAHighRule at hA ⊢
  intro p hp hp₁ hpε hp₂ hgeom ρ κ iρ iκ X Y M₁ M₂ hM₁ hM₂
  dsimp only
  intro hμ hν a₁ a₂ ha₁ ha₂ hs₁ hs₂ R W a b Qscale q δ Kpow Loss Tloss
    hR hW ha hb hQscale hq hq1 hqpow hsmall hbudget hWpow hLoss hj₁ hj₂ A B hApos hBpos Cnamed hH
  let μ := shellModelMeasure ρ X M₁
  let ν := shellModelMeasure κ Y M₂
  haveI : IsFiniteMeasure μ := shellModelMeasure_finite ρ X M₁
  haveI : IsFiniteMeasure ν := shellModelMeasure_finite κ Y M₂
  have hμ' : ∀ᵐ z ∂μ.prod ν, z.1∈closedBall (0:E) Rloc :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.preimage measurable_fst)).mpr
      (hμ.mono (fun _ hu=>Eventually.of_forall fun _=>hu))
  have hν' : ∀ᵐ z ∂μ.prod ν, z.2∈closedBall (0:E) Rloc :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.preimage measurable_snd)).mpr
      (Eventually.of_forall fun _=>hν)
  have hEq:(fun z:E×E=>D (shellCellFrame p z))=ᵐ[μ.prod ν](fun z:E×E=>D' (shellCellFrame p z)) := by
    filter_upwards [hμ',hν'] with z hzu hzv
    exact hD p hp hp₁ hpε hp₂ z.1 hzu z.2 hzv (hgeom z.1 hzu z.2 hzv)
  have H := hA p (hsub hp) hp₁ hpε hp₂ hgeom ρ κ X Y hM₁ hM₂ hμ hν a₁ a₂ ha₁ ha₂ hs₁ hs₂
    hR hW ha hb hQscale hq hq1 hqpow hsmall hbudget hWpow hLoss hj₁ hj₂ hApos hBpos Cnamed hH
  dsimp only at H
  let sym := fun x:E×E=>a₁ (x.1,w₀ (shellCellFrame p x))*star (a₂ (x.2,w₀ (shellCellFrame p x)))
  have hI : (∫⁻ r in Icc (R/2) (2*R), ‖shellPhysicalTargetAggregate μ ν
      (fun x=>D (shellCellFrame p x)) sym n ((p.1*p.2.1)⁻¹) r‖ₑ^2)=
      (∫⁻ r in Icc (R/2) (2*R), ‖shellPhysicalTargetAggregate μ ν
      (fun x=>D' (shellCellFrame p x)) sym n ((p.1*p.2.1)⁻¹) r‖ₑ^2) := by
    apply lintegral_congr
    intro r
    exact congrArg (fun z:ℂ=>‖z‖ₑ^2)
      (shellPhysicalTargetAggregate_congr_distance μ ν _ _ hEq sym n ((p.1*p.2.1)⁻¹) r)
  exact (congrArg (fun z:ℝ≥0∞=>ENNReal.ofReal ((p.1*p.2.1)⁻¹)⁻¹*z) hI).symm.le.trans H
end
end Falconer
