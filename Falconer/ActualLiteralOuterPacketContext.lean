import Falconer.ActualLiteralOuterClassGeometryPacket
import Falconer.ActualLiteralOuterUniformClassShell
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {d N:ℕ}

/-- The exact context for every actual original selected class; the
law, model mass, centered profile and full test family are the ones
already constructed by the original class packet. -/
def actualLiteralOuterClassContext
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d) (μ:Measure E)
    (P:ActualLiteralOuterClasses E d N) (t:List ℕ)
    (F:FullAnchorTests (SuffixAnchorIndex d) E) (q s:ℕ) (pole:DirectionSphere E)
    (D Φ:E×E→ℝ) (w:E×E→DirectionSphere E) (cutoff:ℝ) :
    ActualLiteralNamedContext E d N :=
  ⟨b,o,C,chargedOriginalClassLaw μ (P.X t),actualDyadicCenteredProfile N d (P.m t),
    q,s,F,pole,D,Φ,w,cutoff,actualDyadicModelMass N (P.m t)⟩

/-- Original class support, mass profiles and occupied lower bounds
supply the exact required A+B class premises. -/
theorem actualLiteral_outer_class_context_data
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d) (μ:Measure E)
    (P:ActualLiteralOuterClasses E d N) (t:List ℕ)
    (F:FullAnchorTests (SuffixAnchorIndex d) E) (q s:ℕ) (pole:DirectionSphere E)
    (D Φ:E×E→ℝ) (w:E×E→DirectionSphere E) (cutoff frost err lam κ:ℝ)
    (hGood:P.Good b o C μ frost err lam κ) (ht:t∈P.ids) (herr:0≤err) :
    let ctx := actualLiteralOuterClassContext b o C μ P t F q s pole D Φ w cutoff
    IsProbabilityMeasure ctx.measure ∧ P.m t 0=0 ∧
    (∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport b o C (P.leaves t)) ∧
    ENNReal.ofReal (((2:ℝ)^N)^(-err))≤ctx.measure (SuffixParent b o C []) ∧
    (∀ a≤N,∀ l:bCanonicalOccupiedPrefixes (P.leaves t) a,
      ENNReal.ofReal (((2:ℝ)^N)^(-P.m t a-err))≤ctx.measure (SuffixParent b o C l.val)) ∧
    ∀ a≤N,∀ l:List (Fin d→Bool),l.length=a→
      ctx.measure (SuffixParent b o C l)≤ENNReal.ofReal (((2:ℝ)^N)^(-P.m t a+err)) := by
  dsimp only
  obtain ⟨_,_,_,hClass⟩ := hGood
  obtain ⟨_,_,_,_,_,hProb,hAE,hUpper,hLower,hM,_,_,_⟩ := hClass t ht
  let ρ := chargedOriginalClassLaw μ (P.X t)
  letI : IsProbabilityMeasure ρ := hProb
  have hRoot : ρ (SuffixParent b o C [])=1 := by
    have hev : (SuffixParent b o C []) =ᵐ[ρ] (univ:Set E) := by
      filter_upwards [hAE] with x hx
      change (x∈SuffixParent b o C [])=(x∈(univ:Set E))
      simp [(literalCanonicalClassSupport_root b o C (P.leaves t) x hx).2]
    rw [measure_congr hev,measure_univ]
  refine ⟨hProb,hM.1,hAE,?_,?_,hUpper⟩
  · change ENNReal.ofReal (((2:ℝ)^N)^(-err))≤ρ (SuffixParent b o C [])
    rw [hRoot,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (show -err≤0 by linarith)).trans_eq (Real.rpow_zero _))
  · intro a ha l
    exact hLower a ha l.val (bCanonicalOccupied_length (P.leaves t) a ha l) (Finset.mem_image.mp l.property)

/-- The actual mixed parallel test at the outer descriptor (c,c,false)
is exactly the true retained geometry test with g=0. No independent
test containment is assumed. -/
theorem actualLiteral_outer_class_full_test
    (P:ActualLiteralOuterClasses E d N) (μ:Measure E)
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (Ψ:ℝ×(E×E)→ℝ) (e:ℝ) (Φ:E×E→ℝ) (err σ J ctest:ℝ)
    (hctest:0<ctest) (loss:ℕ) (F:List ℕ→FullAnchorTests (SuffixAnchorIndex d) E)
    (hTest:ActualLiteralOuterTestsRealization P μ b o C Ψ e Φ (Real.sqrt d*C.side) err σ J ctest hctest loss F)
    (t:List ℕ) (ht:t∈P.ids) (c:ℕ) (hc:c≤N) :
    ∀ l:bCanonicalOccupiedPrefixes (P.leaves t) c,(F t).good 1 ((c,c,false),l.val)⊆
      retainedPhysicalParallelGood Finset.univ Ψ e
        (fun v:bCanonicalOccupiedPrefixes (P.leaves t) c=>e⁻¹ • suffixPhysicalCentre b o (C.descend v.val))
        l (Real.sqrt d*C.side) (directionTestWidth ((2:ℝ)^N) σ J 1 c)
        (actualParallelThreshold ((2:ℝ)^N) σ loss (fun g p=>profileIntervalCost
          (actualDyadicCenteredProfile N d (P.m t)) p g p) 0 c:ℝ≥0∞) := by
  obtain ⟨_,_,HH⟩ := hTest
  obtain ⟨PT,odd,gap,hEq,hPar,_⟩ := HH t ht
  intro l
  rw [hEq]
  change PT.good 1 ((c,c,false),l.val)⊆_
  have H := hPar 1 c 0 hc (Nat.zero_le c) l
  rw [Nat.sub_zero,pow_zero,div_one] at H
  rw [H]
  norm_num

/-- The rectangle's two original real indicators are legal fixed
spatial multipliers in actual outer A; no derivative is applied to
these factors. -/
theorem actualLiteral_outer_rectangle_spatial (S:Set E) (hS:MeasurableSet S) :
    Measurable (S.indicator (fun _=>(1:ℂ))) ∧ ∀ x,‖S.indicator (fun _=>(1:ℂ)) x‖≤1 := by
  refine ⟨measurable_const.indicator hS,?_⟩
  intro x
  by_cases hx:x∈S <;> simp [hx]

theorem actualLiteral_outer_rectangle_symbol
    (N:ℕ) (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (A A':ℕ→ℝ) (q c:ℕ) (F F':FullAnchorTests (SuffixAnchorIndex d) E)
    (pole:DirectionSphere E) (w:E×E→DirectionSphere E) (S T:Set E) (z:E×E) :
      (S.indicator (fun _=>(1:ℂ)) z.1)*star (T.indicator (fun _=>(1:ℂ)) z.2)*
        ((actualOuterPhysicalEndpointMask N b o C A q c 0 F pole (z.1,w z):ℂ)*
          (actualOuterPhysicalEndpointMask N b o C A' q c 0 F' pole (z.2,w z):ℂ))=
      (actualOuterRectangleAmplitude N b o C A A' q c F F' pole w S T z:ℂ) := by
  by_cases hz₁:z.1∈S <;> by_cases hz₂:z.2∈T <;>
    simp [actualOuterRectangleAmplitude,hz₁,hz₂]

/-- Already true original-pair AE geometry survives exactly the two
charged class restrictions, with no change of distance or direction. -/
theorem chargedOriginalClassLaw_prod_ae
    (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (X Y:Set E)
    (hX:0<μ X) (hY:0<ν Y) {p:E×E→Prop} (h:∀ᵐ z ∂μ.prod ν,p z) :
    ∀ᵐ z ∂(chargedOriginalClassLaw μ X).prod (chargedOriginalClassLaw ν Y),p z := by
  have hR : ∀ᵐ z ∂(μ.prod ν).restrict (X×ˢY),p z := ae_restrict_of_ae h
  rw [charged_product_class_factorization μ ν X Y] at hR
  apply (Measure.ae_smul_measure_iff (c:=ENNReal.ofReal (((μ.prod ν) (X×ˢY)).toReal)) _).mp hR
  rw [Measure.prod_prod]
  exact (ENNReal.ofReal_pos.mpr (ENNReal.toReal_pos (mul_ne_zero hX.ne' hY.ne') (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)))).ne'
end
end Falconer
