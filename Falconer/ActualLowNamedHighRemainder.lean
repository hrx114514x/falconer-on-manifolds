import Falconer.ActualLowNamedNormalizedABridge
open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Every remaining dyadic high band of the named positive state can
be estimated by the genuine normalized A shell. The conclusion sums
only the supplied A estimates, with no new model normalization or
loss between the physical and normalized coordinates. -/
theorem actualLowNamed_highRemainder_of_normalizedA {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t v i n : ℕ) (hvt : v≤t) (M : ℝ) (hM : 0 < M)
    (D : E×E→ℝ) (hD : Measurable D) (dmin : ℝ) (hdmin : 0 < dmin)
    (hsep : ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q,dmin≤(2:ℝ)^a*D (xy.1,xy.2))
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : E×E→DirectionSphere E) (hw : Measurable w)
    (p : ℝ×ℝ×E×E) (h₁ : p.1≠0) (h₂ : p.2.1≠0)
    (hscale : (p.1*p.2.1)⁻¹=(2:ℝ)^a)
    (Dframe : FixedFrameMorseParameter E→ℝ) (hDf : Measurable Dframe)
    (w₀ : FixedFrameMorseParameter E→E) (hw₀ : Measurable w₀)
    (hgeom : ∀ x∈SuffixParent b o C₀ P, ∀ y∈SuffixParent b o C₀ Q,
      let r := shellCellFrame p ((actualLowPhysicalLeftCoord p h₁ h₂).symm x,(actualLowPhysicalRightCoord p h₁ h₂).symm y)
      Dframe r=D (x,y) ∧ w₀ r=(w (x,y):E))
    (H : ℕ→ℝ) (hH : ∀ j∈Finset.Ico v t,0≤H j)
    (hA : ∀ j∈Finset.Ico v t,
      let X := SuffixParent b o C₀ P
      let Y := SuffixParent b o C₀ Q
      let L := actualLowPhysicalLeftCoord p h₁ h₂
      let R := actualLowPhysicalRightCoord p h₁ h₂
      let μ := (shellModelMeasure ρ X M).map L.symm
      let ν := (shellModelMeasure ρ Y M).map R.symm
      let a₁ := fun z : E×E => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (L z.1,z.2):ℂ)
      let a₂ := fun z : E×E => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (R z.1,z.2):ℂ)
      ENNReal.ofReal (((p.1*p.2.1)⁻¹)⁻¹)*(∫⁻ r in Icc (((2:ℝ)^(j+1))/2) (2*((2:ℝ)^(j+1))),
        ‖shellPhysicalTargetAggregate μ ν (fun z => Dframe (shellCellFrame p z))
          (fun z => a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z))))
          n ((p.1*p.2.1)⁻¹) r‖ₑ^2) ≤ ENNReal.ofReal (H j)) :
    let X := SuffixParent b o C₀ P
    let Y := SuffixParent b o C₀ Q
    let μ := ρ.comap ((↑):X→E)
    let ν := ρ.comap ((↑):Y→E)
    let D' := fun xy : X×Y=>D (xy.1,xy.2)
    let w' := fun xy : X×Y=>w (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w')
    ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r)≤∑ j∈Finset.Ico v t,H j := by
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  let D' := fun xy : X×Y=>D (xy.1,xy.2)
  let w' := fun xy : X×Y=>w (xy.1,xy.2)
  let wgt := actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w'
  let m := (μ.prod ν).withDensity wgt
  let W := ENNReal.ofReal (dmin^(-(n:ℝ)/2)/M^2)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  have hD' : Measurable D' := hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  have hm : m≤W • (μ.prod ν) := by
    change (μ.prod ν).withDensity wgt≤_
    rw [←withDensity_const]
    apply withDensity_mono
    apply Eventually.of_forall
    intro z
    have hu := actualLowOriginalDensity_nested_bound A q a t t i n (le_refl t) M hM D' dmin hdmin
      hsep F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w' z
    refine hu.trans ?_
    by_cases hz:z∈actualSuffixTestRelation A q a t (i+1) F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w'
    · rw [indicator_of_mem hz]
    · simp [hz]
  haveI : IsFiniteMeasure (W • (μ.prod ν)) := ⟨by
    rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  let target := shellPhysicalTargetAggregate (shellModelMeasure ρ X M) (shellModelMeasure ρ Y M) D
    (fun z=>(actualLowPhysicalPairMask N b o C₀ A q a t i F pole w z:ℂ)) n ((2:ℝ)^a)
  have hi (c d : ℝ) : IntervalIntegrable (lowDistanceEnergy m D') volume c d :=
    (continuous_lowDistanceEnergy m D' hD').intervalIntegrable c d
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (μ:=volume) (a:=fun j=>(2:ℝ)^j) (f:=lowDistanceEnergy m D') hvt (fun j _=>hi _ _)
  dsimp only at hsum
  change ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r)≤_
  rw [←hsum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hA' := hA j hj
  dsimp only at hA'
  have heq (r : ℝ) := actualLowNamedTarget_eq_normalizedA (N:=N) b o C₀ P Q ρ A q a t i n M D hD F pole w hw p h₁ h₂ hscale Dframe hDf w₀ hw₀ hgeom r
  dsimp only at heq
  have hAphys : ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc (((2:ℝ)^(j+1))/2) (2*((2:ℝ)^(j+1))),‖target r‖ₑ^2) ≤ ENNReal.ofReal (H j) := by
    calc
      _ = _ := by
        rw [←hscale]
        apply congrArg (fun x=>ENNReal.ofReal (((p.1*p.2.1)⁻¹)⁻¹)*x)
        apply lintegral_congr
        intro r
        change ‖target r‖ₑ^2 = _
        rw [show (2:ℝ)^a=(p.1*p.2.1)⁻¹ from hscale.symm] at heq
        -- unfold only the ambient target and use the pointwise identity
        simpa only [target,hscale] using congrArg (fun z : ℂ=>‖z‖ₑ^2) (actualLowNamedTarget_eq_normalizedA (N:=N) b o C₀ P Q ρ A q a t i n M D hD F pole w hw p h₁ h₂ hscale Dframe hDf w₀ hw₀ hgeom r)
      _ ≤ _ := hA'
  have hband := actualLowNamed_highBand_of_A (N:=N) b o C₀ P Q ρ A q a t i n M hM D hD dmin hdmin hsep F pole w hw
    ((2:ℝ)^(j+1)) (H j) (by positivity) (hH j hj) hAphys
  dsimp only at hband
  have hh : (2:ℝ)^(j+1)/2=(2:ℝ)^j := by rw [pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0)]
  rw [hh] at hband
  exact hband
end
end Falconer
