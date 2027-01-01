import Falconer.ActualLowNamedHighEnergyBridge
open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- A's genuine physical shell estimate applies directly to the high
dyadic band in the original low-state positive Fourier law. The 2^a
factor is identical, and the band uses the same stationary masks and
original parent class measure. -/
theorem actualLowNamed_highBand_of_A {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t i n : ℕ) (M : ℝ) (hM : 0 < M)
    (D : E×E→ℝ) (hD : Measurable D) (dmin : ℝ) (hdmin : 0 < dmin)
    (hsep : ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q,dmin≤(2:ℝ)^a*D (xy.1,xy.2))
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : E×E→DirectionSphere E) (hw : Measurable w)
    (V H : ℝ) (hV : 0 < V) (hH : 0≤H)
    (hA : ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc (V/2) (2*V),
      ‖shellPhysicalTargetAggregate (shellModelMeasure ρ (SuffixParent b o C₀ P) M)
        (shellModelMeasure ρ (SuffixParent b o C₀ Q) M) D
        (fun z => (actualLowPhysicalPairMask N b o C₀ A q a t i F pole w z:ℂ)) n ((2:ℝ)^a) r‖ₑ^2)
        ≤ ENNReal.ofReal H) :
    let X := SuffixParent b o C₀ P
    let Y := SuffixParent b o C₀ Q
    let μ := ρ.comap ((↑):X→E)
    let ν := ρ.comap ((↑):Y→E)
    let D' := fun xy : X×Y=>D (xy.1,xy.2)
    let w' := fun xy : X×Y=>w (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w')
    ((2:ℝ)^a)⁻¹*(∫ r in (V/2)..V,lowDistanceEnergy m D' r)≤H := by
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  let D' := fun xy : X×Y=>D (xy.1,xy.2)
  let w' := fun xy : X×Y=>w (xy.1,xy.2)
  let wgt := actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w'
  let m := (μ.prod ν).withDensity wgt
  let B := actualLowPhysicalPairMask N b o C₀ A q a t i F pole w
  let target := shellPhysicalTargetAggregate (shellModelMeasure ρ X M) (shellModelMeasure ρ Y M)
    D (fun z=>(B z:ℂ)) n ((2:ℝ)^a)
  have heq (r : ℝ) : lowDistanceEnergy m D' r=‖target r‖^2 :=
    actualLowNamedEnergy_eq_A (N:=N) b o C₀ P Q ρ A q a t i n M hM D hD dmin hdmin hsep F pole w hw r
  have hr (r : ℝ) : ‖lowDistanceEnergy m D' r‖ₑ=‖target r‖ₑ^2 := by
    rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (lowDistanceEnergy_nonneg m D' r),heq,
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  have hnn : 0≤∫ r in Ioc (V/2) V, lowDistanceEnergy m D' r :=
    integral_nonneg (fun r=>lowDistanceEnergy_nonneg m D' r)
  have hlin := enorm_integral_le_lintegral_enorm (μ:=volume.restrict (Ioc (V/2) V)) (lowDistanceEnergy m D')
  rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg hnn] at hlin
  simp_rw [hr] at hlin
  have hinc : Ioc (V/2) V ⊆ Icc (V/2) (2*V) := by
    intro x hx
    exact ⟨hx.1.le,hx.2.trans (by linarith)⟩
  have hlarge := hlin.trans (lintegral_mono' (Measure.restrict_mono hinc le_rfl) (le_refl _))
  apply (ENNReal.ofReal_le_ofReal_iff hH).mp
  rw [ENNReal.ofReal_mul (by positivity),intervalIntegral.integral_of_le (by linarith)]
  exact (mul_le_mul_left' hlarge _).trans hA
end
end Falconer
