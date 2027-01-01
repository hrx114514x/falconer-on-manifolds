import Falconer.ActualLowNamedParent
import Falconer.ActualShellPositiveLaw
open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
theorem lowDistanceEnergy_baseband {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : X→ℝ) (hD : Measurable D)
    (B : ℝ) (hB : 0 < B) :
    B⁻¹*(∫ r in (0:ℝ)..B,lowDistanceEnergy μ D r)≤(μ.real univ)^2 := by
  have hpoint (r : ℝ) : lowDistanceEnergy μ D r ≤ (μ.real univ)^2 := by
    rw [←shell_distance_fourier_norm_sq μ D hD r]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simpa only [one_mul] using norm_integral_le_of_norm_le_const (μ:=μ) (C:=1)
      (Eventually.of_forall (fun z=> (norm_realPhaseExp r (D z)).le))
  have hi : IntervalIntegrable (lowDistanceEnergy μ D) volume 0 B :=
    (continuous_lowDistanceEnergy μ D hD).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on hB.le hi (intervalIntegrable_const (c:=(μ.real univ)^2)) (fun r _=>hpoint r)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  calc
    _ ≤ B⁻¹*(B*(μ.real univ)^2) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ hB.ne',one_mul]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Stopping term of the actual low-frequency reduction, with the
original class model-mass upper bounds and uniform scaled-distance
weight. No Fourier or angular estimate is used at frequencies ≤2^a. -/
theorem actual_low_named_stop {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t i n : ℕ)
    (M : ℝ) (hM : 0 < M) (D : E×E→ℝ) (hD : Measurable D)
    (dmin : ℝ) (hdmin : 0 < dmin)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : SuffixParent b o C₀ P×SuffixParent b o C₀ Q→DirectionSphere E)
    (hsep : ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q,dmin≤(2:ℝ)^a*D (xy.1,xy.2))
    (K₁ K₂ : ℝ) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hMass₁ : ρ.real (SuffixParent b o C₀ P)≤M*K₁)
    (hMass₂ : ρ.real (SuffixParent b o C₀ Q)≤M*K₂) :
    let μ := ρ.comap ((↑):SuffixParent b o C₀ P→E)
    let ν := ρ.comap ((↑):SuffixParent b o C₀ Q→E)
    let D' := fun xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q=>D (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole
        (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w)
    ((2:ℝ)^a)⁻¹*(∫ r in (0:ℝ)..((2:ℝ)^a),lowDistanceEnergy m D' r) ≤
      (dmin^(-(n:ℝ)/2)*K₁*K₂)^2 := by
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  let D' := fun xy : X×Y => D (xy.1,xy.2)
  have hD' : Measurable D' := hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  let wgt := actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
  let m := (μ.prod ν).withDensity wgt
  let qD := dmin^(-(n:ℝ)/2)
  let W := ENNReal.ofReal (qD/M^2)
  have hm : m≤W • (μ.prod ν) := by
    change (μ.prod ν).withDensity wgt≤_
    rw [←withDensity_const]
    apply withDensity_mono
    apply Eventually.of_forall
    intro p
    have hu := actualLowOriginalDensity_nested_bound A q a t t i n (le_refl t) M hM D' dmin hdmin
      hsep F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w p
    refine hu.trans ?_
    by_cases hp:p∈actualSuffixTestRelation A q a t (i+1) F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
    · rw [indicator_of_mem hp]
    · simp [hp]
  haveI : IsFiniteMeasure (W • (μ.prod ν)) := ⟨by
    rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  have hμ : μ.real univ=ρ.real X := by
    unfold Measure.real
    change (ρ.comap ((↑):X→E) univ).toReal=_
    rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _),Subtype.coe_image_univ]
  have hν : ν.real univ=ρ.real Y := by
    unfold Measure.real
    change (ρ.comap ((↑):Y→E) univ).toReal=_
    rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _),Subtype.coe_image_univ]
  have hmass := ENNReal.toReal_mono (measure_ne_top (W • (μ.prod ν)) univ) (hm univ)
  rw [Measure.smul_apply,smul_eq_mul,←Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul] at hmass
  rw [Set.univ_prod_univ] at hmass
  change m.real univ≤W.toReal*(μ.real univ*ν.real univ) at hmass
  rw [show W.toReal=qD/M^2 by exact ENNReal.toReal_ofReal (by positivity), hμ,hν] at hmass
  have hmass' : m.real univ≤qD*K₁*K₂ := by
    calc
      _ ≤ qD/M^2*(ρ.real X*ρ.real Y) := hmass
      _ ≤ qD/M^2*((M*K₁)*(M*K₂)) := by gcongr
      _ = _ := by field_simp [hM.ne']; ring
  exact (lowDistanceEnergy_baseband m D' hD' ((2:ℝ)^a) (by positivity)).trans
    (pow_le_pow_left₀ (by positivity) hmass' 2)
end
end Falconer
