import Falconer.ActualLowNamedStop
open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
/-- Exact finite dyadic splitting of one positive Fourier law; the
remaining high band is not replaced or deleted. -/
theorem lowDistanceEnergy_dyadic_split {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : X→ℝ) (hD : Measurable D)
    {a b t : ℕ} (hab : a≤b) (hbt : b≤t) :
    ((2:ℝ)^a)⁻¹*(∫ r in (0:ℝ)..((2:ℝ)^t),lowDistanceEnergy μ D r) =
      ((2:ℝ)^a)⁻¹*(∫ r in (0:ℝ)..((2:ℝ)^a),lowDistanceEnergy μ D r)+
      (∑ j∈Finset.Ico a b,((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^(j+1)/2)..((2:ℝ)^(j+1)),lowDistanceEnergy μ D r))+
      ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^b)..((2:ℝ)^t),lowDistanceEnergy μ D r) := by
  have hi (c d : ℝ) : IntervalIntegrable (lowDistanceEnergy μ D) volume c d := (continuous_lowDistanceEnergy μ D hD).intervalIntegrable c d
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (μ := volume) (a:=fun j=>(2:ℝ)^j) (f:=lowDistanceEnergy μ D) hab (fun k _=>hi _ _)
  have he (j : ℕ) : (2:ℝ)^(j+1)/2=(2:ℝ)^j := by rw [pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0)]
  simp_rw [he]
  rw [←Finset.mul_sum]
  dsimp only at hsum
  rw [hsum]
  rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    ←mul_add,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Complete low-frequency named state transition up to the explicit
remaining high-frequency band. Every original coarse D-child uses
the same model M and fixed Ctest, and the low part has no new profile
loss. The original mask-weighted law stays unchanged in the high
remainder (to which the actual A/B route applies). -/
theorem actual_low_named_transition :
    ∃ Cstar : ℝ, 0≤Cstar ∧ ∀ {d N : ℕ} [Nontrivial E]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t v i n : ℕ) (hav : a≤v) (hvt : v≤t)
    (M : ℝ) (hM : 0 < M) (D : E×E→ℝ) (hD : Measurable D)
    (dmin dmax : ℝ) (hdmin : 0 < dmin) (hdmax : 0 < dmax)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : SuffixParent b o C₀ P×SuffixParent b o C₀ Q→DirectionSphere E)
    (hsep : ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q,
      dmin≤(2:ℝ)^a*D (xy.1,xy.2) ∧ (2:ℝ)^a*D (xy.1,xy.2)≤dmax)
    (hG : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w))
    (hG' : ∀ j,MeasurableSet (actualSuffixTestRelation A q a j (i+1) F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w))
    (Ctest : ℝ) (hCtest : 2*Real.pi≤Ctest)
    (K₁ K₂ : ℝ) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hMass₁ : ρ.real (SuffixParent b o C₀ P)≤M*K₁)
    (hMass₂ : ρ.real (SuffixParent b o C₀ Q)≤M*K₂),
    let μ := ρ.comap ((↑):SuffixParent b o C₀ P→E)
    let ν := ρ.comap ((↑):SuffixParent b o C₀ Q→E)
    let D' := fun xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q=>D (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w)
    suffixNamedD (N:=N) A q a t i b o C₀ P Q F w D ρ Ctest M ≤
      (2*Ctest/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2))*
      ((dmin^(-(n:ℝ)/2)*K₁*K₂)^2+
        Cstar*(dmin^(-(n:ℝ)/2))^2*
          (∑ j∈Finset.Ico a v,suffixNamedD (N:=N) A q a (j+1) (i+1) b o C₀ P Q F w D ρ Ctest M)+
        ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r)) := by
  obtain ⟨Cstar,hCstar,HC⟩ := actual_low_named_shell (E:=E)
  refine ⟨Cstar,hCstar,?_⟩
  intro d N instE b o C₀ P Q ρ instρ A q a t v i n hav hvt M hM D hD dmin dmax hdmin hdmax F pole w hsep hG hG' Ctest hCtest K₁ K₂ hK₁ hK₂ hMass₁ hMass₂
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  let D' := fun xy : X×Y=>D (xy.1,xy.2)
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
      (fun p=>(hsep p).1) F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w p
    refine hu.trans ?_
    by_cases hp:p∈actualSuffixTestRelation A q a t (i+1) F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
    · rw [indicator_of_mem hp]
    · simp [hp]
  haveI : IsFiniteMeasure (W • (μ.prod ν)) := ⟨by
    rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  have hpar := actual_low_named_parent b o C₀ P Q ρ A q a t i n (hav.trans hvt) M hM D hD dmin dmax hdmin hdmax F pole w hsep hG Ctest hCtest
  have hstop := actual_low_named_stop (N:=N) b o C₀ P Q ρ A q a t i n M hM D hD dmin hdmin F pole w
    (fun p=>(hsep p).1) K₁ K₂ hK₁ hK₂ hMass₁ hMass₂
  have hlow (j : ℕ) (hj : j∈Finset.Ico a v) :
      ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^(j+1)/2)..((2:ℝ)^(j+1)),lowDistanceEnergy m D' r) ≤
      Cstar*qD^2*suffixNamedD (N:=N) A q a (j+1) (i+1) b o C₀ P Q F w D ρ Ctest M :=
    HC b o C₀ P Q ρ A q a t (j+1) i n
      (by have h := Finset.mem_Ico.mp hj; omega) (by have h := Finset.mem_Ico.mp hj; omega)
      M hM D hD dmin hdmin F pole w (fun p=>(hsep p).1) (hG' (j+1)) Ctest hCtest
  dsimp only at hpar
  rw [mul_assoc] at hpar
  have hCt : 0≤Ctest := (by positivity : 0≤2*Real.pi).trans hCtest
  refine hpar.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [lowDistanceEnergy_dyadic_split m D' hD' hav hvt]
  apply add_le_add_right
  apply add_le_add hstop
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hlow
end
end Falconer
