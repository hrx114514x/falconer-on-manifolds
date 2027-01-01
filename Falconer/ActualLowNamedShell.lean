import Falconer.ActualSuffixNamedState
import Falconer.ActualLowMaskedShellKernel
import Falconer.ActualLowFullMask
open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The fixed full-list positive normalized stationary weight. The
distance is the same original D, with physical base P=2^a; its two
endpoint masks use the entire descriptor list and original leaf anchors. -/
def actualLowOriginalDensity {X Y : Type*} {d N : ℕ}
    (A : ℕ→ℝ) (q a t i n : ℕ) (M : ℝ) (D : X×Y→ℝ)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (pole : DirectionSphere E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (p : X×Y) : ℝ≥0∞ :=
  ENNReal.ofReal ((((2:ℝ)^a*D p)^(-(n:ℝ)/2))*actualLowFullMask A q a t i F pole leafX leafY w p/M^2)

/-- The actual full-list symbol's support shrinks into every descendant
named test relation with one buffer. Its weight never exceeds the
fixed distance prefactor divided by the same model mass squared. -/
theorem actualLowOriginalDensity_nested_bound {X Y : Type*} {d N : ℕ}
    (A : ℕ→ℝ) (q a t v i n : ℕ) (hvt : v≤t)
    (M : ℝ) (hM : 0 < M) (D : X×Y→ℝ) (dmin : ℝ) (hdmin : 0 < dmin)
    (hD : ∀ p,dmin≤(2:ℝ)^a*D p)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (pole : DirectionSphere E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (p : X×Y) :
    actualLowOriginalDensity A q a t i n M D F pole leafX leafY w p ≤
      (actualSuffixTestRelation A q a v (i+1) F leafX leafY w).indicator
        (fun _=>ENNReal.ofReal (dmin^(-(n:ℝ)/2)/M^2)) p := by
  by_cases hp : p∈actualSuffixTestRelation A q a v (i+1) F leafX leafY w
  · rw [indicator_of_mem hp]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (sq_nonneg M)
    have hpow : ((2:ℝ)^a*D p)^(-(n:ℝ)/2)≤dmin^(-(n:ℝ)/2) :=
      Real.rpow_le_rpow_of_nonpos hdmin (hD p) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (hdmin.le.trans (hD p)) _)
      (actualLowFullMask_bounds A q a t i F pole leafX leafY w p).2).trans hpow
  · rw [indicator_of_not_mem hp]
    have hm : actualLowFullMask A q a t i F pole leafX leafY w p=0 := by
      exact Classical.byContradiction (fun hn => hp (actualLowFullMask_nested_support A q a t v i hvt F pole leafX leafY w p hn))
    simp [actualLowOriginalDensity,hm]
/-- At a tested pair the actual masks plateau exactly and the fixed
separated distance weight is bounded below. -/
theorem actualLowOriginalDensity_plateau_bound {X Y : Type*} {d N : ℕ} [Nontrivial E]
    (A : ℕ→ℝ) (q a t i n : ℕ) (M : ℝ) (hM : 0 < M)
    (D : X×Y→ℝ) (dmax : ℝ) (hdmax : 0 < dmax)
    (hD : ∀ p,0<(2:ℝ)^a*D p ∧ (2:ℝ)^a*D p≤dmax)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (pole : DirectionSphere E)
    (leafX : X→FrostmanCube.GridLeaf d N) (leafY : Y→FrostmanCube.GridLeaf d N)
    (w : X×Y→DirectionSphere E) (p : X×Y)
    (hp : p∈actualSuffixTestRelation A q a t i F leafX leafY w) :
    ENNReal.ofReal (dmax^(-(n:ℝ)/2)/M^2) ≤
      actualLowOriginalDensity A q a t i n M D F pole leafX leafY w p := by
  unfold actualLowOriginalDensity
  rw [actualLowFullMask_plateau A q a t i F pole leafX leafY w p hp,mul_one]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg M)
  exact Real.rpow_le_rpow_of_nonpos (hD p).1 (hD p).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])

/-- Low frequency shell contribution for the named positive state,
using the exact original normalized full-list law and the same Ctest.
The original class measure and model M are never replaced. -/
theorem actual_low_named_shell
    : ∃ Cstar : ℝ, 0≤Cstar ∧ ∀ {d N : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t v i n : ℕ) (hav : a≤v) (hvt : v≤t)
    (M : ℝ) (hM : 0 < M) (D : E×E→ℝ) (hD : Measurable D)
    (dmin : ℝ) (hdmin : 0 < dmin)
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E)
    (w : SuffixParent b o C₀ P×SuffixParent b o C₀ Q→DirectionSphere E)
    (hsep : ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q,dmin≤(2:ℝ)^a*D (xy.1,xy.2))
    (hG : MeasurableSet (actualSuffixTestRelation A q a v (i+1) F
      (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w))
    (Ctest : ℝ) (hCtest : 2*Real.pi≤Ctest),
    let μ := ρ.comap ((↑):SuffixParent b o C₀ P→E)
    let ν := ρ.comap ((↑):SuffixParent b o C₀ Q→E)
    let D' := fun xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q => D (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole
        (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w)
    ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v / 2)..((2:ℝ)^v),lowDistanceEnergy m D' r) ≤
      Cstar*(dmin^(-(n:ℝ)/2))^2*suffixNamedD (N:=N) A q a v (i+1) b o C₀ P Q F w D ρ Ctest M := by
  obtain ⟨C,hC,HC⟩ := actual_low_masked_shell_kernel
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro d N b o C₀ P Q ρ iρ A q a t v i n hav hvt M hM D hD dmin hdmin F pole w hsep hG Ctest hCtest
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  let D' := fun xy : X×Y => D (xy.1,xy.2)
  have hD' : Measurable D' := hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  let G := actualSuffixTestRelation A q a v (i+1) F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
  let qD := dmin^(-(n:ℝ)/2)
  let wgt := actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
  let m := (μ.prod ν).withDensity wgt
  let law := ((μ.prod ν).restrict G).map D'
  have hρw : ∀ᵐ p ∂μ.prod ν,wgt p≤G.indicator (fun _=>ENNReal.ofReal (qD/M^2)) p :=
    Eventually.of_forall (actualLowOriginalDensity_nested_bound A q a t v i n hvt M hM D' dmin hdmin hsep F pole _ _ w)
  have hupper := HC (μ.prod ν) D' hD' G hG wgt (ENNReal.ofReal (qD/M^2)) ENNReal.ofReal_lt_top hρw
    ((2:ℝ)^v/2) ((2:ℝ)^v) (by positivity) (by linarith [show (0:ℝ)<(2:ℝ)^v by positivity]) (by positivity)
  dsimp only at hupper
  have he : ((2:ℝ)^v)⁻¹=(2:ℝ)^(-(v:ℝ)) := by rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
  rw [he] at hupper
  have hmono : (law.prod law) (collision ((2:ℝ)^(-(v:ℝ))) (2*Real.pi) 0) ≤
      (law.prod law) (collision ((2:ℝ)^(-(v:ℝ))) Ctest 0) := by
    apply measure_mono
    intro p hp
    change |p.1-p.2-0|≤(2*Real.pi)*(2:ℝ)^(-(v:ℝ)) at hp
    change |p.1-p.2-0|≤Ctest*(2:ℝ)^(-(v:ℝ))
    exact hp.trans (mul_le_mul_of_nonneg_right hCtest (by positivity))
  have hrfin : ENNReal.ofReal ((2:ℝ)^v)*C*(ENNReal.ofReal (qD/M^2))^2*
      (law.prod law) (collision ((2:ℝ)^(-(v:ℝ))) Ctest 0) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (measure_lt_top _ _)
  have hreal := ENNReal.toReal_mono hrfin.ne
    (hupper.trans (mul_le_mul_left' hmono _))
  rw [ENNReal.toReal_ofReal (by
    apply intervalIntegral.integral_nonneg
    · linarith [show (0:ℝ)<(2:ℝ)^v by positivity]
    · exact fun r _=>lowDistanceEnergy_nonneg m D' r),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity : 0≤qD/M^2)] at hreal
  change ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v / 2)..((2:ℝ)^v),lowDistanceEnergy m D' r) ≤ _
  calc
    _ ≤ ((2:ℝ)^a)⁻¹*((2:ℝ)^v*C.toReal*(qD/M^2)^2*
      ((law.prod law) (collision ((2:ℝ)^(-(v:ℝ))) Ctest 0)).toReal) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by
      unfold suffixNamedD
      dsimp only
      change _ = C.toReal*qD^2*((2:ℝ)^(v-a)*(M^4)⁻¹*((law.prod law) (collision ((2:ℝ)^(-(v:ℝ))) Ctest 0)).toReal)
      have hh : (2:ℝ)^v=(2:ℝ)^a*(2:ℝ)^(v-a) := by rw [←pow_add,Nat.add_sub_of_le hav]
      rw [hh]
      field_simp
      ring
end
end Falconer
