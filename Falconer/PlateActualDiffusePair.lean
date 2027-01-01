import Falconer.PlateActualParameters
import Falconer.PlateDiffuseInitialActual

/-! The compact initial diffuse estimate on the actual pin and all
rank-k orthogonal projection parameters of a shared Exp/Log collar. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev PlateActualIndex (D : Set E) (k : ℕ) :=
  D × ↥(plateOrthogonalParameter (E:=E) k)

def plateActualDiffuseNormal (D : Set E) (k : ℕ) (p : PlateActualIndex D k) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - p.2.val

def plateActualLog (D : Set E) (k : ℕ) (Log : E × E → E)
    (z : PlateActualIndex D k × E) : E := Log (z.1.1.val,z.2)

def plateActualResidual (D : Set E) (k : ℕ) (Log : E × E → E)
    (z : PlateActualIndex D k × E) : E :=
  plateActualDiffuseNormal D k z.1 (plateActualLog D k Log z)

theorem plateActualNormal_continuous (D : Set E) (k : ℕ) :
    Continuous (plateActualDiffuseNormal D k) :=
  continuous_const.sub (continuous_subtype_val.comp continuous_snd)

theorem plateActualLog_continuousOn (D K : Set E) (k : ℕ) (Log : E × E → E)
    (hLog : ContinuousOn Log (D ×ˢ K)) :
    ContinuousOn (plateActualLog D k Log) (univ ×ˢ K) :=
  hLog.comp ((continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_snd).continuousOn
    (fun z hz => ⟨z.1.1.property,hz.2⟩)

theorem plateActualResidual_continuousOn (D K : Set E) (k : ℕ) (Log : E × E → E)
    (hLog : ContinuousOn Log (D ×ˢ K)) :
    ContinuousOn (plateActualResidual D k Log) (univ ×ˢ K) :=
  ((plateActualNormal_continuous D k).comp continuous_fst).continuousOn.clm_apply
    (plateActualLog_continuousOn D K k Log hLog)

/-- Vanishing of the actual residual on every compact parameter follows
from nullity of each rank-k local Exp patch. -/
theorem plateActualResidual_zero_mass
    (μ : Measure E) (D K : Set E) (k : ℕ) (Exp Log : E × E → E)
    (S T : E → Set E)
    (hK : ∀ x ∈ D, K ⊆ T x)
    (hE : ∀ x ∈ D, MapsTo (fun v => Exp (x,v)) (S x) (T x))
    (hL : ∀ x ∈ D, MapsTo (fun y => Log (x,y)) (T x) (S x))
    (hEL : ∀ x ∈ D, ∀ y ∈ T x, Exp (x, Log (x,y)) = y)
    (hLE : ∀ x ∈ D, ∀ v ∈ S x, Log (x, Exp (x,v)) = v)
    (hdiff : ∀ x ∈ D, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      μ ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    (p : PlateActualIndex D k) :
    μ (K ∩ {y | plateActualResidual D k Log (p,y) = 0}) = 0 := by
  let x : E := p.1.val
  have hx : x ∈ D := p.1.property
  have hzero := plateOrthogonalParameter_zero_mass μ
    (fun v => Exp (x,v)) (fun y => Log (x,y)) (S x) (T x)
    (hE x hx) (hL x hx) (hEL x hx) (hLE x hx) k p.2.val p.2.property (hdiff x hx)
  apply le_antisymm ?_ bot_le
  change μ (K ∩ {y | plateActualResidual D k Log (p,y) = 0}) ≤ 0
  rw [← hzero]
  apply measure_mono
  rintro y ⟨hy,hy0⟩
  refine ⟨hK x hx hy,?_⟩
  have he : Log (x,y) - p.2.val (Log (x,y)) = 0 := hy0
  exact norm_eq_zero.mpr he

/-- One late depth controls every actual directional band of every
rank-k plane, with all band masses measured against the original law. -/
theorem plateActualDiffuse_direction_small
    (μ : Measure E) [IsFiniteMeasure μ] (D K : Set E)
    (hD : IsCompact D) (hKc : IsCompact K) (k : ℕ) (Exp Log : E × E → E)
    (S T : E → Set E)
    (hLog : ContinuousOn Log (D ×ˢ K))
    (hpos : ∀ x ∈ D, ∀ y ∈ K, Log (x,y) ≠ 0)
    (hK : ∀ x ∈ D, K ⊆ T x)
    (hE : ∀ x ∈ D, MapsTo (fun v => Exp (x,v)) (S x) (T x))
    (hL : ∀ x ∈ D, MapsTo (fun y => Log (x,y)) (T x) (S x))
    (hEL : ∀ x ∈ D, ∀ y ∈ T x, Exp (x, Log (x,y)) = y)
    (hLE : ∀ x ∈ D, ∀ v ∈ S x, Log (x, Exp (x,v)) = v)
    (hdiff : ∀ x ∈ D, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      μ ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    {ε : ℝ≥0∞} (he : 0 < ε) {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ D, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      μ (K ∩ {y | ‖(‖Log (x,y)‖⁻¹ • Log (x,y)) -
        (H.orthogonalProjection (‖Log (x,y)‖⁻¹ • Log (x,y)) : E)‖ ≤ A * (2 : ℝ)^(-α*j)}) < ε := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  letI : CompactSpace ↥(plateOrthogonalParameter (E:=E) k) :=
    isCompact_iff_compactSpace.mp (plateOrthogonalParameter_compact k)
  obtain ⟨N,hN⟩ := plateDiffuse_actual_direction_small μ K hKc
    (plateActualLog D k Log) (plateActualDiffuseNormal D k)
    (plateActualLog_continuousOn D K k Log hLog) (plateActualNormal_continuous D k)
    (fun p y hy => hpos p.1.val p.1.property y hy)
    (plateActualResidual_zero_mass μ D K k Exp Log S T hK hE hL hEL hLE hdiff)
    he hA hα
  refine ⟨N,fun j hj x hx H hH => ?_⟩
  let Q := H.subtypeL.comp H.orthogonalProjection
  have hQ : Q ∈ plateOrthogonalParameter k := by
    rw [← hH]
    exact plateOrthogonalParameter_contains H
  let p : PlateActualIndex D k := (⟨x,hx⟩,⟨Q,hQ⟩)
  simpa only [plateActualLog,plateActualDiffuseNormal,p,Q,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply]
    using hN j hj p

/-- Actual two-orientation initial budget, with no separate compactness
or residual-null assumptions. The two original measures are never
conditioned. The transverse and geometric-tail payments are retained. -/
theorem plateActualDiffusePair_choose_budget
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D K : Set E) (hD : IsCompact D) (hKc : IsCompact K)
    (k : ℕ) (Exp Log : E × E → E) (S T : E → Set E)
    (hLog : ContinuousOn Log (D ×ˢ K))
    (hLog' : ContinuousOn Log (K ×ˢ D))
    (hKT : ∀ x ∈ D, K ⊆ T x) (hDT : ∀ x ∈ K, D ⊆ T x)
    (hE : ∀ x ∈ D ∪ K, MapsTo (fun v => Exp (x,v)) (S x) (T x))
    (hL : ∀ x ∈ D ∪ K, MapsTo (fun y => Log (x,y)) (T x) (S x))
    (hEL : ∀ x ∈ D ∪ K, ∀ y ∈ T x, Exp (x, Log (x,y)) = y)
    (hLE : ∀ x ∈ D ∪ K, ∀ v ∈ S x, Log (x, Exp (x,v)) = v)
    (hdiff : ∀ x ∈ D, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      μ ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    (hdiff' : ∀ x ∈ K, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      ν ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    {A B α β : ℝ} (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β)
    (e₁ e₂ : ℕ → ℝ)
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    {q C₁ C₂ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (J : ℕ → ℕ) (hJ : ∀ n, n ≤ J n)
    (n₀ : ℕ) : ∃ n ≥ n₀,
      ENNReal.ofReal (1/2) +
      (plateDiffuseMass μ K (plateActualResidual D k Log) A α n +
       ENNReal.ofReal (Real.sqrt (e₁ n)) +
       plateDiffuseMass ν D (plateActualResidual K k Log) B β n +
       ENNReal.ofReal (Real.sqrt (e₂ n)) +
       ENNReal.ofReal (C₁*q^(J n)/(1-q)) +
       ENNReal.ofReal (C₂*q^(J n)/(1-q))) < 1 := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  letI : CompactSpace ↥(plateOrthogonalParameter (E:=E) k) :=
    isCompact_iff_compactSpace.mp (plateOrthogonalParameter_compact k)
  apply plateDiffuseActual_choose_budget μ ν K hKc D hD
    (plateActualResidual D k Log)
    (plateActualResidual_continuousOn D K k Log hLog) _
    (plateActualResidual K k Log)
    (plateActualResidual_continuousOn K D k Log hLog') _
    hA hB hα hβ e₁ e₂ he₁ he₂ hq hq1 hC₁ hC₂ J hJ n₀
  · exact plateActualResidual_zero_mass μ D K k Exp Log S T hKT
      (fun x hx => hE x (Or.inl hx)) (fun x hx => hL x (Or.inl hx))
      (fun x hx => hEL x (Or.inl hx)) (fun x hx => hLE x (Or.inl hx)) hdiff
  · exact plateActualResidual_zero_mass ν K D k Exp Log S T hDT
      (fun x hx => hE x (Or.inr hx)) (fun x hx => hL x (Or.inr hx))
      (fun x hx => hEL x (Or.inr hx)) (fun x hx => hLE x (Or.inr hx)) hdiff'

end
end Falconer
