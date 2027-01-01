import Falconer.ActualSuffixWitnessRectangles
import Falconer.ActualSuffixGroupSupport

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The suffix transition on the actual nested two-endpoint tested
distance law, with original source masses. The coarse buffer and
distance-bin support are proved, rather than assumed as measure
dominations. Only the fine local original-cell projection estimate,
actual geometric drift, coverage and disjointness are needed. -/
theorem actual_suffix_tested_state
    {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] [DecidableEq J]
    {d N : ℕ} (A : ℕ→ℝ) {q a p t i : ℕ} (hq : 0<q)
    (hap : a≤p) (hpt : p≤t)
    {R σ c L : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hL : 0≤L)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (hRad : ∀ desc z, F.radius (desc,z)=c/directionTestScale R σ desc.2.1)
    (leafX : X → FrostmanCube.GridLeaf d N)
    (leafY : Y → FrostmanCube.GridLeaf d N)
    (w : X×Y → DirectionSphere E)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y → ℝ) (hD : Measurable D)
    (S : I → Set X) (T : I → Set Y)
    (hS : ∀ j, MeasurableSet (S j)) (hT : ∀ j, MeasurableSet (T j))
    (hd : Pairwise (Function.onFun Disjoint (fun j => S j ×ˢ T j)))
    (x₀ : I → X) (y₀ : I → Y)
    (hwit : ∀ j, (x₀ j,y₀ j)∈actualSuffixTestRelation A q a t i F leafX leafY w)
    (hX : ∀ j, ∀ x∈S j, (leafX (x₀ j)).val.take p=(leafX x).val.take p)
    (hY : ∀ j, ∀ y∈T j, (leafY (y₀ j)).val.take p=(leafY y).val.take p)
    (hdrift : ∀ j, ∀ x∈S j, ∀ y∈T j,
      dist (w (x,y)) (w (x₀ j,y₀ j))≤L*(2:ℝ)^((a:ℝ)-p))
    (hsmall : L*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
    (hcover : actualSuffixTestRelation A q a t i F leafX leafY w ⊆ ⋃j, S j ×ˢ T j)
    (g : I → J) (ι : J ↪ ℤ)
    (r : ℕ) (hr : 1≤r) (L' Cf Cc C Q M : ℝ)
    (hr' : L'+1≤(r:ℝ)-1) (hCf : 0≤Cf) (hCc : (2*(r:ℝ))≤Cc)
    (hC : 0≤C) (hQ : 0≤Q) (hM : 0<M)
    (hbin : ∀ j, |D (x₀ j,y₀ j)/((2:ℝ)^(-(p:ℝ)))-(ι (g j):ℝ)|≤1)
    (hclose : ∀ j, ∀ x∈S j, ∀ y∈T j,
      |D (x,y)-D (x₀ j,y₀ j)|≤L'*(2:ℝ)^(-(p:ℝ)))
    (hlocal : ∀ j, let lawI := ((μ.restrict (S j)).prod (ν.restrict (T j))).map D
      ((lawI.prod lawI) (collision ((2:ℝ)^(-(t:ℝ))) 1 0)).toReal ≤
        C*Q*((2:ℝ)^(t-p))⁻¹*((lawI univ).toReal)^2) :
    let target := ((μ.prod ν).restrict (actualSuffixTestRelation A q a t i F leafX leafY w)).map D
    let coarse := ((μ.prod ν).restrict (actualSuffixTestRelation A q a p (i+1) F leafX leafY w)).map D
    (2:ℝ)^(t-a)*(M^4)⁻¹*((target.prod target) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal ≤
      (((2*⌈Cf⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*C*Q *
        ((2:ℝ)^(p-a)*(M^4)⁻¹*((coarse.prod coarse) (collision ((2:ℝ)^(-(p:ℝ))) Cc 0)).toReal) := by
  have hsub : (⋃j, S j ×ˢ T j) ⊆ actualSuffixTestRelation A q a p (i+1) F leafX leafY w := by
    apply iUnion_subset
    intro j
    exact actual_suffix_witness_rectangle_subset A hq hpt hR hσ hc hL F hRad leafX leafY
      w (S j) (T j) (x₀ j) (y₀ j) (hwit j) (hX j) (hY j) (hdrift j) hsmall
  have hfull := suffix_actual_group_support μ ν D hD S T hS hT g ι x₀ y₀
    ((2:ℝ)^(-(p:ℝ))) L' (by positivity) r hr' hbin hclose
  exact actual_suffix_original_state μ ν D hD S T hS hT hd
    (actualSuffixTestRelation A q a t i F leafX leafY w)
    (actualSuffixTestRelation A q a p (i+1) F leafX leafY w)
    hcover hsub g ι a p t hap hpt r hr Cf Cc C Q M hCf hCc hC hQ hM hlocal hfull
end
end Falconer
