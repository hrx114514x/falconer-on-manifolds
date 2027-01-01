import Falconer.ActualSuffixDepthPartition
import Falconer.ActualSuffixDistanceBins

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual suffix transition with canonical original depth-p witness
partition and actual witness-distance bins. There are no arbitrary
rectangle, grouping, overlap, anchor, or measure-domination assumptions. -/
theorem actual_suffix_depth_state
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {d N : ℕ} (A : ℕ→ℝ) {q a p t i : ℕ} (hq : 0<q)
    (hap : a≤p) (hpt : p≤t)
    {R σ c L : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hL : 0≤L)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (hRad : ∀ desc z, F.radius (desc,z)=c/directionTestScale R σ desc.2.1)
    (leafX : X → FrostmanCube.GridLeaf d N)
    (leafY : Y → FrostmanCube.GridLeaf d N)
    (hX : ∀ z, MeasurableSet {x | suffixDepthPrefix (p:=p) (leafX x)=z})
    (hY : ∀ z, MeasurableSet {y | suffixDepthPrefix (p:=p) (leafY y)=z})
    (w : X×Y → DirectionSphere E)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y → ℝ) (hD : Measurable D)
    (hsmall : L*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
    (r : ℕ) (hr : 1≤r) (L' Cf Cc C Q M : ℝ)
    (hr' : L'+1≤(r:ℝ)-1) (hCf : 0≤Cf) (hCc : (2*(r:ℝ))≤Cc)
    (hC : 0≤C) (hQ : 0≤Q) (hM : 0<M) :
    let G := actualSuffixTestRelation A q a t i F leafX leafY w
    let H := actualSuffixTestRelation A q a p (i+1) F leafX leafY w
    let I := suffixWitnessIndex (fun x => suffixDepthPrefix (p:=p) (leafX x))
      (fun y => suffixDepthPrefix (p:=p) (leafY y)) G
    (∀ j : I, ∀ x∈suffixWitnessX j, ∀ y∈suffixWitnessY j,
      dist (w (x,y)) (w (suffixWitnessPoint j))≤L*(2:ℝ)^((a:ℝ)-p)) →
    (∀ j : I, ∀ x∈suffixWitnessX j, ∀ y∈suffixWitnessY j,
      |D (x,y)-D (suffixWitnessPoint j)|≤L'*(2:ℝ)^(-(p:ℝ))) →
    (∀ j : I, let lawI := ((μ.restrict (suffixWitnessX j)).prod
      (ν.restrict (suffixWitnessY j))).map D
      ((lawI.prod lawI) (collision ((2:ℝ)^(-(t:ℝ))) 1 0)).toReal ≤
        C*Q*((2:ℝ)^(t-p))⁻¹*((lawI univ).toReal)^2) →
    let target := ((μ.prod ν).restrict G).map D
    let coarse := ((μ.prod ν).restrict H).map D
    (2:ℝ)^(t-a)*(M^4)⁻¹*((target.prod target) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal ≤
      (((2*⌈Cf⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*C*Q *
        ((2:ℝ)^(p-a)*(M^4)⁻¹*((coarse.prod coarse) (collision ((2:ℝ)^(-(p:ℝ))) Cc 0)).toReal) := by
  classical
  dsimp only
  intro hdrift hclose hlocal
  let G := actualSuffixTestRelation A q a t i F leafX leafY w
  let I := suffixWitnessIndex (fun x => suffixDepthPrefix (p:=p) (leafX x))
    (fun y => suffixDepthPrefix (p:=p) (leafY y)) G
  let e := (2:ℝ)^(-(p:ℝ))
  let f (j:I) := D (suffixWitnessPoint j)
  let S (j:I) := suffixWitnessX j
  let T (j:I) := suffixWitnessY j
  let x₀ (j:I) := (suffixWitnessPoint j).1
  let y₀ (j:I) := (suffixWitnessPoint j).2
  exact actual_suffix_tested_state A hq hap hpt hR hσ hc hL F hRad leafX leafY w μ ν D hD S T
    (fun j => (suffixWitness_measurable hX hY j).1)
    (fun j => (suffixWitness_measurable hX hY j).2)
    suffixWitness_disjoint x₀ y₀ (fun j => (suffixWitnessPoint_mem j).1)
    (fun j => (suffix_depth_witness_anchor leafX leafY G j).1)
    (fun j => (suffix_depth_witness_anchor leafX leafY G j).2)
    hdrift hsmall suffixWitness_partition (suffixDistanceBin f e) (suffixDistanceBinEmbed f e)
    r hr L' Cf Cc C Q M hr' hCf hCc hC hQ hM (suffixDistanceBin_close f e) hclose hlocal

end
end Falconer
