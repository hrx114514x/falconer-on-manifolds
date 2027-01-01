import Falconer.ActualSuffixOriginalProduct

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision

/-- The measured suffix estimate holds on the actual original fine and
coarse restricted product distance laws. Only the local cell projection
cost, coarse support and two geometric rectangle inclusions are required. -/
theorem actual_suffix_original_state
    {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Fintype J] [DecidableEq J]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X × Y → ℝ) (hD : Measurable D)
    (A : I → Set X) (B : I → Set Y)
    (hA : ∀i, MeasurableSet (A i)) (hB : ∀i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint (fun i => A i ×ˢ B i)))
    (G H : Set (X × Y))
    (hG : G ⊆ ⋃i, A i ×ˢ B i)
    (hH : (⋃i, A i ×ˢ B i) ⊆ H)
    (g : I → J) (ι : J ↪ ℤ)
    (a p t : ℕ) (hap : a≤p) (hpt : p≤t)
    (r : ℕ) (hr : 1≤r) (Cf Cc C R M : ℝ)
    (hCf : 0≤Cf) (hCc : (2*(r:ℝ))≤Cc) (hC : 0≤C) (hR : 0≤R) (hM : 0<M)
    (hlocal : ∀ i, let lawI := ((μ.restrict (A i)).prod (ν.restrict (B i))).map D
      ((lawI.prod lawI) (collision ((2:ℝ)^(-(t:ℝ))) 1 0)).toReal ≤
        C*R*((2:ℝ)^(t-p))⁻¹*((lawI univ).toReal)^2)
    (hfull : ∀ j, ∀ᵐ x ∂(∑ i∈Finset.univ.filter (fun i => g i=j),
        ((μ.restrict (A i)).prod (ν.restrict (B i))).map D),
      |x/((2:ℝ)^(-(p:ℝ)))-(ι j:ℝ)|≤(r:ℝ)-1) :
    let target := ((μ.prod ν).restrict G).map D
    let coarse := ((μ.prod ν).restrict H).map D
    (2:ℝ)^(t-a)*(M^4)⁻¹*((target.prod target) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal ≤
      (((2*⌈Cf⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*C*R *
        ((2:ℝ)^(p-a)*(M^4)⁻¹*((coarse.prod coarse) (collision ((2:ℝ)^(-(p:ℝ))) Cc 0)).toReal) := by
  dsimp only
  let lawI (i:I) := ((μ.restrict (A i)).prod (ν.restrict (B i))).map D
  let members (j:J) := Finset.univ.filter (fun i => g i=j)
  haveI : ∀ i, IsFiniteMeasure (lawI i) := by
    intro i
    dsimp [lawI]
    infer_instance
  have hs : Measure.sum (fun j => ∑ i∈members j, lawI i) = Measure.sum lawI := by
    rw [Measure.sum_fintype, Measure.sum_fintype]
    exact Finset.sum_fiberwise Finset.univ g lawI
  obtain ⟨h₁,h₂⟩ := suffix_original_product_sandwich μ ν D hD A B hA hB hd G H hG hH
  exact actual_suffix_measured_state ι members lawI
    (((μ.prod ν).restrict G).map D) (((μ.prod ν).restrict H).map D)
    a p t hap hpt r hr Cf Cc C R M hCf hCc hC hR hM
    (fun j i _ => hlocal i) hfull (hs.symm ▸ h₁) (hs.symm ▸ h₂)
end
end Falconer
