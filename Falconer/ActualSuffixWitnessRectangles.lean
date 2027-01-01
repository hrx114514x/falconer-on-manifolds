import Falconer.ActualSuffixWitnessBuffer

open Set Metric
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The two original endpoint tests, at the common actual direction
parameter and with the original endpoint leaf anchors. -/
def actualSuffixTestRelation {X Y : Type*} {d N : ℕ}
    (A : ℕ→ℝ) (q a t i : ℕ)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (leafX : X → FrostmanCube.GridLeaf d N)
    (leafY : Y → FrostmanCube.GridLeaf d N)
    (w : X×Y → DirectionSphere E) : Set (X×Y) :=
  {xy | ∀ desc∈listedMaskDescriptors A q N a t,
    w xy∈F.good i (desc,(leafX xy.1).val.take desc.1) ∧
    w xy∈F.good i (desc,(leafY xy.2).val.take desc.1)}

/-- Every full original depth-p rectangle meeting the fine test
relation lies in the coarse, buffered two-endpoint test relation. -/
theorem actual_suffix_witness_rectangle_subset
    {X Y : Type*} {d N : ℕ}
    (A : ℕ→ℝ) {q a p t i : ℕ} (hq : 0<q) (hpt : p≤t)
    {R σ c L : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hL : 0≤L)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (hRad : ∀ desc z, F.radius (desc,z)=c/directionTestScale R σ desc.2.1)
    (leafX : X → FrostmanCube.GridLeaf d N)
    (leafY : Y → FrostmanCube.GridLeaf d N)
    (w : X×Y → DirectionSphere E) (S : Set X) (T : Set Y)
    (x₀ : X) (y₀ : Y)
    (hwit : (x₀,y₀)∈actualSuffixTestRelation A q a t i F leafX leafY w)
    (hX : ∀ x∈S, (leafX x₀).val.take p=(leafX x).val.take p)
    (hY : ∀ y∈T, (leafY y₀).val.take p=(leafY y).val.take p)
    (hdrift : ∀ x∈S, ∀ y∈T,
      dist (w (x,y)) (w (x₀,y₀))≤L*(2:ℝ)^((a:ℝ)-p))
    (hsmall : L*(2:ℝ)^(((a:ℝ)-p)/2)<4*c) :
    S×ˢT ⊆ actualSuffixTestRelation A q a p (i+1) F leafX leafY w := by
  intro xy hxy desc hd
  obtain ⟨hx,hy⟩ := hxy
  have hd' := hdrift xy.1 hx xy.2 hy
  exact ⟨suffix_actual_witness_nested_buffer A hq hpt hR hσ hc hL F hRad
      (hX _ hx) (w xy) (w (x₀,y₀)) hd' hsmall (fun d hd => (hwit d hd).1) desc hd,
    suffix_actual_witness_nested_buffer A hq hpt hR hσ hc hL F hRad
      (hY _ hy) (w xy) (w (x₀,y₀)) hd' hsmall (fun d hd => (hwit d hd).2) desc hd⟩

end
end Falconer
