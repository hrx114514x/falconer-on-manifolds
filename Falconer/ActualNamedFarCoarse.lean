import Falconer.ActualNamedFarGrouping

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

theorem nearShellAddress_eq_sampleCellAddress (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (h : ℝ) (x : E) :
    nearShellAddress b o h x = renSampleCellAddress b (fun i=>b.repr o i) h x := by
  funext i
  simp only [nearShellAddress,nearShellCoordinates,renBSGAddr,renSampleCellAddress,renBushAddress,map_sub]
  rfl

def actualFarCoarseClose (L h : ℝ) : Set ((E×E)×(E×E)) :=
  {p | dist p.1.1 p.1.2≤L*h ∧ dist p.2.1 p.2.2≤L*h}

/-- All coarse quadruples meeting the actual two internal-distance
upper bounds, not a selection of guessed partner labels. -/
def actualNamedFarCoarseQuads
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) (h L : ℝ) (X Y : Set E)
    (s₁ s₂ : Finset (Fin d→ℤ)) : Finset (FarCoarseQuad d) :=
  ((s₁×ˢs₂)×ˢ(s₁×ˢs₂)).filter fun z =>
    (actualNamedFarFineRect b o₁ o₂ h X Y z ∩ actualFarCoarseClose L h).Nonempty

theorem actualNamedFarCoarseQuads_card
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0<h)
    (L : ℝ) (K : ℕ) (hL : 0≤L) (hK : L+2*(d:ℝ)≤K) (X Y : Set E)
    (s₁ s₂ : Finset (Fin d→ℤ)) :
    (actualNamedFarCoarseQuads b o₁ o₂ h L X Y s₁ s₂).card ≤
      s₁.card*s₂.card*(2*K+1)^(2*d) := by
  apply far_coarse_halfOpen_quadruples_card b (fun i=>b.repr o₁ i) (fun i=>b.repr o₂ i) hh s₁ s₂ _ K L hL hK
  intro z hz
  obtain ⟨hz,p,hp,hc⟩ := Finset.mem_filter.mp hz
  refine ⟨(Finset.mem_product.mp hz).1,(Finset.mem_product.mp hz).2,p.1.1,p.1.2,p.2.1,p.2.2,?_,?_,?_,?_,hc.1,hc.2⟩
  · exact (nearShellAddress_eq_sampleCellAddress b o₁ h p.1.1).symm.trans hp.1.1.2
  · exact (nearShellAddress_eq_sampleCellAddress b o₁ h p.1.2).symm.trans hp.1.2.2
  · exact (nearShellAddress_eq_sampleCellAddress b o₂ h p.2.1).symm.trans hp.2.1.2
  · exact (nearShellAddress_eq_sampleCellAddress b o₂ h p.2.2).symm.trans hp.2.2.2

/-- Every actually close original internal pair quadruple is covered
by one of the actual coarse quadruples from its exact addresses. -/
theorem actualNamedFarCoarseQuads_cover
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) (h L : ℝ)
    (X Y : Set E) (s₁ s₂ : Finset (Fin d→ℤ))
    (hs₁ : ∀ x∈X,nearShellAddress b o₁ h x∈s₁)
    (hs₂ : ∀ y∈Y,nearShellAddress b o₂ h y∈s₂) :
    ((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h ⊆
      ⋃ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y s₁ s₂,
        actualNamedFarFineRect b o₁ o₂ h X Y z := by
  intro p hp
  let z : FarCoarseQuad d := ((nearShellAddress b o₁ h p.1.1,nearShellAddress b o₂ h p.2.1),
    (nearShellAddress b o₁ h p.1.2,nearShellAddress b o₂ h p.2.2))
  have hmem : p∈actualNamedFarFineRect b o₁ o₂ h X Y z :=
    ⟨⟨⟨hp.1.1.1,rfl⟩,⟨hp.1.1.2,rfl⟩⟩,⟨⟨hp.1.2.1,rfl⟩,⟨hp.1.2.2,rfl⟩⟩⟩
  refine mem_iUnion₂.mpr ⟨z,?_,hmem⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs₁ _ hp.1.1.1,hs₂ _ hp.1.2.1⟩,
    Finset.mem_product.mpr ⟨hs₁ _ hp.1.1.2,hs₂ _ hp.1.2.2⟩⟩,p,hmem,hp.2⟩

/-- Exact coarse grouping before applying the far stationary bound.
The coarse count is the product of the two original occupied-cell
counts times fixed partner degrees. -/
theorem actualNamedFarCoarseQuads_lintegral_bound
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0<h)
    (L : ℝ) (K : ℕ) (hL : 0≤L) (hK : L+2*(d:ℝ)≤K)
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (s₁ s₂ : Finset (Fin d→ℤ)) (hs₁ : ∀ x∈X,nearShellAddress b o₁ h x∈s₁)
    (hs₂ : ∀ y∈Y,nearShellAddress b o₂ h y∈s₂)
    (μ ν : Measure E) (f : (E×E)×(E×E)→ℝ≥0∞) (Z : ℝ≥0∞)
    (hZ : ∀ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y s₁ s₂,
      (∫⁻ p in actualNamedFarFineRect b o₁ o₂ h X Y z,f p ∂(μ.prod μ).prod (ν.prod ν))≤Z) :
    (∫⁻ p in ((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h, f p ∂(μ.prod μ).prod (ν.prod ν))≤
      (↑(s₁.card*s₂.card*(2*K+1)^(2*d)):ℝ≥0∞)*Z := by
  let Q := actualNamedFarCoarseQuads b o₁ o₂ h L X Y s₁ s₂
  let ρ := (μ.prod μ).prod (ν.prod ν)
  let W := actualNamedFarFineRect b o₁ o₂ h X Y
  calc
    _ ≤ ∫⁻ p in ⋃ z∈Q,W z,f p ∂ρ := lintegral_mono'
      (Measure.restrict_mono_set _ (actualNamedFarCoarseQuads_cover b o₁ o₂ h L X Y s₁ s₂ hs₁ hs₂)) le_rfl
    _ = ∑ z∈Q, ∫⁻ p in W z,f p ∂ρ := lintegral_biUnion_finset
      (actualNamedFarFineRect_disjoint b o₁ o₂ h X Y Q)
      (fun z _=>actualNamedFarFineRect_measurable b o₁ o₂ hh X Y hX hY z) _
    _ ≤ ∑ _z∈Q,Z := Finset.sum_le_sum hZ
    _ = (Q.card:ℝ≥0∞)*Z := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_right' (by exact_mod_cast actualNamedFarCoarseQuads_card b o₁ o₂ hh L K hL hK X Y s₁ s₂) _

end
end Falconer
