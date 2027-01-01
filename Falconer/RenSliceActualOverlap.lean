import Falconer.RenSliceMeasureOverlap

/-! Common occupied cells supply genuine shared thick anchors, rather
than an assumed overlap size. The anchors use only original points
from the fixed reference slice. -/
open Set Finset MeasureTheory
open scoped ENNReal Pointwise
namespace Falconer
noncomputable section

theorem renSlice_same_address_near {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x y : RenScalarSpace d)
    (h : renBSGAddr δ (fun i => x i) = renBSGAddr δ (fun i => y i)) :
    ∀ i, |x i-y i| ≤ δ := by
  intro i
  let a := renBSGAddr δ (fun i => x i)
  have hx := (renBSGAddr_cell hδ (fun i => x i) a).mp rfl i
  have hy := (renBSGAddr_cell hδ (fun i => y i) a).mp h.symm i
  apply abs_le.mpr
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

/-- The common-address anchor consists of exactly those original
reference points whose actual half-open cell is occupied on both sides. -/
theorem renSlice_actual_overlap_anchor {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (RenScalarSpace d)) (P Q : Finset (Fin d → ℤ))
    (hP : ∀ a, a ∈ P ↔ ∃ x∈A, renBSGAddr δ (fun i => x i) = a)
    (hQ : ∀ a, a ∈ Q ↔ ∃ x∈B, renBSGAddr δ (fun i => x i) = a) :
    ∃ Z ⊆ A, renSliceNear δ 1 A Z ∧ renSliceNear δ 1 B Z ∧
      ((P∩Q).card:ℝ) ≤ (renBSGBallNum δ Z:ℝ)*(3:ℝ)^d := by
  classical
  let Z : Set (RenScalarSpace d) :=
    {x∈A | renBSGAddr δ (fun i => x i) ∈ P∩Q}
  have hZA : Z ⊆ A := fun x hx => hx.1
  have hPZ (a : Fin d → ℤ) : a ∈ P∩Q ↔ ∃ x∈Z, renBSGAddr δ (fun i => x i) = a := by
    constructor
    · intro ha
      obtain ⟨x,hx,haddr⟩ := (hP a).mp (mem_inter.mp ha).1
      exact ⟨x,⟨hx,by rwa [haddr]⟩,haddr⟩
    · rintro ⟨x,hx,haddr⟩
      simpa only [haddr] using hx.2
  refine ⟨Z,hZA,?_,?_,?_⟩
  · intro z hz
    exact ⟨z,hz.1,fun i => by simp [hδ.le]⟩
  · intro z hz
    obtain ⟨y,hy,haddr⟩ := (hQ _).mp (mem_inter.mp hz.2).2
    refine ⟨y,hy,fun i => ?_⟩
    simpa using renSlice_same_address_near hδ z y haddr.symm i
  · exact_mod_cast (renBSG_euc_ball_num_compare hδ Z (P∩Q) hPZ).2

/-- Finite-valued actual occupied-cell families: the probabilistic
reference selection and the proved Ruzsa transfer now apply together.
The lower side counts and upper mixed sums are the output budgets
required from the earlier slice BSG step. -/
theorem renSlice_actual_claim2_family {d : ℕ} {δ L U : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hU : 0 ≤ U) (H : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → Set (RenScalarSpace d)) (a : Ω → ℝ)
    (P Q : Finset (Fin d → ℤ)) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (f g : Ω → Finset (Fin d → ℤ))
    (hf : ∀ V : Finset (Fin d → ℤ), MeasurableSet (f ⁻¹' {V}))
    (hg : ∀ V : Finset (Fin d → ℤ), MeasurableSet (g ⁻¹' {V}))
    (hsubF : ∀ ω, f ω ⊆ P) (hsubG : ∀ ω, g ω ⊆ Q)
    (hXaddr : ∀ ω p, p ∈ f ω ↔ ∃ x∈X ω, renBSGAddr δ (fun i => x i) = p)
    (hYaddr : ∀ ω q, q ∈ g ω ↔ ∃ y∈Y ω, renBSGAddr δ (fun i => y i) = q)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu₁ : u ≤ 1) (hv₁ : v ≤ 1)
    (hdF : ∀ ω, u*(P.card:ℝ) ≤ (f ω).card)
    (hdG : ∀ ω, v*(Q.card:ℝ) ≤ (g ω).card)
    (hanchorX : L*(3:ℝ)^d ≤ ((u*v)^2/2)*(P.card:ℝ))
    (hanchorY : L*(3:ℝ)^d ≤ ((u*v)^2/2)*(Q.card:ℝ))
    (hX : ∀ ω, renSliceBounded (X ω)) (hY : ∀ ω, renSliceBounded (Y ω))
    (ha : ∀ ω, a ω ≠ 0) (hab : ∀ ω, |a ω| ≤ H) (hainv : ∀ ω, |(a ω)⁻¹| ≤ H)
    (hx : ∀ ω, L ≤ renBSGBallNum δ (X ω))
    (hy : ∀ ω, L ≤ renBSGBallNum δ (a ω • Y ω))
    (hs : ∀ ω, (renBSGBallNum δ (X ω + a ω • Y ω):ℝ) ≤ U) :
    ∃ ω₀ : Ω, ∃ G : Set Ω, ω₀∈G ∧ MeasurableSet G ∧ (u*v)^2/2 ≤ μ.real G ∧
      ∀ ω∈G, (renBSGBallNum δ (X ω₀ + a ω • Y ω₀):ℝ) ≤
        renSliceRuzsaCost d^8 * renSliceDilationCost d H^3 *
          renSliceDilationCost d 1^4 * U^9 / L^8 := by
  obtain ⟨ω₀,G,hω₀,hG,hmeasure,hGoverlap⟩ := renOverlap_product_selected μ P Q hP hQ f g hf hg
    u v hu hv hu₁ hv₁ hsubF hsubG hdF hdG
  refine ⟨ω₀,G,hω₀,hG,hmeasure,?_⟩
  intro ω hω
  obtain ⟨hxcommon,hycommon⟩ := hGoverlap ω hω
  obtain ⟨Zx,_,hNearx₀,hNearx,hZx⟩ := renSlice_actual_overlap_anchor hδ (X ω₀) (X ω)
    (f ω₀) (f ω) (hXaddr ω₀) (hXaddr ω)
  obtain ⟨Zy,_,hNeary₀,hNeary,hZy⟩ := renSlice_actual_overlap_anchor hδ (Y ω₀) (Y ω)
    (g ω₀) (g ω) (hYaddr ω₀) (hYaddr ω)
  have hZx' : L ≤ renBSGBallNum δ Zx :=
    (mul_le_mul_right (by positivity : (0:ℝ) < (3:ℝ)^d)).mp
      (hanchorX.trans (hxcommon.trans hZx))
  have hZy' : L ≤ renBSGBallNum δ Zy :=
    (mul_le_mul_right (by positivity : (0:ℝ) < (3:ℝ)^d)).mp
      (hanchorY.trans (hycommon.trans hZy))
  exact renSlice_claim2 hδ hL hU H 1 (X ω₀) (X ω) (Y ω₀) (Y ω) Zx Zy
    (hX ω₀) (hX ω) (hY ω₀) (hY ω) hNearx₀ hNearx hNeary₀ hNeary
    (a ω₀) (a ω) (ha ω₀) (ha ω) (hab ω) (hainv ω₀) (hainv ω)
    (hx ω₀) (hx ω) (hy ω₀) (hy ω) hZx' hZy' (hs ω₀) (hs ω)

end
end Falconer
