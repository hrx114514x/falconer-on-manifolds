import Falconer.SmoothPatchEnergy

/-! The supported moment from the actual metric geometry pays the
dyadic deletion against the original pair law. The retained angular
caps may be centered anywhere, not only at directions of retained
points. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
set_option linter.unusedSectionVars false

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

noncomputable def smoothPatchBad (μ : Measure X) (π : Y × X → H) (r R S σ : ℝ) :=
  {p : X × Y | ENNReal.ofReal (R^(σ/2)*r^S) <
    μ {z | dist (π (p.2,p.1)) (π (p.2,z)) ≤ r}}

theorem smoothPatchBad_measurable (μ : Measure X) [SFinite μ] (π : Y × X → H)
    (hπ : Measurable π) (r R S σ : ℝ) : MeasurableSet (smoothPatchBad μ π r R S σ) :=
  measurableSet_lt measurable_const (RadialOuterContact.contact_score_measurable μ π hπ r)

theorem smoothPatch_supported_deletion_of_mean
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (hA : μ Aᶜ = 0) (π : Y × X → H) (hπ : Measurable π)
    (r R S σ D t : ℝ) (hr : 0 < r) (hR : 0 < R) (_hD : 0 ≤ D)
    (hmean : ∀ x ∈ A, ∫⁻ y, μ {z | dist (π (y,x)) (π (y,z)) ≤ r} ∂ν ≤
      ENNReal.ofReal (D*r^t)) :
    (μ.prod ν) (smoothPatchBad μ π r R S σ) ≤
      ENNReal.ofReal (D*R^(-σ/2)*r^(t-S)) := by
  let f : X × Y → ℝ≥0∞ := fun p => μ {z | dist (π (p.2,p.1)) (π (p.2,z)) ≤ r}
  have hf := RadialOuterContact.contact_score_measurable μ π hπ r
  have hpos : 0 < R^(σ/2)*r^S := by positivity
  have hh := RadialOuterContact.original_pair_markov μ ν (Set.univ : Set (X × Y))
    MeasurableSet.univ f hf (T := ENNReal.ofReal (R^(σ/2)*r^S))
    (ε := ENNReal.ofReal (D*R^(-σ/2)*r^(t-S)))
    (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)) ENNReal.ofReal_ne_top (by
      have hae : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr hA
      filter_upwards [hae] with x hx
      simp only [Set.preimage_univ,Measure.restrict_univ]
      refine (hmean x hx).trans_eq ?_
      rw [← ENNReal.ofReal_mul hpos.le, Real.rpow_sub hr]
      congr 1
      rw [show -σ/2 = -(σ/2) by ring, Real.rpow_neg hR.le]
      have hRn := (Real.rpow_pos_of_pos hR (σ/2)).ne'
      have hrn := (Real.rpow_pos_of_pos hr S).ne'
      field_simp)
  simpa [smoothPatchBad,f] using hh

noncomputable def smoothPatchRetained (μ : Measure X) (π : Y × X → H)
    (A : Set X) (B : Set Y) (R S σ : ℝ) (N : ℕ) : Set (X × Y) :=
  (A ×ˢ B) \ ⋃ n ∈ Finset.range N, smoothPatchBad μ π ((2:ℝ)^(-(n:ℝ))) R S σ

theorem smoothPatchRetained_measurable (μ : Measure X) [SFinite μ] (π : Y × X → H)
    (hπ : Measurable π) (A : Set X) (B : Set Y) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (R S σ : ℝ) (N : ℕ) :
    MeasurableSet (smoothPatchRetained μ π A B R S σ N) := by
  apply (hA.prod hB).diff
  apply Finset.measurableSet_biUnion
  intro n hn
  exact smoothPatchBad_measurable μ π hπ _ _ _ _

/-- The original product loss from the full supported relation is
bounded by a geometric sum, independently of the number of radii. -/
theorem smoothPatch_retained_loss
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (B : Set Y) (hA : μ Aᶜ = 0) (hB : ν Bᶜ = 0)
    (π : Y × X → H) (hπ : Measurable π) (R S σ D t : ℝ)
    (hR : 0 < R) (hD : 0 ≤ D) (hSt : S < t) (N : ℕ)
    (hmean : ∀ n ∈ Finset.range N, ∀ x ∈ A,
      ∫⁻ y, μ {z | dist (π (y,x)) (π (y,z)) ≤ (2:ℝ)^(-(n:ℝ))} ∂ν ≤
      ENNReal.ofReal (D*((2:ℝ)^(-(n:ℝ)))^t)) :
    (μ.prod ν) (smoothPatchRetained μ π A B R S σ N)ᶜ ≤
      ENNReal.ofReal (D*R^(-σ/2)/(1-(2:ℝ)^(-(t-S)))) := by
  let U := ⋃ n ∈ Finset.range N, smoothPatchBad μ π ((2:ℝ)^(-(n:ℝ))) R S σ
  have hU : (μ.prod ν) U ≤ ENNReal.ofReal (D*R^(-σ/2)/(1-(2:ℝ)^(-(t-S)))) := by
    apply smoothPatch_dyadic_union _ _ N _ (t-S) (by positivity) (sub_pos.mpr hSt)
    intro n hn
    refine (smoothPatch_supported_deletion_of_mean μ ν A hA π hπ
      _ R S σ D t (by positivity) hR hD (hmean n hn)).trans_eq ?_
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 2
    ring
  have hnull : (μ.prod ν) (A ×ˢ B)ᶜ = 0 := by
    have hsub : (A ×ˢ B)ᶜ ⊆ (Aᶜ ×ˢ (univ : Set Y)) ∪ ((univ : Set X) ×ˢ Bᶜ) := by
      intro p hp
      by_cases h : p.1 ∈ A
      · right
        exact ⟨mem_univ _,fun hb => hp ⟨h,hb⟩⟩
      · exact Or.inl ⟨h,mem_univ _⟩
    apply le_antisymm _ bot_le
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [Measure.prod_prod,Measure.prod_prod,hA,hB,zero_mul,mul_zero,add_zero]
    rfl
  have he : (smoothPatchRetained μ π A B R S σ N)ᶜ = (A ×ˢ B)ᶜ ∪ U := by
    ext p
    simp [smoothPatchRetained,U,not_and_or,not_not]
    tauto
  rw [he]
  exact (measure_union_le _ _).trans (by simpa [hnull] using hU)

/-- Any cap at half a tested radius, if nonempty, is contained in a
tested cap centered at a retained point. No measurable selector is used. -/
theorem smoothPatch_retained_cap (μ : Measure X) (π : Y × X → H)
    (A : Set X) (B : Set Y) (R S σ : ℝ) (N : ℕ)
    (n : ℕ) (hn : n ∈ Finset.range N) (y : Y) (v : H) :
    μ {x | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧
      dist (π (y,x)) v ≤ ((2:ℝ)^(-(n:ℝ)))/2} ≤
      ENNReal.ofReal (R^(σ/2)*((2:ℝ)^(-(n:ℝ)))^S) := by
  let r := (2:ℝ)^(-(n:ℝ))
  let K := {x | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧ dist (π (y,x)) v ≤ r/2}
  change μ K ≤ _
  by_cases h : K.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hx' : (x,y) ∉ smoothPatchBad μ π r R S σ := by
      intro hb
      exact hx.1.2 (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨hn,hb⟩⟩)
    have hsub : K ⊆ {z | dist (π (y,x)) (π (y,z)) ≤ r} := by
      intro z hz
      calc
        _ ≤ dist (π (y,x)) v + dist v (π (y,z)) := dist_triangle _ _ _
        _ ≤ r/2+r/2 := add_le_add hx.2 (by rw [dist_comm]; exact hz.2)
        _ = r := by ring
    exact (measure_mono hsub).trans (le_of_not_gt hx')
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le
end Falconer
