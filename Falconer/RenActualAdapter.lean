import Falconer.RenGridDraw
import Falconer.RenNetSample

/-! Actual bounded-support, all-radius two-draw adapter. The support conditions
are full-measure conditions for the original laws, not conditions assumed on
a hypothetical successful draw. The geometric bad events may be non-Borel;
measurable hulls with the same mass are used for the first draw. -/

namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

theorem ren_inter_full_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A S : Set X) (hS : μ Sᶜ = 0) :
    μ (A ∩ S) = μ A := by
  apply measure_eq_measure_of_null_diff inter_subset_left
  have hsub : A \ (A ∩ S) ⊆ Sᶜ := by
    intro x hx
    exact fun hs => hx.2 ⟨hx.1,hs⟩
  exact le_antisymm ((measure_mono hsub).trans_eq hS) bot_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Two independent product draws supported on the original full-measure
carriers. The second draw is normalized exactly once on the rich region
intersected with its carrier, so restriction never changes its denominator.
Only the actual geometric bad events' outer measures are required. -/
theorem ren_actual_supported_two_draw
    {n p : ℕ} (hn : 0 < n)
    (α σ : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure σ]
    (hα : α univ ≤ 1) (S T : Set E)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hσS : σ Sᶜ = 0) (hαT : α Tᶜ = 0)
    (G : Finset E) (m : ℕ) (width : ℝ) {a : ℝ} (ha : 0 < a)
    (hbad : ENNReal.ofReal a ≤ σ (renBadDirections α G m width (ENNReal.ofReal a)))
    (D : Set (Fin n → E)) (P : Set (Fin p → E))
    (hD : Measure.pi (fun _ : Fin n =>
      renConditionalLaw σ (renBadDirections α G m width (ENNReal.ofReal a) ∩ S)) D <
      ENNReal.ofReal (a/4))
    (hP : ∀ l : Fin n → E,
      ENNReal.ofReal (a/4) ≤ α (renRichRegion
        (renBadSelectedRelation α G m width (ENNReal.ofReal a)) l a) →
      Measure.pi (fun _ : Fin p => renConditionalLaw α
        (renRichRegion (renBadSelectedRelation α G m width (ENNReal.ofReal a)) l a ∩ T)) P < 1) :
    ∃ l : Fin n → E, ∃ x : Fin p → E,
      (∀ i, l i ∈ renBadDirections α G m width (ENNReal.ofReal a) ∩ S) ∧
      l ∉ D ∧
      ENNReal.ofReal (a/4) ≤ α (renRichRegion
        (renBadSelectedRelation α G m width (ENNReal.ofReal a)) l a) ∧
      (∀ j, x j ∈ renRichRegion
        (renBadSelectedRelation α G m width (ENNReal.ofReal a)) l a ∩ T) ∧
      x ∉ P := by
  let B := renBadDirections α G m width (ENNReal.ofReal a) ∩ S
  let rel := renBadSelectedRelation α G m width (ENNReal.ofReal a)
  have hB : MeasurableSet B :=
    (renBadDirections_measurable α G m width (ENNReal.ofReal a)).inter hS
  have hBmass : ENNReal.ofReal a ≤ σ B := by
    rw [show σ B = σ (renBadDirections α G m width (ENNReal.ofReal a)) from
      ren_inter_full_support σ _ _ hσS]
    exact hbad
  have hBpos : σ B ≠ 0 := ((ENNReal.ofReal_pos.mpr ha).trans_le hBmass).ne'
  have hBfin : σ B ≠ ⊤ := measure_ne_top _ _
  let β := renConditionalLaw σ B
  letI : IsProbabilityMeasure β := renConditionalLaw_probability σ hBpos hBfin
  have hβB : β B = 1 := renConditionalLaw_full σ hB hBpos hBfin
  have hae : ∀ᵐ w ∂β, w ∈ B := by
    rw [ae_iff]
    change β Bᶜ = 0
    rw [measure_compl hB (by simp),hβB,measure_univ,tsub_self]
  have hmean := renBadSelectedRelation_mean α β G m width (ENNReal.ofReal a)
    (hae.mono fun _ h => h.1)
  let ν := Measure.pi (fun _ : Fin n => β)
  let D' := toMeasurable ν D
  have hD' : ν D' < ENNReal.ofReal (a/4) := by
    rw [show ν D' = ν D from measure_toMeasurable D]
    exact hD
  obtain ⟨l,hl,hlD,hlmass⟩ := ren_iid_direction_draw hn rel
    (renBadSelectedRelation_measurable α G m width (ENNReal.ofReal a))
    α hα β hB hβB ha hmean D' (measurableSet_toMeasurable ν D) hD'
  let H := renRichRegion rel l a ∩ T
  have hH : MeasurableSet H :=
    (renRichRegion_measurable (renBadSelectedRelation_measurable α G m width
      (ENNReal.ofReal a)) l a).inter hT
  have hHmass : ENNReal.ofReal (a/4) ≤ α H := by
    rw [show α H = α (renRichRegion rel l a) from ren_inter_full_support α _ _ hαT]
    exact hlmass
  have hHpos : α H ≠ 0 := ((ENNReal.ofReal_pos.mpr (by positivity : 0 < a/4)).trans_le hHmass).ne'
  have hHfin : α H ≠ ⊤ := measure_ne_top _ _
  let ρ := renConditionalLaw α H
  letI : IsProbabilityMeasure ρ := renConditionalLaw_probability α hHpos hHfin
  have hρH : ρ H = 1 := renConditionalLaw_full α hH hHpos hHfin
  obtain ⟨x,hx,hxP⟩ := renSample_supported_good ρ p hρH (hP l hlmass)
  exact ⟨l,x,hl,fun he => hlD (subset_toMeasurable ν D he),hlmass,hx,hxP⟩

variable [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- All-radius, independently tagged geometric tests are now connected to
the same original-law two draws. The direction law remains on the unit sphere
and the point law on the prescribed ball. The bad-direction hypothesis uses
the original spatial measure, not its conditioned replacement. -/
theorem ren_actual_all_radius_two_draw
    (μE : Measure E) [μE.IsAddHaarMeasure]
    (μP : Measure (E →L[ℝ] E)) [μP.IsAddHaarMeasure]
    (α σ : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure σ]
    (hα : α univ ≤ 1) (G : Finset E) (m M N : ℕ) (width R q t u C : ℝ)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (ht : 0 ≤ t) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hσunit : σ (sphere (0:E) 1)ᶜ = 0)
    (hαball : α (closedBall (0:E) R)ᶜ = 0)
    (b : Fin 3 → ℝ) (hb : ∀ tag ∈ ({1,2} : Finset (Fin 3)), 0 ≤ b tag ∧ b tag ≤ q)
    (J : ℕ)
    (hJ : (2:ℝ)*J ≤ ((renDepthRadius N)⁻¹)^(4*u))
    (hbad : ENNReal.ofReal (((renDepthRadius N)⁻¹)^(-u)) ≤
      σ (renBadDirections α G m width (ENNReal.ofReal (((renDepthRadius N)⁻¹)^(-u)))))
    (hσtests : ∀ tag ∈ ({1,2} : Finset (Fin 3)), ∀ r : ℝ,
      renDepthRadius N ≤ r → r ≤ 2 → ∀ B : Set E, renRawTest R M tag r B →
      σ B ≤ ENNReal.ofReal (C*((renDepthRadius N)⁻¹)^u*r^(b tag)))
    (hαtests : ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 2 → ∀ B : Set E,
      renRawTest R M 0 r B →
      α B ≤ ENNReal.ofReal (C*((renDepthRadius N)⁻¹)^u*r^t))
    (hslack : let Q := (renDepthRadius N)⁻¹
      let d := Module.finrank ℝ E
      let p := Module.finrank ℝ (E →L[ℝ] E)
      let Cnet := 3*((2*R+1)^d+3^d+3^p)
      let D := max d p + 1
      ∀ a : ℝ, (a = q ∨ a = t) →
        (Cnet*Q^(D:ℝ))*(2*((4*C)*2^a)*Q^(-2*u))^J < Q^(-u)/4) :
    let Q := (renDepthRadius N)⁻¹
    let c := Q^(-u)
    let n := ⌈Q^q⌉₊
    let p := ⌈Q^t⌉₊
    let B := renBadDirections α G m width (ENNReal.ofReal c)
    let rel := renBadSelectedRelation α G m width (ENNReal.ofReal c)
    ∃ l : Fin n → E, ∃ x : Fin p → E,
      (∀ i, l i ∈ B ∩ sphere (0:E) 1) ∧
      l ∉ renNetBad R M N ({1,2} : Finset (Fin 3)) b (2*Q^(4*u)*n) ∧
      ENNReal.ofReal (c/4) ≤ α (renRichRegion rel l c) ∧
      (∀ j, x j ∈ renRichRegion rel l c ∩ closedBall (0:E) R) ∧
      x ∉ renNetBad R M N ({0} : Finset (Fin 3)) (fun _ => t) (2*Q^(4*u)*p) := by
  classical
  dsimp only
  let δ := renDepthRadius N
  let Q := δ⁻¹
  let c := Q^(-u)
  let n := ⌈Q^q⌉₊
  let p := ⌈Q^t⌉₊
  let B := renBadDirections α G m width (ENNReal.ofReal c)
  let rel := renBadSelectedRelation α G m width (ENNReal.ofReal c)
  let S := sphere (0:E) 1
  let T := closedBall (0:E) R
  let D : Set (Fin n → E) := renNetBad R M N ({1,2} : Finset (Fin 3)) b (2*Q^(4*u)*n) (n:=n)
  let P : Set (Fin p → E) := renNetBad R M N ({0} : Finset (Fin 3)) (fun _ => t) (2*Q^(4*u)*p) (n:=p)
  have hδ : 0 < δ := renDepthRadius_pos N
  have hδ1 : δ ≤ 1 := by
    have h := renDepthRadius_anti (show 0 ≤ N by omega)
    simpa [δ,renDepthRadius] using h
  have hQ : 1 ≤ Q := (one_le_inv₀ hδ).mpr hδ1
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hc : 0 < c := Real.rpow_pos_of_pos hQpos _
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith)
  have hn : 0 < n := by
    have hh := Nat.le_ceil (Q^q)
    exact_mod_cast (show (0:ℝ) < n from (Real.rpow_pos_of_pos hQpos _).trans_le hh)
  have hBS : σ (B ∩ S) = σ B := ren_inter_full_support σ _ _ hσunit
  have hBpos : σ (B ∩ S) ≠ 0 := by
    rw [hBS]
    exact ((ENNReal.ofReal_pos.mpr hc).trans_le hbad).ne'
  let β := renConditionalLaw σ (B ∩ S)
  letI : IsProbabilityMeasure β := renConditionalLaw_probability σ hBpos (measure_ne_top _ _)
  have hβtests (tag : Fin 3) (hTag : tag ∈ ({1,2} : Finset (Fin 3)))
      (r : ℝ) (hr : δ ≤ r) (hr2 : r ≤ 2) (A : Set E) (hA : renRawTest R M tag r A) :
      β A ≤ ENNReal.ofReal ((4*C)*Q^(2*u)*r^(b tag)) := by
    apply ren_conditioned_test_bound σ (B ∩ S) A hQpos hC (hδ.le.trans hr)
    · rw [hBS]
      exact (ENNReal.ofReal_le_ofReal (by linarith : c/4 ≤ c)).trans hbad
    · exact hσtests tag hTag r hr hr2 A hA
  have hDf : Measure.pi (fun _ : Fin n => β) D < ENNReal.ofReal (c/4) := by
    have hs := ren_actual_net_sample μE μP β N M R q u (4*C) {1,2} b hR hq hu
      (by positivity) hb J hJ hβtests
    refine hs.trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < c/4)).mpr (hslack q (Or.inl rfl))
  have hPf : ∀ l : Fin n → E, ENNReal.ofReal (c/4) ≤ α (renRichRegion rel l c) →
      Measure.pi (fun _ : Fin p => renConditionalLaw α (renRichRegion rel l c ∩ T)) P < 1 := by
    intro l hl
    let H := renRichRegion rel l c ∩ T
    have hHm : ENNReal.ofReal (c/4) ≤ α H := by
      rw [show α H = α (renRichRegion rel l c) from ren_inter_full_support α _ _ hαball]
      exact hl
    have hHpos : α H ≠ 0 := ((ENNReal.ofReal_pos.mpr (by positivity : 0 < c/4)).trans_le hHm).ne'
    let ρ := renConditionalLaw α H
    letI : IsProbabilityMeasure ρ := renConditionalLaw_probability α hHpos (measure_ne_top _ _)
    have hρtests (tag : Fin 3) (hTag : tag ∈ ({0} : Finset (Fin 3)))
        (r : ℝ) (hr : δ ≤ r) (hr2 : r ≤ 2) (A : Set E) (hA : renRawTest R M tag r A) :
        ρ A ≤ ENNReal.ofReal ((4*C)*Q^(2*u)*r^t) := by
      have htag : tag = 0 := by simpa using hTag
      subst tag
      exact ren_conditioned_test_bound α H A hQpos hC (hδ.le.trans hr) hHm
        (hαtests r hr hr2 A hA)
    have hs := ren_actual_net_sample μE μP ρ N M R t u (4*C) {0} (fun _ => t) hR ht hu
      (by positivity) (fun _ _ => ⟨ht, le_rfl⟩) J hJ hρtests
    refine hs.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr
    have hh := hslack t (Or.inr rfl)
    change _ < c/4 at hh
    linarith
  exact ren_actual_supported_two_draw hn α σ hα S T
    (isClosed_sphere.measurableSet) (isClosed_closedBall.measurableSet)
    hσunit hαball G m width hc hbad D P hDf hPf

end
end Falconer
