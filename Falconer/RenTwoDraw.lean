import Falconer.RenDirectionDraw
import Falconer.RenSampleSupport

/-! Actual two finite-product draws for the Ren adapter. The spatial law is
normalized only once, on the original measure's selected rich region.
The two occupancy-failure probabilities remain explicit inputs. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def renRichRegion {n : ℕ} (R : Set (Y × X)) (l : Fin n → Y)
    (a : ℝ) : Set X :=
  {x | ENNReal.ofReal (a/4) ≤
    renEmpirical R (fun _ => (n : ℝ≥0∞)⁻¹) (fun i l => l i) l x}

theorem renRichRegion_measurable {n : ℕ} {R : Set (Y × X)}
    (hR : MeasurableSet R) (l : Fin n → Y) (a : ℝ) :
    MeasurableSet (renRichRegion R l a) := by
  apply measurableSet_le measurable_const
  exact (renEmpirical_measurable R hR _ _ (fun i => measurable_pi_apply i)).comp
    (measurable_const.prodMk measurable_id)

theorem renRichRegion_count {n : ℕ} (R : Set (Y × X)) (l : Fin n → Y)
    (a : ℝ) (x : X) :
    x ∈ renRichRegion R l a ↔ ENNReal.ofReal (a/4) ≤
      (n : ℝ≥0∞)⁻¹ * (renOccupancy R (fun i l => l i) l x : ℝ≥0∞) := by
  change _ ≤ renEmpirical _ _ _ _ _ ↔ _
  rw [ren_empirical_count]

/-- The first actual product draw succeeds outside a small bad event,
and all labels remain in the original bad-direction restriction. -/
theorem ren_iid_direction_draw {n : ℕ} (hn : 0 < n)
    (R : Set (Y × X)) (hR : MeasurableSet R)
    (α : Measure X) [IsFiniteMeasure α] (hα : α univ ≤ 1)
    (β : Measure Y) [IsProbabilityMeasure β]
    {B : Set Y} (hB : MeasurableSet B) (hBmass : β B = 1)
    {a : ℝ} (ha : 0 < a)
    (hmean : ENNReal.ofReal a ≤ ∫⁻ y, ∫⁻ x, renIncidence R (y,x) ∂α ∂β)
    (D : Set (Fin n → Y)) (hD : MeasurableSet D)
    (hDmass : Measure.pi (fun _ : Fin n => β) D < ENNReal.ofReal (a/4)) :
    ∃ l : Fin n → Y, (∀ i, l i ∈ B) ∧ l ∉ D ∧
      ENNReal.ofReal (a/4) ≤ α (renRichRegion R l a) := by
  let ν := Measure.pi (fun _ : Fin n => β)
  let S : Set (Fin n → Y) := {l | ∀ i, l i ∈ B}
  have hs : MeasurableSet S := by
    have heq : S = ⋂ i : Fin n, (fun l : Fin n → Y => l i) ⁻¹' B := by
      ext l; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i => hB.preimage (measurable_pi_apply i)
  have hSm : ν S = 1 := renSample_allSupport_mass β n hBmass
  have hs0 : ν Sᶜ = 0 := by rw [measure_compl hs (by simp), hSm, measure_univ, tsub_self]
  let G := Dᶜ ∩ S
  have hG : MeasurableSet G := hD.compl.inter hs
  have hGc : ν Gᶜ ≤ ν D := by
    calc
      _ = ν (D ∪ Sᶜ) := by change ν (Dᶜ ∩ S)ᶜ = _; rw [Set.compl_inter, compl_compl]
      _ ≤ ν D + ν Sᶜ := measure_union_le _ _
      _ = ν D := by rw [hs0,add_zero]
  -- Richness at a/4 has mass at least a/4; obtain enough slack by
  -- using a slightly larger empirical capture threshold than a/2.
  have hslack' : ENNReal.ofReal (5*a/8) + ν Gᶜ < ENNReal.ofReal a := by
    calc
      _ ≤ ENNReal.ofReal (5*a/8) + ENNReal.ofReal (a/4) :=
        add_le_add_left (hGc.trans hDmass.le) _
      _ = ENNReal.ofReal (5*a/8+a/4) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)
  have hrich : ENNReal.ofReal (a/4) + ENNReal.ofReal (a/4) <
      ENNReal.ofReal (5*a/8) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨l,hl,_,hm⟩ := ren_empirical_direction_draw R hR α hα ν
    (by simp [ν]) β (fun _ => (n : ℝ≥0∞)⁻¹) (ren_uniform_weights hn)
    (fun i l => l i) (fun i => measurable_pi_apply i)
    (renSample_coordinate_map β) G hG hmean hslack' hrich
  exact ⟨l,hl.2,hl.1,hm⟩

/-- Actual selected-list direction sample and second independent point
sample under a normalized restriction of the original spatial measure. -/
theorem ren_actual_two_draw {m n p : ℕ} (hn : 0 < n)
    (E : Fin m → Set Y) (C : Fin m → Set (Y × X))
    (hE : ∀ i, MeasurableSet (E i)) (hC : ∀ i, MeasurableSet (C i))
    (α : Measure X) [IsFiniteMeasure α] (hα : α univ ≤ 1)
    (σ : Measure Y) {B : Set Y} (hB : MeasurableSet B)
    (hBpos : σ B ≠ 0) (hBfin : σ B ≠ ⊤) (hBC : B ⊆ ⋃ i, E i)
    {a : ℝ} (ha : 0 < a)
    (hcap : ∀ i y, y ∈ E i → ENNReal.ofReal a ≤ α ((fun x => (y,x)) ⁻¹' C i))
    (D : Set (Fin n → Y)) (hD : MeasurableSet D)
    (hDmass : Measure.pi (fun _ : Fin n => renConditionalLaw σ B) D < ENNReal.ofReal (a/4))
    (P : (Fin n → Y) → Set (Fin p → X))
    (hP : ∀ l, ENNReal.ofReal (a/4) ≤ α (renRichRegion (renSelectedRelation E C) l a) →
      Measure.pi (fun _ : Fin p => renConditionalLaw α (renRichRegion (renSelectedRelation E C) l a)) (P l) < 1) :
    ∃ l : Fin n → Y, ∃ x : Fin p → X,
      (∀ i, l i ∈ B) ∧ l ∉ D ∧
      ENNReal.ofReal (a/4) ≤ α (renRichRegion (renSelectedRelation E C) l a) ∧
      (∀ j, x j ∈ renRichRegion (renSelectedRelation E C) l a) ∧ x ∉ P l ∧
      (∀ A : Set X,
        renConditionalLaw α (renRichRegion (renSelectedRelation E C) l a) A ≤
          (ENNReal.ofReal (a/4))⁻¹ * α A) := by
  let β := renConditionalLaw σ B
  letI : IsProbabilityMeasure β := renConditionalLaw_probability σ hBpos hBfin
  have hb : β B = 1 := renConditionalLaw_full σ hB hBpos hBfin
  have hbae : ∀ᵐ y ∂β, y ∈ B := by
    rw [ae_iff]
    change β Bᶜ = 0
    rw [measure_compl hB (by simp),hb,measure_univ,tsub_self]
  have hm := ren_selected_capture_mean E C hE hC α β (hbae.mono hBC) hcap
  have hR := renSelectedRelation_measurable E C hE hC
  obtain ⟨l,hl,hlD,hlrich⟩ := ren_iid_direction_draw hn _ hR α hα β hB hb ha hm D hD hDmass
  let H := renRichRegion (renSelectedRelation E C) l a
  have hhpos : α H ≠ 0 := ((ENNReal.ofReal_pos.mpr (by positivity : 0 < a/4)).trans_le hlrich).ne'
  have hhfin : α H ≠ ⊤ := measure_ne_top _ _
  have hh := renRichRegion_measurable hR l a
  let ρ := renConditionalLaw α H
  letI : IsProbabilityMeasure ρ := renConditionalLaw_probability α hhpos hhfin
  have hhfull : ρ H = 1 := renConditionalLaw_full α hh hhpos hhfin
  obtain ⟨x,hx,hxP⟩ := renSample_supported_good ρ p hhfull (hP l hlrich)
  refine ⟨l,x,hl,hlD,hlrich,hx,hxP,?_⟩
  intro A
  exact (renConditionalLaw_mass_le α H A).trans
    (mul_le_mul_right' (ENNReal.inv_le_inv.mpr hlrich) _)

end
end Falconer
