import Falconer.ActualLiteralNamedFarCoarseAE
import Falconer.ActualLiteralCanonicalSupport

open Set MeasureTheory Filter Metric
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}
  {I J : Type} [Fintype I] [Fintype J]

/-- Nonzero accepted original product law supplies an actual pair
from each selected positive rectangle, with positive metric lower
bound and original class support, not merely a geometric occupied
cell witness. -/
theorem actualLiteralFar_active_pair_witness_with_cells
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a b v i : ℕ) (P Q : List (Fin d→Bool))
    (R P₀ c S B₁ B₂ : ℝ) (ord₁ : I→ℕ) (ord₂ : J→ℕ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (α β : Measure (E×E)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : α≤ctx.measure.prod ctx.measure) (hβ : β≤ctx.measure.prod ctx.measure)
    (D : ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q R P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂ α β)
    (K : Set E) (hclass : ∀ᵐ x ∂ctx.measure,x∈K)
    (S₁ S₂ : Set (E×E)) (hS₁ : ∀ᵐ x ∂α,x∈S₁) (hS₂ : ∀ᵐ x ∂β,x∈S₂)
    (hact : (α.restrict D.Z₁).prod (β.restrict D.Z₂)≠0) :
    (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₁∩K ∧
      p.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₁∩K ∧ c/P₀≤ctx.distance p ∧ p∈S₁) ∧
    (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₂∩K ∧
      p.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₂∩K ∧ c/P₀≤ctx.distance p ∧ p∈S₂) := by
  let μjoint := (α.restrict D.Z₁).prod (β.restrict D.Z₂)
  have hμjoint : μjoint univ≠0 := fun h=>hact (Measure.measure_univ_eq_zero.mp h)
  have hca : ∀ᵐ p ∂ctx.measure.prod ctx.measure,p.1∈K∧p.2∈K := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ctx.measure) (ν:=ctx.measure)).ae hclass,
      (Measure.quasiMeasurePreserving_snd (μ:=ctx.measure) (ν:=ctx.measure)).ae hclass] with p hp hq
    exact ⟨hp,hq⟩
  have hca₁ : ∀ᵐ p ∂α.restrict D.Z₁,p.1∈K∧p.2∈K := ae_mono (Measure.restrict_le_self.trans hα) hca
  have hca₂ : ∀ᵐ p ∂β.restrict D.Z₂,p.1∈K∧p.2∈K := ae_mono (Measure.restrict_le_self.trans hβ) hca
  have hAE₁ := (Measure.quasiMeasurePreserving_fst (μ:=α.restrict D.Z₁) (ν:=β.restrict D.Z₂)).ae hca₁
  have hAE₂ := (Measure.quasiMeasurePreserving_snd (μ:=α.restrict D.Z₁) (ν:=β.restrict D.Z₂)).ae hca₂
  have hZ₁ := (Measure.quasiMeasurePreserving_fst (μ:=α.restrict D.Z₁) (ν:=β.restrict D.Z₂)).ae
    (ae_restrict_mem D.measurable₁ (μ:=α))
  have hZ₂ := (Measure.quasiMeasurePreserving_snd (μ:=α.restrict D.Z₁) (ν:=β.restrict D.Z₂)).ae
    (ae_restrict_mem D.measurable₂ (μ:=β))
  have hSA : ∀ᵐ x ∂α.restrict D.Z₁,x∈S₁ := ae_mono Measure.restrict_le_self hS₁
  have hSB : ∀ᵐ x ∂β.restrict D.Z₂,x∈S₂ := ae_mono Measure.restrict_le_self hS₂
  have hAS₁ := (Measure.quasiMeasurePreserving_fst (μ:=α.restrict D.Z₁) (ν:=β.restrict D.Z₂)).ae hSA
  have hAS₂ := (Measure.quasiMeasurePreserving_snd (μ:=α.restrict D.Z₁) (ν:=β.restrict D.Z₂)).ae hSB
  have H : ∀ᵐ p ∂μjoint,
      (p.1∈D.Z₁ ∧ p.2∈D.Z₂) ∧ (p.1.1∈K ∧ p.1.2∈K ∧ p.2.1∈K ∧ p.2.2∈K) ∧
        c/P₀≤ctx.distance p.1 ∧ c/P₀≤ctx.distance p.2 ∧ p.1∈S₁ ∧ p.2∈S₂ := by
    filter_upwards [hAE₁,hAE₂,hZ₁,hZ₂,D.bounds,hAS₁,hAS₂] with p h₁ h₂ hz₁ hz₂ hb hs₁ hs₂
    exact ⟨⟨hz₁,hz₂⟩,⟨h₁.1,h₁.2,h₂.1,h₂.2⟩,hb.1,hb.2.1,hs₁,hs₂⟩
  rw [←Measure.restrict_univ (μ:=μjoint)] at H
  obtain ⟨p,_,hZ,hK,h₁,h₂,hs₁,hs₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμjoint H
  have hG₁ := D.support₁ hZ.1
  have hG₂ := D.support₂ hZ.2
  obtain ⟨xy,hxy,he⟩ := hG₁
  obtain ⟨uv,huv,hf⟩ := hG₂
  have hp₁ : p.1.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₁ := by rw [←he]; exact xy.1.property
  have hq₁ : p.1.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₁ := by rw [←he]; exact xy.2.property
  have hp₂ : p.2.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₂ := by rw [←hf]; exact uv.1.property
  have hq₂ : p.2.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₂ := by rw [←hf]; exact uv.2.property
  exact ⟨⟨p.1,⟨hp₁,hK.1⟩,⟨hq₁,hK.2.1⟩,h₁,hs₁⟩,⟨p.2,⟨hp₂,hK.2.2.1⟩,⟨hq₂,hK.2.2.2⟩,h₂,hs₂⟩⟩

end
end Falconer
