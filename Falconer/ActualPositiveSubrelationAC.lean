import Falconer.MeasureEndpoint
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
/-- Finding a positive absolutely continuous subrelation of every
positive original measurable relation suffices for absolute continuity
of the entire original distance law. No uniform quantitative constant
over the positive subrelations is needed. -/
theorem map_absolutelyContinuous_of_positive_subrelation
    {X : Type*} [MeasurableSpace X] (m : Measure X) (D : X→ℝ) (hD : Measurable D)
    (hlocal : ∀ R:Set X,MeasurableSet R → 0 < m R →
      ∃ Γ:Set X,Γ⊆R ∧ 0 < m Γ ∧ (m.restrict Γ).map D≪volume) :
    m.map D≪volume := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro B hB hnull
  rw [Measure.map_apply hD hB]
  by_contra hn
  obtain ⟨Γ,hΓ,hpos,hac⟩ := hlocal (D⁻¹' B) (hD hB) (bot_lt_iff_ne_bot.mpr hn)
  have hz := hac hnull
  rw [Measure.map_apply hD hB,Measure.restrict_apply (hD hB),inter_eq_right.mpr hΓ] at hz
  exact hpos.ne' hz
end Falconer
