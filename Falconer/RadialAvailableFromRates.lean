import Falconer.RadialBootstrapClosure
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
theorem radialAvailable_of_power_loss
    {X P : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : Set X→P→ℝ→ℝ≥0∞) (Γ : Set X) (q : ℝ)
    (h : ∀ σ:ℝ,0<σ→ ∃ e:ℝ,0<e ∧ ∃ K≥(0:ℝ),∃ G : ℕ→Set X,∀ N,
      MeasurableSet (G N) ∧ G N⊆Γ ∧
      μ (Γ\G N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-e)) ∧ radialCapEstimate F (G N) q σ N) :
    radialAvailable μ F Γ q := by
  intro σ hσ
  obtain ⟨e,he,K,hK,G,hG⟩ := h σ hσ
  let a := (2:ℝ)^(-e)
  have ha : 0<a := by positivity
  have ha1 : a<1 := by
    dsimp [a]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos he)
  refine ⟨ENNReal.ofReal K,ENNReal.ofReal a,0,ENNReal.ofReal_lt_top,
    (ENNReal.ofReal_lt_one.mpr ha1),?_⟩
  intro N hN
  have hh := hG N
  refine ⟨G N,hh.1,hh.2.1,hh.2.2.1.trans ?_,hh.2.2.2⟩
  rw [← ENNReal.ofReal_pow ha.le,← ENNReal.ofReal_mul hK]
  apply le_of_eq
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_natCast a,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  dsimp [a]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 2 <;> ring
theorem radialAvailable_conull_superset
    {X P : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : Set X→P→ℝ→ℝ≥0∞) (Γ A : Set X) (hsub : Γ⊆A)
    (hfull : μ Γᶜ=0) (q : ℝ) (h : radialAvailable μ F Γ q) :
    radialAvailable μ F A q := by
  intro σ hσ
  obtain ⟨C,ρ,N₀,hC,hρ,hG⟩ := h σ hσ
  refine ⟨C,ρ,N₀,hC,hρ,?_⟩
  intro N hN
  obtain ⟨G,hG,hGs,hGl,hGc⟩ := hG N hN
  refine ⟨G,hG,hGs.trans hsub,?_,hGc⟩
  have he : (A\G)∩Γ=Γ\G := by
    ext x
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨hsub h.1,h.2⟩,h.1⟩⟩
  calc
    μ (A\G)=μ ((A\G)∩Γ) := (measure_inter_conull hfull).symm
    _=μ (Γ\G) := by rw [he]
    _≤C*ρ^N := hGl
end Falconer
