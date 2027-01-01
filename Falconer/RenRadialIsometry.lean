import Falconer.RenRadialIsoAt
import Falconer.RenRadialNormalizedBad

/-! The true remaining dual graph lower bound consumes the original
Hilbert-space bad law via an exact linear isometry, rather than a
new angular law or a second lossy discretization. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "H" => RenGraphSampleSpace d

set_option maxHeartbeats 2000000 in
theorem ren_radial_normalized_bad_isometry
    (iso : E ≃ₗᵢ[ℝ] H)
    (hd : 0<d) (b : OrthonormalBasis (Fin d) ℝ H)
    (μE : Measure H) [μE.IsAddHaarMeasure]
    (μP : Measure (H →L[ℝ] H)) [μP.IsAddHaarMeasure]
    {R₀ q t κ c η u ε Cwidth Cm : ℝ} (M : ℕ)
    (hR₀ : 0≤R₀) (hR₀1 : R₀<1)
    (hq : 0≤q) (ht : 0≤t) (hκ : 0≤κ) (hκq : κ≤q)
    (hc : 0≤c) (hη : η≤u) (hcu : c≤u) (hu : 0<u)
    (hε : 10*u<ε) (hWidth : 0≤Cwidth) (hCm : 0≤Cm) :
    ∃ N₀ : ℕ, ∀ j k : ℕ, N₀≤k-j →
      let δ := radialMiddleDelta j k
      renGraphDualNiceLowerAt b (k-j) M q t κ ε 1 (2*Cwidth+5) →
      ∀ (α σ : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure σ]
        (G : Finset E) (m : ℕ),
      (m:ℝ)≤Cm*δ^(-(q+c/2)) →
      α (closedBall (0:E) R₀)ᶜ=0 →
      σ (renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^c))∩sphere (0:E) 1)ᶜ=0 →
      (∀ v r, δ≤r → r≤1 → α (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^t)) →
      (∀ v r, δ≤r → r≤1 → σ (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^q)) →
      (∀ W : Submodule ℝ E, Module.finrank ℝ W=M → ∀ r, δ≤r → r≤1 →
        σ {v | ‖Wᗮ.orthogonalProjection v‖≤r}≤ENNReal.ofReal (δ^(-η)*r^κ)) →
      False := by
  classical
  obtain ⟨N₀,hmain⟩ := ren_radial_normalized_bad_impossible hd b μE μP M hR₀ hR₀1
    hq ht hκ hκq hc hη hcu hu hε hWidth hCm
  refine ⟨N₀,?_⟩
  intro j k hN δ hdeep α σ instα instσ G m hm hα hσ hp hcap hplane
  have hprofile : RenNormalizedBadProfile α σ G m M δ R₀ q t κ η (Cwidth*δ)
      (ENNReal.ofReal (δ^c)) := ⟨instα,instσ,hα,hσ,hp,hcap,hplane⟩
  apply renNormalizedBadProfile_impossible_isometry iso α σ G m M δ R₀ q t κ η
    (Cwidth*δ) (ENNReal.ofReal (δ^c)) _ hprofile
  intro α' σ' G' h'
  obtain ⟨hα',hσ',ha',hs',hp',hcap',hplane'⟩ := h'
  letI : IsProbabilityMeasure α' := hα'
  letI : IsProbabilityMeasure σ' := hσ'
  exact hmain j k hN hdeep α' σ' G' m hm ha' hs' hp' hcap' hplane'

end
end Falconer
