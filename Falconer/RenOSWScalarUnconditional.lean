import Falconer.RenOSWIntervalFromMarstrand
import Falconer.RenOSWFiniteMarstrand
import Falconer.RenGraphIntermediateFromRealGrowth
import Falconer.RenBGFromWeighted
import Falconer.RenHeFromBG
import Falconer.RenScalarProductFourierFromLi

namespace Falconer
noncomputable section

/-- Exact bridge from the independently proved elementary finite
Marstrand product theorem to the interface used by OSW elimination. -/
theorem renOSWFiniteMarstrand_proved : renOSWFiniteMarstrand := by
  intro κ C hκ hC
  obtain ⟨n,hn,lam,hlam,H⟩ := renOSW_finite_marstrand hκ hC.le
  refine ⟨n,hn,lam,hlam,?_⟩
  intro h hh hh1 ι _ w x hw ht hx hf
  obtain ⟨v,hv,P,hP,hs,hcard⟩ := H w x h hh hh1 hw ht
    (fun c r hr _ => hf r hr c)
  exact ⟨v,hv,P,hP,(fun a ha b hb hne => (hs a ha b hb hne).le),
    by simpa [mul_comm] using (div_le_iff₀ hh).mp hcard⟩

/-- Unconditional original weighted scalar interval generation at
arbitrary precision. No independent Li, He or BG hypothesis. -/
theorem renRealIntervalGrowth_unconditional {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    renRealIntervalGrowth α p :=
  renRealIntervalGrowth_of_OSWMarstrand hα hp renOSWFiniteMarstrand_proved

theorem renRealBGSmallSegment_unconditional {κ : ℝ} (hκ : 0 < κ) :
    renRealBGSmallSegment κ :=
  renRealBGSmallSegment_of_weighted hκ
    (renRealIntervalGrowth_unconditional (by have H : 0  <  min κ (1/2) := lt_min hκ (by norm_num); positivity)
      zero_lt_one)

theorem renRealHeFatInterval_unconditional {κ : ℝ} (hκ : 0 < κ) :
    renRealHeFatInterval κ :=
  renRealHeFatInterval_of_BG hκ (renRealBGSmallSegment_unconditional (by positivity))

theorem renRealLiSumProduct_unconditional {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    renRealLiSumProduct κ σ :=
  renRealLiSumProduct_of_He hκ hσ (renRealHeFatInterval_unconditional hκ)

theorem renRealProductFourierDecay_unconditional {α C₀ : ℝ}
    (hα : 0 < α) (hC₀ : 2 ≤ C₀) : renRealProductFourierDecay α C₀ :=
  renRealProductFourierDecay_of_realLi hα hC₀
    (fun κ σ hκ hσ _ => renRealLiSumProduct_unconditional hκ hσ)

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual Ren intermediate finite graph slicing without any
independent scalar sum-product/interval-generation premise. -/
theorem renGraph_intermediate_unconditional
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0 < d) (hk : k+2 ≤ d)
    (q τ κ B Bt : ℝ) (hq : 0 < q) (hqk : q < (k:ℝ)+1)
    (hτ : 0 < τ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : 1 ≤ B) (hBt : 0 ≤ Bt) :
    ∃ ε : ℝ,0 < ε ∧ ε ≤ q ∧ ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      renGraphIntermediateAffineSliceAt b δ k τ κ B Bt δ (δ^(-ε)) (δ^(-ε))
        (δ^(-2*q+ε)) (δ^ε) ⌊δ^(-q-ε)⌋₊ (δ^ε) :=
  renGraph_intermediate_from_real_growth b k hd hk q τ κ B Bt hq hqk hτ hκ hκ1 hB hBt
    (renRealIntervalGrowth_unconditional (by positivity) (by norm_num))

end
end Falconer
