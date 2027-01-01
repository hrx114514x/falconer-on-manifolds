import Falconer.ActualGraphGlobalCaps
import Falconer.ActualRemoteAxisProduct
import Falconer.FixedDirectionCover
import Falconer.DirectionMaskProduct
import Falconer.SphericalDirectionMask

open Set MeasureTheory Metric
open scoped ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Actual product cap partition for the independent-angle graph
measure. Both gnomonic frames and all finite-order derivative costs
are chosen before child cells. No fictitious angular discretization
or cap measure is introduced. -/
theorem exists_actualB_cap_pairs (n J : ℕ) [Fact (Module.finrank ℝ E=n+2)] :
    ∃ C≥(1:ℝ), ∀ δ : ℝ, 0<δ → δ≤1 →
      ∃ caps : Finset (DirectionSphere E×DirectionSphere E),
      ∃ β₁ β₂ : (DirectionSphere E×DirectionSphere E)→E→ℝ,
      ∃ T₁ T₂ : (DirectionSphere E×DirectionSphere E)→RemoteAxisSpace n→ₗᵢ[ℝ] E,
        (caps.card:ℝ)≤(16/δ+1)^(2*Module.finrank ℝ E) ∧
        (∀ c∈caps,ContDiff ℝ ∞ (β₁ c) ∧ ContDiff ℝ ∞ (β₂ c)) ∧
        (∀ c∈caps,∀ q : DirectionSphere E,0≤β₁ c q ∧ β₁ c q≤1 ∧ 0≤β₂ c q ∧ β₂ c q≤1) ∧
        (∀ q : DirectionSphere E×DirectionSphere E,∑ c∈caps,β₁ c q.1*β₂ c q.2=1) ∧
        (∀ c∈caps,∀ x : E, δ/4≤dist x (c.1:E) → β₁ c x=0) ∧
        (∀ c∈caps,∀ x : E, δ/4≤dist x (c.2:E) → β₂ c x=0) ∧
        (∀ c∈caps,∀ w∈sphere (0:E) 1,∀ j≤J,
          ‖iteratedFDeriv ℝ j (fun θ=>(β₁ c θ:ℂ)) w‖≤(C*δ⁻¹)^j ∧
          ‖iteratedFDeriv ℝ j (fun θ=>(β₂ c θ:ℂ)) w‖≤(C*δ⁻¹)^j) ∧
        (∀ c∈caps,∀ v,⟪(c.1:E),T₁ c v⟫_ℝ=0) ∧
        (∀ c∈caps,∀ v,⟪(c.2:E),T₂ c v⟫_ℝ=0) ∧
        (∀ c∈caps,∀ v:E,⟪v,(c.1:E)⟫_ℝ=0→∃ z,T₁ c z=v) ∧
        (∀ c∈caps,∀ v:E,⟪v,(c.2:E)⟫_ℝ=0→∃ z,T₂ c z=v) := by
  obtain ⟨D,hD,H⟩ := exists_actualGraph_global_cap_weights (volume : Measure E)
  let C := 1+∑ j∈Finset.range (J+1),D j
  have hC : 1≤C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (s:=Finset.range (J+1)) (fun j _ => hD j)]
  refine ⟨C,hC,?_⟩
  intro δ hδ hδ1
  obtain ⟨S,β,hSc,hsm,hpart,hsupp,hjets⟩ := H δ hδ hδ1
  letI : Fact (Module.finrank ℝ E=(n+1)+1) := ⟨Fact.out⟩
  choose T hT hTr using fun q : DirectionSphere E => exists_transverse_euclidean_frame (E:=E) (n+1) q
    (by simpa using q.property : ‖(q:E)‖=1)
  have hJ (c : DirectionSphere E) (hc : c∈S) (w : E) (hw : w∈sphere (0:E) 1) (j : ℕ) (hj : j≤J) :
      ‖iteratedFDeriv ℝ j (fun θ=>(β c θ:ℂ)) w‖≤(C*δ⁻¹)^j := by
    rw [show ‖iteratedFDeriv ℝ j (fun θ=>(β c θ:ℂ)) w‖=‖iteratedFDeriv ℝ j (β c) w‖ from
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hsm c hc).contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    apply maskJet_absorbPositiveOrder C δ⁻¹ hC (by positivity)
    · intro hz
      subst j
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg ((hpart w hw).2 c hc).1]
      exact ((hpart w hw).2 c hc).2
    · intro hjp
      have hDj : D j≤C := by
        have h := Finset.single_le_sum (f:=D) (fun j _ => hD j) (Finset.mem_range.mpr (show j<J+1 by omega))
        dsimp [C]
        linarith
      exact (hjets c hc w hw j).trans (mul_le_mul_of_nonneg_right hDj (by positivity))
  refine ⟨S×ˢS,fun c=>β c.1,fun c=>β c.2,fun c=>T c.1,fun c=>T c.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.card_product,Nat.cast_mul,two_mul,pow_add]
    exact mul_le_mul hSc hSc (by positivity) (by positivity)
  · intro c hc
    exact ⟨hsm _ (Finset.mem_product.mp hc).1,hsm _ (Finset.mem_product.mp hc).2⟩
  · intro c hc q
    exact ⟨((hpart _ q.property).2 _ (Finset.mem_product.mp hc).1).1,
      ((hpart _ q.property).2 _ (Finset.mem_product.mp hc).1).2,
      ((hpart _ q.property).2 _ (Finset.mem_product.mp hc).2).1,
      ((hpart _ q.property).2 _ (Finset.mem_product.mp hc).2).2⟩
  · intro q
    rw [Finset.sum_product]
    have he : ∑ i ∈ S, ∑ j ∈ S, β i q.1*β j q.2 =
        (∑ i∈S,β i q.1)*(∑ j∈S,β j q.2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    rw [he,(hpart _ q.1.property).1,(hpart _ q.2.property).1,one_mul]
  · intro c hc
    exact hsupp _ (Finset.mem_product.mp hc).1
  · intro c hc
    exact hsupp _ (Finset.mem_product.mp hc).2
  · intro c hc w hw j hj
    exact ⟨hJ _ (Finset.mem_product.mp hc).1 w hw j hj,hJ _ (Finset.mem_product.mp hc).2 w hw j hj⟩
  · intro c hc
    exact hT c.1
  · intro c hc
    exact hT c.2
  · intro c hc v hv
    exact hTr c.1 v (by rwa [real_inner_comm])
  · intro c hc v hv
    exact hTr c.2 v (by rwa [real_inner_comm])
end
end Falconer
