import Falconer.PlateActualInitialComplete
import Falconer.PlateActualReverseSeparated

/-! The initial-batch label and residual hypotheses themselves come
from the shared smooth inverse collars, with separate forward and
reverse compact convex domains. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- The initial batch for the actual row traces on two separated
compact inverse collars. Only the original directional cap is input:
the label, transverse pair and reverse residual bounds are actual. -/
theorem plateActualInitialCollar
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Exp Log : E × E → E) (S T K K' : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hKT : K ⊆ T)
    (hK' : IsCompact K') (hcK' : Convex ℝ K') (hKT' : K' ⊆ T)
    (hbox : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, (coord.symm x,coord.symm y) ∈ K)
    (hbox' : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, (coord.symm y,coord.symm x) ∈ K')
    (δ B : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hγ : ∀ p ∈ K, fderiv ℝ (fun q => Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p)
    (hsep : ∀ p ∈ K', δ ≤ ‖Log p‖)
    (k : ℕ) :
    ∃ A ≥ (0:ℝ), ∃ M > (0:ℝ), ∃ Lrad > (0:ℝ),
    ∀ (Y : Set E) (c R r α s L : ℝ) (η : Measure E)
      [IsProbabilityMeasure η],
      Convex ℝ Y → (∀ y ∈ D.carrier, coord.symm y ∈ Y) →
      (∀ x ∈ C.carrier, ∀ y ∈ Y, (coord.symm x,y) ∈ K) →
      Y ⊆ closedBall 0 R →
      1 ≤ k → 0 < c → max 1 M*(A*c) ≤ 1/(4*(2*M+2)) →
      0 ≤ R → 0 < r → r ≤ 1 → 0 ≤ α → 0 ≤ L → s ≤ (Module.finrank ℝ E:ℝ) →
      (∀ y ρ, 0 ≤ ρ → η (closedBall y ρ) ≤ ENNReal.ofReal (L*ρ^s)) →
      ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
      (I : Finset ℕ) (depth J : ℕ → ℕ) (start : ℕ)
      (G F : ℕ → Finset (PlateAddr d × PlateAddr d)),
      (∀ n ∈ I, plateDepth (depth n) (G n)) →
      (∀ n ∈ I, start ≤ depth n) →
      ∀ (ev : ℕ → PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d)))
      (M₀ L₀ : ℝ) (τ : ℕ → ℝ), 0 ≤ L₀ →
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
          L₀*max (dist x x') (dist y y')) →
      (∀ n ∈ I, ∀ a, PlateRowTrace (D.plateCellWeight (η.map coord))
        (D.plateHitPattern (depth n) (fun H : ActualRankLabel E k =>
          plateGridRepBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ (depth n) a H.1))
        (τ n) (plateRow (G n) a) (ev n a) (plateRow (F n) a)) →
      (∀ n ∈ I, (M₀+L₀*C.side+L₀*D.side)/2^(depth n) ≤ r) →
      M₀+L₀*C.side+L₀*D.side ≤ B →
      ∀ (Mcap : ℝ≥0∞), Mcap ≠ ⊤ →
      (∀ n ∈ I, ∀ a, (ev n a).length ≤ J n) →
      (∀ y ∈ D.carrier, ∀ H : ActualRankLabel E k,
        μ (plateGridDirectionBand
          (fun p => Log (coord.symm p.1,coord.symm p.2)) y H.1 (Lrad*plateScale start+r^α)) ≤ Mcap) →
      ((η.map coord).prod μ) (plateBatchRelation C D G ev I) ≤
      Mcap + (((∑ n ∈ I, J n : ℕ):ℝ≥0∞)*(∑ n ∈ I, J n : ℕ)*
        ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
          L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α)))^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hpay⟩ := plateActualInitialPayment C D coord Log hT hLog hK hcK hKT
  obtain ⟨M,hM,V,label,hl,horth,hamb,hInv⟩ :=
    plateActualEventLabels C D coord Exp Log S T K hS hT
      (hExp.of_le (by simp)) (hLog.of_le (by simp)) hright hleft hK hKT hbox k
  obtain ⟨U,hUp,hrow⟩ := plateActualReverseRow_separated Exp Log S T K K'
    hS hT hExp hLog hright hleft hK hKT hK' hcK' hKT' δ B hδ hB hγ hsep
  let Lrad := U*max 1 (‖coord.symm.toContinuousLinearMap‖*C.side)
  have hLrad : 0 < Lrad := by dsimp [Lrad]; positivity
  refine ⟨A,hA,M,hM,Lrad,hLrad,?_⟩
  intro Y c R r α s L η hη hY hYD hdom hball hk hc hsmall hR hr hr1 hα hL0 hs hfrost
    μ hμ I depth J start G F hG hstart ev M₀ L₀ τ hLip0 hLip htrace hwidth hwidthB Mcap hMcap hJ hcap
  refine hpay Y M c R r α s L k η hY hYD hdom hball hk hM hc hsmall
    hR hr hr1 hα hL0 hs hfrost μ I depth J G F hG ev M₀ L₀ τ hLip0 hLip htrace hwidth
    V (fun i => by simpa only [← hamb] using hl i) ?_ (Lrad*plateScale start) Mcap hMcap hJ hcap ?_
  · intro i y hy
    obtain ⟨D',hD',hDi,hDp,hDV⟩ := hInv i y hy
    exact ⟨D',hD',hDi,(hamb i y).symm.trans hDp⟩
  · intro n hn i hi y x hxy
    obtain ⟨a,ha,hai⟩ := Finset.mem_image.mp (plateEventLabel_mem.mp hi).1
    have hdepth : i.1.length = depth n := by rw [← hai]; exact (hG n hn a ha).1
    obtain ⟨b,hb,hyb⟩ := mem_iUnion₂.mp hxy.1
    have hy : y ∈ D.carrier := D.descend_subset b hyb
    have hx : x ∈ C.carrier := C.descend_subset i.1 hxy.2
    have hx₀ : (C.descend i.1).origin ∈ C.carrier := C.descend_subset _ (C.descend _).origin_mem
    obtain ⟨D',hD',hDi,hDp,hDV⟩ := hInv i y hy
    have hkern : (V i y).1 = LinearMap.ker (i.2.1.1ᗮ.orthogonalProjection.comp
      (fderiv ℝ (fun q => Log (coord.symm (C.descend i.1).origin,q)) (coord.symm y))).toLinearMap := by
      rw [hDV,plateActualTangent,plateActualNormal,hD',
        (plateActualSpatialD_deriv Log hT hLog (hKT (hbox _ hx₀ _ hy))).fderiv]
    have hbnd := plateActualEventBand_of_trace C D coord Log (η.map coord) k (depth n)
      hLip0 hLip (G n) (F n) (ev n) (htrace n hn)
      (div_le_div_of_nonneg_right hwidthB (by positivity)) i hi y hxy.1
    have hh := plateEvent_actual_radial_residual C D coord Log k (depth n) i hdepth (V i y).1 x y hxy hkern
      hB hbnd (fun r hd hb => hrow _ _ _ _ (hbox _ hx₀ _ hy) (hbox' _ hx₀ _ hy)
        (hbox' _ hx _ hy) _ r hd hb)
    calc
      _ ≤ Lrad/2^(depth n) := by simpa only [Lrad,mul_div_assoc] using hh
      _ ≤ _ := plateActualInitial_width hLrad.le (hstart n hn)

end
end FrostmanCube
end Falconer
