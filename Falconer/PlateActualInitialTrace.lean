import Falconer.PlateActualInitialCollar
import Falconer.PlateActualInitialLimit

/-! Concrete initial-batch estimate for the actual measure and row
traces, including the finite certificate count and widened radius. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 2000000

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- The initial direction cap and transverse charge are the actual
original-law diffuse mass and concrete pair count. This theorem works
for both orientations, by swapping the two collars and original laws.
The radius and radial residual are widened to the first depth. -/
theorem plateActualInitialTracePayment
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
    ∀ (X Y : Set E) (c R α b s L W Mrev : ℝ) (ξ η : Measure E)
      [IsProbabilityMeasure ξ] [IsProbabilityMeasure η],
      IsCompact Y → Convex ℝ Y → (∀ y ∈ D.carrier, coord.symm y ∈ Y) →
      (∀ x ∈ C.carrier, ∀ y ∈ Y, (coord.symm x,y) ∈ K) →
      Y ⊆ closedBall 0 R →
      ξ Xᶜ = 0 →
      (∀ y ∈ Y, ∀ x ∈ X, ‖Log (y,x)‖ ≤ Mrev) →
      1 ≤ k → 0 < c → max 1 M*(A*c) ≤ 1/(4*(2*M+2)) →
      0 ≤ R → 0 ≤ α → α ≤ 1 → 0 ≤ L → s ≤ (Module.finrank ℝ E:ℝ) →
      0 < W → 0 ≤ Mrev →
      (∀ y ρ, 0 ≤ ρ → η (closedBall y ρ) ≤ ENNReal.ofReal (L*ρ^s)) →
      ∀ (start : ℕ) (G F : ℕ → Finset (PlateAddr d × PlateAddr d)),
      W*plateScale start ≤ 1 →
      (∀ n ∈ Finset.Ico start (plateInitialEnd α start), plateDepth (n+1) (G n)) →
      ∀ (ev : ℕ → PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d)))
      (M₀ L₀ : ℝ), 0 ≤ L₀ →
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
          L₀*max (dist x x') (dist y y')) →
      (∀ n ∈ Finset.Ico start (plateInitialEnd α start), ∀ a,
        PlateRowTrace (D.plateCellWeight (η.map coord))
          (D.plateHitPattern (n+1) (fun H : ActualRankLabel E k =>
            plateGridRepBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ (n+1) a H.1))
          ((plateScale (n+1))^b) (plateRow (G n) a) (ev n a) (plateRow (F n) a)) →
      M₀+L₀*C.side+L₀*D.side ≤ B → M₀+L₀*C.side+L₀*D.side ≤ W →
      (∀ n ∈ Finset.Ico start (plateInitialEnd α start), ∀ a,
        (ev n a).length ≤ ⌊1/(plateScale (n+1))^b⌋₊) →
      ((η.map coord).prod (ξ.map coord)) (plateBatchRelation C D G ev (Finset.Ico start (plateInitialEnd α start))) ≤
      plateDiffuseMass ξ X (plateActualResidual Y k Log) (Mrev*(Lrad+W^α)) α start +
      (ENNReal.ofReal (plateInitialRealCharge α b (s-(k:ℝ)+1) (Module.finrank ℝ E:ℝ) W
        ((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*L*(8*(max 1 M)*(2*M+2))^s)
        start))^(1/(2:ℝ)) := by
  obtain ⟨A,hA,M,hM,Lrad,hLrad,hpay⟩ := plateActualInitialCollar C D coord Exp Log S T K K'
    hS hT hExp hLog hright hleft hK hcK hKT hK' hcK' hKT' hbox hbox' δ B hδ hB hγ hsep k
  refine ⟨A,hA,M,hM,Lrad,hLrad,?_⟩
  intro X Y c R α b s L W Mrev ξ η hξ hη hYc hY hYD hdom hball hfull hsize hk hc hsmall hR hα hα1 hL0 hs hW hMrev hfrost
    start G F hr1 hG ev M₀ L₀ hLip0 hLip htrace hBwidth hWwidth hcount
  let r := W*plateScale start
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hYc
  letI : CompactSpace ↥(plateOrthogonalParameter (E:=E) k) :=
    isCompact_iff_compactSpace.mp (plateOrthogonalParameter_compact k)
  let Mdiff := plateDiffuseMass ξ X (plateActualResidual Y k Log) (Mrev*(Lrad+W^α)) α start
  let J := fun n => ⌊1/(plateScale (n+1))^b⌋₊
  let I := Finset.Ico start (plateInitialEnd α start)
  let Bc := ((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*L*(8*(max 1 M)*(2*M+2))^s)
  have hBc : 0 ≤ Bc := by dsimp [Bc]; positivity
  have hwidth (n : ℕ) (hn : n ∈ I) : (M₀+L₀*C.side+L₀*D.side)/2^(n+1) ≤ r := by
    apply (div_le_div_of_nonneg_right hWwidth (by positivity)).trans
    exact plateActualInitial_width hW.le ((Finset.mem_Ico.mp hn).1.trans (Nat.le_succ _))
  letI : IsProbabilityMeasure (ξ.map coord) := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  have hh := hpay Y c R r α s L η hY hYD hdom hball hk hc hsmall hR
    (by dsimp [r,plateScale]; positivity) hr1 hα hL0 hs hfrost (ξ.map coord) I (fun n => n+1) J start
    G F hG (fun n hn => (Finset.mem_Ico.mp hn).1.trans (Nat.le_succ _)) ev M₀ L₀
    (fun n => (plateScale (n+1))^b) hLip0 hLip htrace hwidth hBwidth Mdiff
    (plateDiffuseMass_ne_top ξ X _ _ _ _) hcount
    (fun y hy H => plateActualInitial_original_cap C D coord Log X Y ξ k start hfull hYc hYD hMrev
      (by positivity : 0 ≤ Lrad+W^α) hsize
      (plateActualInitial_angular_width hLrad.le hW.le hα hα1 start) y hy H)
  change _ ≤ Mdiff + (ENNReal.ofReal (plateInitialRealCharge α b (s-(k:ℝ)+1)
    (Module.finrank ℝ E:ℝ) W Bc start))^(1/(2:ℝ))
  rw [← plateInitialRealCharge_ennreal hW.le hBc]
  exact hh

end
end FrostmanCube
end Falconer
