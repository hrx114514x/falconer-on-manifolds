import Falconer.PlateActualLatePayment
import Falconer.PlateActualReverseSeparated
import Falconer.PlateActualEventLabels
import Falconer.PlateActualCoarseCaps

/-! Uniform actual stage payment using the inverse map and the actual
reverse coordinate ray. The forward and reverse collar may be disjoint:
one must not assume that a convex separated collar contains both
orientations, since it would then contain the diagonal. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- All label and reverse-residual premises of the late payment are
now discharged by the actual inverse charts. The earlier cap alone is
still supplied by another, coarser, stage. -/
theorem plateActualLateComplete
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
      (n : ℕ) (G F : Finset (PlateAddr d × PlateAddr d)),
      plateDepth n G →
      ∀ (ev : PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d)))
      (M₀ L₀ τ : ℝ), 0 ≤ L₀ →
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
          L₀*max (dist x x') (dist y y')) →
      (∀ a, PlateRowTrace (D.plateCellWeight (η.map coord))
        (D.plateHitPattern n (fun H : ActualRankLabel E k =>
          plateGridRepBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ n a H.1))
        τ (plateRow G a) (ev a) (plateRow F a)) →
      (M₀+L₀*C.side+L₀*D.side)/2^n ≤ r →
      M₀+L₀*C.side+L₀*D.side ≤ B →
      ∀ (J : ℕ) (Mcap : ℝ≥0∞), Mcap ≠ ⊤ →
      (∀ a, (ev a).length ≤ J) →
      ∀ (Earlier : Set ((Fin d → ℝ) × (Fin d → ℝ))),
      plateTableSet C D (G \ F) ⊆ Earlier → Earlier ⊆ C.carrier ×ˢ D.carrier →
      (∀ y ∈ D.carrier, ∀ H : ActualRankLabel E k,
        μ ({x | (x,y) ∈ Earlier} ∩ plateGridDirectionBand
          (fun p => Log (coord.symm p.1,coord.symm p.2)) y H.1
          (Lrad/2^n+r^α)) ≤ Mcap) →
      ((η.map coord).prod μ) ((Prod.swap : (Fin d → ℝ) × (Fin d → ℝ) → _) ⁻¹'
        plateTableSet C D (G \ F)) ≤
      Mcap + ((J:ℝ≥0∞)*J*
        ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
          L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α)))^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hpay⟩ := plateActualLatePayment C D coord Log hT hLog hK hcK hKT
  obtain ⟨M,hM,V,label,hl,horth,hamb,hInv⟩ :=
    plateActualEventLabels C D coord Exp Log S T K hS hT
      (hExp.of_le (by simp)) (hLog.of_le (by simp)) hright hleft hK hKT hbox k
  obtain ⟨U,hUp,hrow⟩ := plateActualReverseRow_separated Exp Log S T K K'
    hS hT hExp hLog hright hleft hK hKT hK' hcK' hKT' δ B hδ hB hγ hsep
  let Lrad := U*max 1 (‖coord.symm.toContinuousLinearMap‖*C.side)
  have hLrad : 0 < Lrad := by dsimp [Lrad]; positivity
  refine ⟨A,hA,M,hM,Lrad,hLrad,?_⟩
  intro Y c R r α s L η hη hY hYD hdom hball hk hc hsmall hR hr hr1 hα hL0 hs hfrost
    μ hμ n G F hG ev M₀ L₀ τ hLip0 hLip htrace hwidth hwidthB J Mcap hMcap hJ Earlier hEarlier hEarlierBox hcap
  have hInv' : ∀ i y, y ∈ D.carrier →
      ∃ T' : E ≃L[ℝ] E, T'.toContinuousLinearMap = plateActualSpatialD Log
        (coord.symm (C.descend i.1).origin,coord.symm y) ∧
        ‖T'.symm.toContinuousLinearMap‖ ≤ M ∧
        plateAmbientProj (V i y).1 = plateOrthProj (plateActualTangent i.2.1.1 T') := by
    intro i y hy
    obtain ⟨D',hD',hDi,hDp,hDV⟩ := hInv i y hy
    exact ⟨D',hD',hDi,(hamb i y).symm.trans hDp⟩
  apply hpay Y M c R r α s L k η hY hYD hdom hball hk hM hc hsmall
    hR hr hr1 hα hL0 hs hfrost μ n G F hG ev M₀ L₀ τ hLip0 hLip htrace hwidth
    V (fun i => by simpa only [← hamb] using hl i) hInv' (Lrad/2^n) J Mcap hMcap hJ
    Earlier hEarlier hEarlierBox hcap
  · intro i hi y x hxy
    obtain ⟨a,ha,hai⟩ := Finset.mem_image.mp (plateEventLabel_mem.mp hi).1
    have hn : i.1.length = n := by rw [← hai]; exact (hG a ha).1
    obtain ⟨b,hb,hyb⟩ := mem_iUnion₂.mp hxy.1
    have hy : y ∈ D.carrier := D.descend_subset b hyb
    have hx : x ∈ C.carrier := C.descend_subset i.1 hxy.2
    have hx₀ : (C.descend i.1).origin ∈ C.carrier := C.descend_subset _ (C.descend _).origin_mem
    obtain ⟨D',hD',hDi,hDp,hDV⟩ := hInv i y hy
    have hkern : (V i y).1 = LinearMap.ker (i.2.1.1ᗮ.orthogonalProjection.comp
      (fderiv ℝ (fun q => Log (coord.symm (C.descend i.1).origin,q)) (coord.symm y))).toLinearMap := by
      rw [hDV,plateActualTangent,plateActualNormal,hD',
        (plateActualSpatialD_deriv Log hT hLog (hKT (hbox _ hx₀ _ hy))).fderiv]
    have hbnd := plateActualEventBand_of_trace C D coord Log (η.map coord) k n
      hLip0 hLip G F ev htrace (div_le_div_of_nonneg_right hwidthB (by positivity)) i hi y hxy.1
    have hh := plateEvent_actual_radial_residual C D coord Log k n i hn (V i y).1 x y hxy hkern
      hB hbnd (fun r hd hb => hrow _ _ _ _ (hbox _ hx₀ _ hy) (hbox' _ hx₀ _ hy)
        (hbox' _ hx _ hy) _ r hd hb)
    simpa only [Lrad,mul_div_assoc] using hh

/-- The earlier dyadic reverse cap uses the actual stage on the original
point relation, not an independent cap estimate. All subsets inherit
the same bound at any smaller radius. -/
theorem plateActualEarlier_reverse_cap (C D : FrostmanCube d)
    (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log revLog : (Fin d → ℝ) × (Fin d → ℝ) → E)
    {M L M' L' : ℝ} (hL' : 0 ≤ L')
    (hM' : ∀ y ∈ D.carrier, ∀ x ∈ C.carrier, ‖revLog (y,x)‖ ≤ M')
    (hLip' : ∀ H : Submodule ℝ E, ∀ y ∈ D.carrier, ∀ x ∈ C.carrier,
      ∀ y' ∈ D.carrier, ∀ x' ∈ C.carrier,
      |plateGridLogNorm revLog H y x - plateGridLogNorm revLog H y' x'| ≤
        L'*max (dist y y') (dist x x'))
    (k start j : ℕ) (b u : ℝ) (hj : start < j) (hu : u ≤ plateScale j)
    (Earlier : Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (hEarlier : Earlier ⊆ plateTableSet C D
      (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b j).1) :
    ∀ y ∈ D.carrier, ∀ H : ActualRankLabel E k,
      μ ({x | (x,y) ∈ Earlier} ∩ plateGridDirectionBand revLog y H.1 u) ≤
        ENNReal.ofReal ((plateScale j)^b) := by
  let T := (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b j).1
  let band := plateGridScaleBand C Log M L k
  let revBand := plateGridScaleBand D revLog M' L' k
  let τ := fun n => (plateScale n)^b
  have hτ (n : ℕ) : 0 < τ n := by dsimp [τ,plateScale]; positivity
  have hd : plateDepth j T :=
    (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b j).2
  have hrows : ∀ a H, μ (plateRowSet C (plateSwap T) a ∩ revBand j a H) ≤
      ENNReal.ofReal (τ j) := by
    cases j with
    | zero => omega
    | succ j => exact (plateDelayedSeq_bands C D μ ν band revBand τ hτ start j (by omega)).2
  intro y hy H
  have hc := plateGrid_table_direction D C revLog μ hL' hM' hLip' k j (plateSwap T)
    (plateSwap_depth hd) hrows y hy H
  rw [plateGrid_scale_eq,← plateTable_swap_preimage C D T] at hc
  apply (measure_mono ?_).trans hc
  exact fun x hx => ⟨hEarlier hx.1,hx.2.trans hu⟩

theorem plateActualEarlier_first_cap (C D : FrostmanCube d)
    (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log revLog : (Fin d → ℝ) × (Fin d → ℝ) → E)
    {M L M' L' : ℝ} (hL : 0 ≤ L)
    (hM : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, ‖Log (x,y)‖ ≤ M)
    (hLip : ∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
      ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
      |plateGridLogNorm Log H x y - plateGridLogNorm Log H x' y'| ≤
        L*max (dist x x') (dist y y'))
    (k start j : ℕ) (b u : ℝ) (hj : start < j) (hu : u ≤ plateScale j)
    (Earlier : Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (hEarlier : Earlier ⊆ plateTableSet C D
      (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b j).1) :
    ∀ x ∈ C.carrier, ∀ H : ActualRankLabel E k,
      ν ({y | (x,y) ∈ Earlier} ∩ plateGridDirectionBand Log x H.1 u) ≤
        ENNReal.ofReal ((plateScale j)^b) := by
  let T := (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b j).1
  let band := plateGridScaleBand C Log M L k
  let revBand := plateGridScaleBand D revLog M' L' k
  let τ := fun n => (plateScale n)^b
  have hτ (n : ℕ) : 0 < τ n := by dsimp [τ,plateScale]; positivity
  have hd : plateDepth j T :=
    (plateGridActualDelayed C D μ ν Log revLog M L M' L' k start b j).2
  have hrows : ∀ a H, ν (plateRowSet D T a ∩ band j a H) ≤
      ENNReal.ofReal (τ j) := by
    cases j with
    | zero => omega
    | succ j => exact (plateDelayedSeq_bands C D μ ν band revBand τ hτ start j (by omega)).1
  intro x hx H
  have hc := plateGrid_table_direction C D Log ν hL hM hLip k j T hd hrows x hx H
  rw [plateGrid_scale_eq] at hc
  apply (measure_mono ?_).trans hc
  exact fun y hy => ⟨hEarlier hy.1,hy.2.trans hu⟩

end
end FrostmanCube
end Falconer
