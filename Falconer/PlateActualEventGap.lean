import Falconer.PlateActualGlobalTransverse
import Falconer.PlateActualGridBand
import Falconer.PlateTransverseEvents

/-! True geometric pair-gap cost for actual row events. Transfer the
original Hilbert Frostman law by the coordinate equivalence; the
event is exactly a measurable set in the original law. Its points
lie in both representative Log bands and have actual kernel gap.
No extra abstract transverse count is needed. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

abbrev ActualRankLabel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :=
  {H : Submodule ℝ E // Module.finrank ℝ H = k}

theorem plateActualEventGap_cost
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hLog : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ A ≥ (0:ℝ), ∀ (Y : Set E) (M c R r α s L : ℝ) (k : ℕ) (μ : Measure E),
      Convex ℝ Y → (∀ y ∈ D.carrier, coord.symm y ∈ Y) →
      (∀ x ∈ C.carrier, ∀ y ∈ Y, (coord.symm x,y) ∈ K) →
      Y ⊆ closedBall 0 R →
      1 ≤ k → 0 < M → 0 < c → max 1 M*(A*c) ≤ 1/(4*(2*M+2)) →
      0 ≤ R → 0 < r → r ≤ 1 → 0 ≤ α → 0 ≤ L → s ≤ (Module.finrank ℝ E:ℝ) →
      (∀ y ρ, 0 ≤ ρ → μ (closedBall y ρ) ≤ ENNReal.ofReal (L*ρ^s)) →
      ∀ (label : PlateEventLabel d d (ActualRankLabel E k) → (Fin d → ℝ) → E →L[ℝ] E),
      (∀ i, Measurable (label i)) →
      ∀ i j : PlateEventLabel d d (ActualRankLabel E k),
      (∀ y ∈ D.plateRowCarrier i.2.2,
        ‖i.2.1.1ᗮ.orthogonalProjection (Log (coord.symm (C.descend i.1).origin,coord.symm y))‖ ≤ r) →
      (∀ y ∈ D.plateRowCarrier j.2.2,
        ‖j.2.1.1ᗮ.orthogonalProjection (Log (coord.symm (C.descend j.1).origin,coord.symm y))‖ ≤ r) →
      (∀ l : PlateEventLabel d d (ActualRankLabel E k), ∀ y ∈ D.carrier,
        ∃ T : E ≃L[ℝ] E,
          T.toContinuousLinearMap = plateActualSpatialD Log
            (coord.symm (C.descend l.1).origin,coord.symm y) ∧
          ‖T.symm.toContinuousLinearMap‖ ≤ M ∧
          label l y = plateOrthProj (plateActualTangent l.2.1.1 T)) →
      ∀ x x' : Fin d → ℝ,
      (μ.map coord) {y | (y,(x,x')) ∈ platePairGap C D i j label (r^α)} ≤
        ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
          L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α)) := by
  classical
  obtain ⟨A,hA,hglobal⟩ := plateActualGlobalTransverse_power Log hU hLog hK hcK hsub
  refine ⟨A,hA,?_⟩
  intro Y M c R r α s L k μ hY hYD hdom hball hk hM hc hsmall hR hr hr1 hα hL0 hs hfrost label hl i j hi hj hinv x x'
  let S := coord ⁻¹' {y | (y,(x,x')) ∈ platePairGap C D i j label (r^α)}
  have hSmeas : MeasurableSet {y | (y,(x,x')) ∈ platePairGap C D i j label (r^α)} :=
    (platePairGap_measurable C D i j label hl (r^α)).preimage (measurable_id.prodMk measurable_const)
  have hmem (z : E) (hz : z ∈ S) :
      coord z ∈ D.plateRowCarrier i.2.2 ∧ coord z ∈ D.plateRowCarrier j.2.2 ∧
        r^α < dist (label i (coord z)) (label j (coord z)) := ⟨hz.1.1,hz.2.1.1,hz.2.2⟩
  have hsubD (z : E) (hz : z ∈ S) : coord z ∈ D.carrier := by
    obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.mp (hmem z hz).1
    exact D.descend_subset b hzb
  have hSY : S ⊆ Y := fun z hz => by simpa using hYD (coord z) (hsubD z hz)
  have hpin (l : PlateEventLabel d d (ActualRankLabel E k)) :
      (C.descend l.1).origin ∈ C.carrier := C.descend_subset l.1 (C.descend l.1).origin_mem
  have hdom' : ∀ y ∈ Y,
      (coord.symm (C.descend i.1).origin,y) ∈ K ∧
      (coord.symm (C.descend j.1).origin,y) ∈ K :=
    fun y hy => ⟨hdom _ (hpin i) y hy,hdom _ (hpin j) y hy⟩
  have hband : ∀ z ∈ S,
      ‖i.2.1.1ᗮ.orthogonalProjection (Log (coord.symm (C.descend i.1).origin,z))‖ ≤ r ∧
      ‖j.2.1.1ᗮ.orthogonalProjection (Log (coord.symm (C.descend j.1).origin,z))‖ ≤ r := by
    intro z hz
    exact ⟨by simpa using hi _ (hmem z hz).1,by simpa using hj _ (hmem z hz).2.1⟩
  have hgap : ∀ z ∈ S, ∃ T T' : E ≃L[ℝ] E,
      T.toContinuousLinearMap = plateActualSpatialD Log (coord.symm (C.descend i.1).origin,z) ∧
      T'.toContinuousLinearMap = plateActualSpatialD Log (coord.symm (C.descend j.1).origin,z) ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ M ∧ ‖T'.symm.toContinuousLinearMap‖ ≤ M ∧
      r^α < ‖plateOrthProj (plateActualTangent i.2.1.1 T) -
        plateOrthProj (plateActualTangent j.2.1.1 T')‖ := by
    intro z hz
    obtain ⟨T,hT,hTinv,hTi⟩ := hinv i _ (hsubD z hz)
    obtain ⟨T',hT',hT'inv,hT'i⟩ := hinv j _ (hsubD z hz)
    refine ⟨T,T',by simpa using hT,by simpa using hT',hTinv,hT'inv,?_⟩
    have hg := (hmem z hz).2.2
    rwa [dist_eq_norm,hTi,hT'i] at hg
  rw [Measure.map_apply coord.continuous.measurable hSmeas]
  exact hglobal _ _ Y S i.2.1.1 j.2.1.1 M c R r α s L k μ hY hSY hdom' hball
    i.2.1.2 j.2.1.2 hk hM hc hsmall hR hr hr1 hα hL0 hs hfrost hband hgap

/-- The event's actual band hypotheses in plateActualEventGap_cost
follow directly from its original greedy trace, on the chosen
coordinate box. The same representative is used on the geodesic
Log side, not a new pin chosen for the intersection. -/
theorem plateActualEventBand_of_trace
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) (ν : Measure (Fin d → ℝ)) (k n : ℕ)
    {M L τ r : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
      ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
      |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
        plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
        L*max (dist x x') (dist y y'))
    (T F : Finset (PlateAddr d × PlateAddr d))
    (ev : PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d)))
    (htrace : ∀ a, PlateRowTrace (D.plateCellWeight ν)
      (D.plateHitPattern n (fun H : ActualRankLabel E k =>
        plateGridRepBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M L n a H.1))
      τ (plateRow T a) (ev a) (plateRow F a))
    (hr : (M+L*C.side+L*D.side)/2^n ≤ r)
    (i : PlateEventLabel d d (ActualRankLabel E k))
    (hi : i ∈ plateEventLabels T ev) (y : Fin d → ℝ)
    (hy : y ∈ D.plateRowCarrier i.2.2) :
    ‖i.2.1.1ᗮ.orthogonalProjection (Log (coord.symm (C.descend i.1).origin,coord.symm y))‖ ≤ r := by
  have h := plateGrid_trace_event_band C D (fun p => Log (coord.symm p.1,coord.symm p.2)) ν
    hL0 hLip k n i.1 (htrace i.1) i.2 (plateEventLabel_mem.mp hi).2 y hy
  exact h.trans hr

end
end FrostmanCube
end Falconer
