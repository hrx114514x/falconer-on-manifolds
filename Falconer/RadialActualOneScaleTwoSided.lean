import Falconer.RadialActualOneScalePayment
import Falconer.RadialActualBootstrap

/-! Actual two-sided fixed-scale gain, compatible with the existing
original-law bootstrap. The supplied one-scale class data contain
the still-explicit local analytic/geometric incidence estimates. -/

namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {X Y E F I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [PseudoMetricSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Actual original class and selected contact tree data at one fixed
resolution, including explicit local score payment inputs. -/
structure RadialActualOneScaleData
    (μ : Measure X) (ν : Measure Y) (Γ : Set (X × Y)) (π : Y × X → E)
    (R q c h δ : ℝ) (I J : Type*) where
  classes : Finset I
  C : I → Set X
  Cmeas : ∀ i, MeasurableSet (C i)
  Cdisj : PairwiseDisjoint (↑classes : Set I) C
  Ccover : Γ ⊆ Prod.fst ⁻¹' (⋃ i ∈ classes, C i)
  tree : I → RadialActualClassTree X J
  Croot : ∀ i ∈ classes, C i ⊆ (tree i).cell (tree i).root
  A : I → ℝ
  B : I → ℝ
  hBA : ∀ i ∈ classes, h ≤ B i-A i
  r : I → ℕ → ℝ
  D : I → ℕ → ℝ
  hr : ∀ i ∈ classes, ∀ k < 3, 2*δ+D i k ≤ r i k
  hdiam : ∀ i ∈ classes, ∀ p k n, (tree i).depth n = k+1 →
    ∀ j ∈ (tree i).children n, ∀ z ∈ (tree i).cell j, ∀ y ∈ (tree i).cell j,
      dist (π (p,z)) (π (p,y)) ≤ D i k
  hpayment : ∀ i ∈ classes, ∀ k < 3, ∀ n ∈ (tree i).parents k,
    (μ.prod ν) (radialActualBadParent μ (C i) ((tree i).cell n) Γ π (r i k)
      (radialActualContactFactor R q (A i) (B i) c (c*h/20) k)) ≤
    ENNReal.ofReal (R^(-c*h/40)) * (μ.restrict (C i)) ((tree i).cell n)

theorem RadialActualOneScaleData.oneSided (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [SFinite ν] (Γ : Set (X × Y)) (hΓ : MeasurableSet Γ)
    (π : Y × X → E) (hπ : Measurable π) (R q c h δ : ℝ) (hR : 1 < R) (hc : 0 ≤ c)
    (data : RadialActualOneScaleData μ ν Γ π R q c h δ I J) :
    ∃ G : Set (X × Y), MeasurableSet G ∧ G ⊆ Γ ∧
      (μ.prod ν) (Γ \ G) ≤ 3 * ENNReal.ofReal (R^(-c*h/40)) ∧
      ∀ p v, μ {z | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} ≤
        ENNReal.ofReal (R^(-(q+2*c*h/5))) :=
  radialActualOneScale_classes μ ν Γ hΓ π hπ data.classes data.C data.Cmeas
    data.Cdisj data.Ccover data.tree data.Croot R q c h hR hc data.A data.B data.hBA δ data.r data.D
    data.hr data.hdiam data.hpayment

/-- Intersect actual one-sided good relations at the same scale, with
loss equal to the sum of the original product losses. -/
theorem radialActualOneScale_intersect (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (Γ H : Set (X × Y)) (K : Set (Y × X))
    (hΓ : MeasurableSet Γ) (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hHsub : H ⊆ Γ) (hKsub : K ⊆ Prod.swap ⁻¹' Γ)
    (π : X → Y → F) (π' : Y → X → E) (δ : ℝ) (a e₁ e₂ : ℝ≥0∞)
    (hlossH : (μ.prod ν) (Γ \ H) ≤ e₁)
    (hlossK : (ν.prod μ) ((Prod.swap ⁻¹' Γ) \ K) ≤ e₂)
    (hcapH : ∀ p v, μ {z | (z,p) ∈ H ∧ dist (π' p z) v ≤ δ} ≤ a)
    (hcapK : ∀ p v, ν {z | (z,p) ∈ K ∧ dist (π p z) v ≤ δ} ≤ a) :
    ∃ D : Set (X × Y), MeasurableSet D ∧ (μ.prod ν) D ≤ e₁+e₂ ∧
      ∀ p, radialOriginalPinTest μ ν π π' (Γ \ D) p δ ≤ a := by
  let D := (Γ \ H) ∪ (Γ \ Prod.swap ⁻¹' K)
  have hDK : (μ.prod ν) (Γ \ Prod.swap ⁻¹' K) =
      (ν.prod μ) ((Prod.swap ⁻¹' Γ) \ K) := by
    rw [← (Measure.prod_swap (μ:=μ) (ν:=ν)),Measure.map_apply measurable_swap
      ((measurable_swap hΓ).diff hK)]
    congr 1
  refine ⟨D,(hΓ.diff hH).union (hΓ.diff (measurable_swap hK)),?_,?_⟩
  · exact (measure_union_le _ _).trans (add_le_add hlossH (hDK.trans_le hlossK))
  · intro p
    cases p with
    | inl pv =>
      obtain ⟨p,v⟩ := pv
      apply (measure_mono ?_).trans (hcapK p v)
      intro y hy
      refine ⟨?_,hy.2⟩
      change (y,p) ∈ K
      exact not_not.mp (fun hbad => hy.1.2 (Or.inr ⟨hy.1.1,hbad⟩))
    | inr pv =>
      obtain ⟨p,v⟩ := pv
      apply (measure_mono ?_).trans (hcapH p v)
      intro x hx
      refine ⟨?_,hx.2⟩
      change (x,p) ∈ H
      exact not_not.mp (fun hbad => hx.1.2 (Or.inl ⟨hx.1.1,hbad⟩))

/-- The exact geometric decay identity used to express a power payment
at resolution R=2^N as a summable natural geometric sequence. -/
theorem radialActualOneScale_rate (N : ℕ) (a : ℝ) :
    ENNReal.ofReal (((2:ℝ)^N)^(-a)) = (ENNReal.ofReal ((2:ℝ)^(-a)))^N := by
  rw [← ENNReal.ofReal_pow (by positivity),← Real.rpow_natCast (2:ℝ) N,← Real.rpow_natCast ((2:ℝ)^(-a)) N,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

theorem radialActualOneScale_radius (N : ℕ) (s : ℝ) :
    ((2:ℝ)^N)^(-s) = (radialDepthRadius N)^s := by
  rw [radialDepthRadius,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

/-- End-to-end two-sided one-scale gain on the original cap test.
All remaining geometry/linear incidence hypotheses are exactly the
provided class data (with their local score payments), not a hidden
global cap estimate. -/
theorem radialActualOneScale_of_data
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Set (X × Y)) (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X × Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y × X => π' p.1 p.2))
    (q ε c h : ℝ) (hc : 0 < c) (hh : 0 < h) (N₀ : ℕ)
    {I' J' : Type*}
    (hdata : ∀ N ≥ N₀, ∀ G ⊆ Γ, MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
      Nonempty (RadialActualOneScaleData μ ν G (fun p => π' p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) I J) ∧
      Nonempty (RadialActualOneScaleData ν μ (Prod.swap ⁻¹' G) (fun p => π p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) I' J')) :
    radialOneScaleGain (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ q (2*c*h/5) ε := by
  let ρ := ENNReal.ofReal ((2:ℝ)^(-(c*h/40)))
  have hρ : ρ < 1 := by
    unfold ρ
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith [mul_pos hc hh])
  refine ⟨6,ρ,max 1 N₀,by norm_num,hρ,?_⟩
  intro N hN G hG hGmeas hcap
  obtain ⟨⟨data⟩,⟨data'⟩⟩ := hdata N ((le_max_right _ _).trans hN) G hG hGmeas hcap
  have hR : 1 < (2:ℝ)^N := one_lt_pow₀ (by norm_num) (by omega : N ≠ 0)
  obtain ⟨H,hHmeas,hHsub,hloss,hcapH⟩ := data.oneSided μ ν G hGmeas
    (fun p => π' p.1 p.2) hπ' ((2:ℝ)^N) q c h (radialDepthRadius N) hR hc.le
  obtain ⟨K,hKmeas,hKsub,hloss',hcapK⟩ := data'.oneSided ν μ (Prod.swap ⁻¹' G)
    (measurable_swap hGmeas) (fun p => π p.1 p.2) hπ ((2:ℝ)^N) q c h (radialDepthRadius N) hR hc.le
  obtain ⟨D,hDm,hDloss,hDcap⟩ := radialActualOneScale_intersect μ ν G H K hGmeas
    hHmeas hKmeas hHsub hKsub π π' (radialDepthRadius N)
    _ _ _ hloss hloss' hcapH hcapK
  refine ⟨D,hDm,?_,?_⟩
  · apply hDloss.trans
    rw [show ((2:ℝ)^N)^(-c*h/40) = ((2:ℝ)^N)^(-(c*h/40)) by congr 1; ring,
      radialActualOneScale_rate]
    change 3*ρ^N+3*ρ^N ≤ 6*ρ^N
    rw [← add_mul]
    norm_num
  · rw [← radialActualOneScale_radius]
    exact hDcap

/-- The preliminary removal of light ancestors, bad directions, and
any other witness-only pruning is charged against the original product,
before the three score factors. Source class denominator measures remain
unchanged throughout. -/
structure RadialActualOneScalePrepared
    (μ : Measure X) (ν : Measure Y) (Γ : Set (X × Y)) (π : Y × X → E)
    (R q c h δ : ℝ) (L : ℝ≥0∞) (I J : Type*) where
  G : Set (X × Y)
  Gmeas : MeasurableSet G
  Gsub : G ⊆ Γ
  Gcost : (μ.prod ν) (Γ \ G) ≤ L * ENNReal.ofReal (R^(-c*h/40))
  data : RadialActualOneScaleData μ ν G π R q c h δ I J

theorem RadialActualOneScalePrepared.oneSided (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [SFinite ν] (Γ : Set (X × Y))
    (π : Y × X → E) (hπ : Measurable π) (R q c h δ : ℝ) (hR : 1 < R) (hc : 0 ≤ c)
    (L : ℝ≥0∞) (prep : RadialActualOneScalePrepared μ ν Γ π R q c h δ L I J) :
    ∃ G : Set (X × Y), MeasurableSet G ∧ G ⊆ Γ ∧
      (μ.prod ν) (Γ \ G) ≤ (L+3) * ENNReal.ofReal (R^(-c*h/40)) ∧
      ∀ p v, μ {z | (z,p) ∈ G ∧ dist (π (p,z)) v ≤ δ} ≤
        ENNReal.ofReal (R^(-(q+2*c*h/5))) := by
  obtain ⟨H,hHm,hHs,hHl,hHcap⟩ := prep.data.oneSided μ ν prep.G prep.Gmeas π hπ R q c h δ hR hc
  refine ⟨H,hHm,hHs.trans prep.Gsub,?_,hHcap⟩
  have hsub : Γ \ H ⊆ (Γ \ prep.G) ∪ (prep.G \ H) := by
    intro x hx
    by_cases hg : x ∈ prep.G
    · exact Or.inr ⟨hg,hx.2⟩
    · exact Or.inl ⟨hx.1,hg⟩
  calc
    _ ≤ (μ.prod ν) (Γ \ prep.G) + (μ.prod ν) (prep.G \ H) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ L * ENNReal.ofReal (R^(-c*h/40)) + 3*ENNReal.ofReal (R^(-c*h/40)) :=
      add_le_add prep.Gcost hHl
    _ = _ := by rw [add_mul]

/-- Two-sided gain with a finite preliminary loss budget L on each
orientation, total original-product loss at most 2(L+3) R^(-c h/40).
Preliminary pruning does not affect the final cap exponent. -/
theorem radialActualOneScale_of_prepared
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Set (X × Y)) (π : X → Y → F) (π' : Y → X → E)
    (hπ : Measurable (fun p : X × Y => π p.1 p.2))
    (hπ' : Measurable (fun p : Y × X => π' p.1 p.2))
    (q ε c h : ℝ) (hc : 0 < c) (hh : 0 < h) (N₀ : ℕ) (L : ℝ≥0∞) (hL : L < ⊤)
    {I' J' : Type*}
    (hdata : ∀ N ≥ N₀, ∀ G ⊆ Γ, MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest μ ν π π') G q ε N →
      Nonempty (RadialActualOneScalePrepared μ ν G (fun p => π' p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) L I J) ∧
      Nonempty (RadialActualOneScalePrepared ν μ (Prod.swap ⁻¹' G) (fun p => π p.1 p.2)
        ((2:ℝ)^N) q c h (radialDepthRadius N) L I' J')) :
    radialOneScaleGain (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ q (2*c*h/5) ε := by
  let ρ := ENNReal.ofReal ((2:ℝ)^(-(c*h/40)))
  have hρ : ρ < 1 := by
    unfold ρ
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith [mul_pos hc hh])
  have hfinite : (L+3)+(L+3) < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hL,by norm_num⟩,ENNReal.add_lt_top.mpr ⟨hL,by norm_num⟩⟩
  refine ⟨(L+3)+(L+3),ρ,max 1 N₀,hfinite,hρ,?_⟩
  intro N hN G hG hGmeas hcap
  obtain ⟨⟨data⟩,⟨data'⟩⟩ := hdata N ((le_max_right _ _).trans hN) G hG hGmeas hcap
  have hR : 1 < (2:ℝ)^N := one_lt_pow₀ (by norm_num) (by omega : N ≠ 0)
  obtain ⟨H,hHmeas,hHsub,hloss,hcapH⟩ := data.oneSided μ ν G
    (fun p => π' p.1 p.2) hπ' ((2:ℝ)^N) q c h (radialDepthRadius N) hR hc.le L
  obtain ⟨K,hKmeas,hKsub,hloss',hcapK⟩ := data'.oneSided ν μ (Prod.swap ⁻¹' G)
    (fun p => π p.1 p.2) hπ ((2:ℝ)^N) q c h (radialDepthRadius N) hR hc.le L
  obtain ⟨D,hDm,hDloss,hDcap⟩ := radialActualOneScale_intersect μ ν G H K hGmeas
    hHmeas hKmeas hHsub hKsub π π' (radialDepthRadius N)
    _ _ _ hloss hloss' hcapH hcapK
  refine ⟨D,hDm,?_,?_⟩
  · apply hDloss.trans
    rw [show ((2:ℝ)^N)^(-c*h/40) = ((2:ℝ)^N)^(-(c*h/40)) by congr 1; ring,
      radialActualOneScale_rate]
    change (L+3)*ρ^N+(L+3)*ρ^N ≤ ((L+3)+(L+3))*ρ^N
    rw [← add_mul]
  · rw [← radialActualOneScale_radius]
    exact hDcap

end
end Falconer
