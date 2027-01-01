import Falconer.PlateActualDiffuseCoarse
import Falconer.PlateActualInitialNearFull
import Falconer.PlateActualLateExplicit
import Falconer.PlateActualLateConstants

/-! The full diffuse-case plate preparation for shared smooth inverse
collars: one actual delayed grid preserves any desired proportion of the original product
mass and has actual two-direction coarse fibre caps. No initial or
late stage-payment estimate is assumed. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff Topology
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 2000

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- The diffuse case, with a genuine nullity hypothesis on each
rank-k image under the shared Exp map. The strict arithmetic slack
is sufficient for both initial and late geometric charges. -/
theorem plateActualDiffuse_coarse_near_full
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Exp Log : E × E → E) (S T K K' : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hKT : K ⊆ T)
    (hK' : IsCompact K') (hcK' : Convex ℝ K') (hKT' : K' ⊆ T)
    (X Y : Set E) (hX : IsCompact X) (hY : IsCompact Y)
    (hcX : Convex ℝ X) (hcY : Convex ℝ Y)
    (hCX : ∀ x ∈ C.carrier, coord.symm x ∈ X)
    (hDY : ∀ y ∈ D.carrier, coord.symm y ∈ Y)
    (hXY : X ×ˢ Y ⊆ K) (hYX : Y ×ˢ X ⊆ K')
    (δ : ℝ) (hδ : 0 < δ)
    (hγ : ∀ p ∈ K, fderiv ℝ (fun q => Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p)
    (hγ' : ∀ p ∈ K', fderiv ℝ (fun q => Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p)
    (hsep : ∀ p ∈ K, δ ≤ ‖Log p‖)
    (hsep' : ∀ p ∈ K', δ ≤ ‖Log p‖)
    (ξ η : Measure E) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
    (hξ : (ξ.map coord) C.carrier = 1) (hη : (η.map coord) D.carrier = 1)
    (hξX : ξ Xᶜ = 0) (hηY : η Yᶜ = 0)
    (k : ℕ) (hk : 1 ≤ k)
    (sξ sη Lξ Lη : ℝ) (hLξ : 0 ≤ Lξ) (hLη : 0 ≤ Lη)
    (hsξ : sξ ≤ (Module.finrank ℝ E:ℝ)) (hsη : sη ≤ (Module.finrank ℝ E:ℝ))
    (hFξ : ∀ y ρ, 0 ≤ ρ → ξ (closedBall y ρ) ≤ ENNReal.ofReal (Lξ*ρ^sξ))
    (hFη : ∀ y ρ, 0 ≤ ρ → η (closedBall y ρ) ≤ ENNReal.ofReal (Lη*ρ^sη))
    (hdiff : ∀ x ∈ Y, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      ξ ((fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H)) = 0)
    (hdiff' : ∀ x ∈ X, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      η ((fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H)) = 0)
    {α b omegaVal : ℝ} (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (homegaVal : 0 < omegaVal) (homegaVal1 : omegaVal ≤ 1)
    (hgapξ : 0 < sξ-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α-8*b/α)
    (hgapη : 0 < sη-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α-8*b/α) :
    ∃ M₀ L₀ M₁ L₁ ctail Ctail : ℝ, 0 < ctail ∧ 0 ≤ Ctail ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      ∀ᶠ start : ℕ in atTop,
      let μ := ξ.map coord
      let ν := η.map coord
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      let logCoord := fun p : (Fin d → ℝ) × (Fin d → ℝ) => Log (coord.symm p.1,coord.symm p.2)
      let G := fun j => (plateGridActualDelayed C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k start b j).1
      ENNReal.ofReal θ ≤ (μ.prod ν) (⋂ N, plateCoarseSet C D G omegaVal N) ∧
      (∀ N : ℕ, ∀ u : ℝ, plateScale N ≤ u → u ≤ 1 →
        (∀ x ∈ C.carrier, ∀ H : ActualRankLabel E k,
          ν ({y | (x,y) ∈ plateCoarseSet C D G omegaVal N} ∩ plateGridDirectionBand logCoord x H.1 u) ≤
            ENNReal.ofReal ((2:ℝ)^(b*start)*(2:ℝ)^b*u^(omegaVal*b))) ∧
        (∀ y ∈ D.carrier, ∀ H : ActualRankLabel E k,
          μ ({x | (x,y) ∈ plateCoarseSet C D G omegaVal N} ∩ plateGridDirectionBand logCoord y H.1 u) ≤
            ENNReal.ofReal ((2:ℝ)^(b*start)*(2:ℝ)^b*u^(omegaVal*b)))) ∧
      (∀ N : ℕ, plateInitialEnd α start ≤ plateCoarseDepth omegaVal N →
        (μ.prod ν) (plateCoarseSet C D G omegaVal N \
          (⋂ n, plateCoarseSet C D G omegaVal n)) ≤
          ENNReal.ofReal Ctail * ENNReal.ofReal ((2:ℝ)^ctail*(plateScale N)^(omegaVal*ctail)) *
            (1-ENNReal.ofReal ((2:ℝ)^(-ctail)))⁻¹) ∧
      (∀ N : ℕ, (((G (plateCoarseDepth omegaVal N)).image Prod.fst).card : ℝ) ≤
        (2:ℝ)^((d:ℝ)*omegaVal*N)) := by
  let μ := ξ.map coord
  let ν := η.map coord
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  let logCoord := fun p : (Fin d → ℝ) × (Fin d → ℝ) => Log (coord.symm p.1,coord.symm p.2)
  have hbox (x) (hx : x ∈ C.carrier) (y) (hy : y ∈ D.carrier) :
      (coord.symm x,coord.symm y) ∈ K := hXY ⟨hCX x hx,hDY y hy⟩
  have hbox' (x) (hx : x ∈ C.carrier) (y) (hy : y ∈ D.carrier) :
      (coord.symm y,coord.symm x) ∈ K' := hYX ⟨hDY y hy,hCX x hx⟩
  obtain ⟨M₀,L₀,hM₀,hL₀,hsize0,hLip0⟩ :=
    plateGridLog_ambient_uniform C D coord Log hT hLog hK hcK hKT hbox
  obtain ⟨M₁,L₁,hM₁,hL₁,hsize1,hLip1⟩ :=
    plateGridLog_ambient_uniform D C coord Log hT hLog hK' hcK' hKT'
      (fun y hy x hx => hbox' x hx y hy)
  obtain ⟨R₀,hR₀⟩ := hY.isBounded.subset_closedBall (0:E)
  obtain ⟨R₁,hR₁⟩ := hX.isBounded.subset_closedBall (0:E)
  let Ry := max 0 R₀
  let Rx := max 0 R₁
  have hRy : 0 ≤ Ry := le_max_left _ _
  have hRx : 0 ≤ Rx := le_max_left _ _
  have hYball : Y ⊆ closedBall 0 Ry := hR₀.trans (closedBall_subset_closedBall (le_max_right _ _))
  have hXball : X ⊆ closedBall 0 Rx := hR₁.trans (closedBall_subset_closedBall (le_max_right _ _))
  obtain ⟨m₀,hm₀⟩ := hK.exists_bound_of_continuousOn (hLog.continuousOn.mono hKT)
  obtain ⟨m₁,hm₁⟩ := hK'.exists_bound_of_continuousOn (hLog.continuousOn.mono hKT')
  let Q₀ := max 1 m₀
  let Q₁ := max 1 m₁
  have hQ₀ : 0 < Q₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hQ₁ : 0 < Q₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hQsize0 (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : ‖Log (x,y)‖ ≤ Q₀ :=
    (hm₀ _ (hXY ⟨hx,hy⟩)).trans (le_max_right _ _)
  have hQsize1 (y) (hy : y ∈ Y) (x) (hx : x ∈ X) : ‖Log (y,x)‖ ≤ Q₁ :=
    (hm₁ _ (hYX ⟨hy,hx⟩)).trans (le_max_right _ _)
  let W₀ := max 1 (M₀+L₀*C.side+L₀*D.side)
  let W₁ := max 1 (M₁+L₁*D.side+L₁*C.side)
  have hW₀ : 1 ≤ W₀ := le_max_left _ _
  have hW₁ : 1 ≤ W₁ := le_max_left _ _
  have hw₀ : M₀+L₀*C.side+L₀*D.side ≤ W₀ := le_max_right _ _
  have hw₁ : M₁+L₁*D.side+L₁*C.side ≤ W₁ := le_max_right _ _
  obtain ⟨A₀,hA₀,I₀,hI₀,Rrad₀,hRrad₀,hinit₀⟩ := plateActualInitialTracePayment C D coord
    Exp Log S T K K' hS hT hExp hLog hright hleft hK hcK hKT hK' hcK' hKT' hbox hbox'
    δ W₀ hδ (by linarith) hγ hsep' k
  obtain ⟨A₁,hA₁,I₁,hI₁,Rrad₁,hRrad₁,hinit₁⟩ := plateActualInitialTracePayment D C coord
    Exp Log S T K' K hS hT hExp hLog hright hleft hK' hcK' hKT' hK hcK hKT
    (fun y hy x hx => hbox' x hx y hy) (fun y hy x hx => hbox x hx y hy)
    δ W₁ hδ (by linarith) hγ' hsep k
  obtain ⟨c₀,hc₀,hsmall₀⟩ := plateActualTransverse_choose_c A₀ I₀ hA₀ hI₀
  obtain ⟨c₁,hc₁,hsmall₁⟩ := plateActualTransverse_choose_c A₁ I₁ hA₁ hI₁
  let B₀ := ((4*Ry/c₀+1)^Module.finrank ℝ E*(8*Ry+1)^(k-1)*Lη*(8*(max 1 I₀)*(2*I₀+2))^sη)
  let B₁ := ((4*Rx/c₁+1)^Module.finrank ℝ E*(8*Rx+1)^(k-1)*Lξ*(8*(max 1 I₁)*(2*I₁+2))^sξ)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  let Ac₀ := Q₁*(Rrad₀+W₀^α)
  let Ac₁ := Q₀*(Rrad₁+W₁^α)
  have hAc₀ : 0 < Ac₀ := by dsimp [Ac₀]; positivity
  have hAc₁ : 0 < Ac₁ := by dsimp [Ac₁]; positivity
  obtain ⟨A₀',hA₀',I₀',hI₀',RR₀,hRR₀,hlate₀⟩ := plateActualLate_firstStage_explicit C D coord
    Exp Log S T K K' hS hT hExp hLog hright hleft hK hcK hKT hK' hcK' hKT' hbox hbox'
    δ W₀ hδ hW₀ hγ hsep' k
  obtain ⟨A₁',hA₁',I₁',hI₁',RR₁,hRR₁,hlate₁⟩ := plateActualLate_reverseStage_explicit D C coord
    Exp Log S T K' K hS hT hExp hLog hright hleft hK' hcK' hKT' hK hcK hKT
    (fun y hy x hx => hbox' x hx y hy) (fun y hy x hx => hbox x hx y hy)
    δ W₁ hδ hW₁ hγ' hsep k
  obtain ⟨c₀',hc₀',hsmall₀'⟩ := plateActualTransverse_choose_c A₀' I₀' hA₀' hI₀'
  obtain ⟨c₁',hc₁',hsmall₁'⟩ := plateActualTransverse_choose_c A₁' I₁' hA₁' hI₁'
  let p₀ := sη-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α
  let p₁ := sξ-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α
  have hnum : 2*b ≤ 8*b/α := by
    apply (le_div_iff₀ hα).mpr
    nlinarith [mul_le_mul_of_nonneg_left hα1.le hb.le]
  have hp₀ : 2*b < p₀ := by dsimp [p₀]; linarith
  have hp₁ : 2*b < p₁ := by dsimp [p₁]; linarith
  let cost₀ := ((4*Ry/c₀'+1)^Module.finrank ℝ E*(8*Ry+1)^(k-1)*Lη*(8*(max 1 I₀')*(2*I₀'+2))^sη)
  let cost₁ := ((4*Rx/c₁'+1)^Module.finrank ℝ E*(8*Rx+1)^(k-1)*Lξ*(8*(max 1 I₁')*(2*I₁'+2))^sξ)
  let D₀ := (2:ℝ)^b+(cost₀*W₀^p₀)^(1/(2:ℝ))
  let D₁ := (2:ℝ)^b+(cost₁*W₁^p₁)^(1/(2:ℝ))
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀,cost₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁,cost₁]; positivity
  let e₀ := min (α*b/2) ((p₀-2*b)/2)
  let e₁ := min (α*b/2) ((p₁-2*b)/2)
  have he₀ : 0 < e₀ := lt_min (by positivity) (by linarith)
  have he₁ : 0 < e₁ := lt_min (by positivity) (by linarith)
  let q := (2:ℝ)^(-min e₀ e₁)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (lt_min he₀ he₁))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (plateActualLate_scales hW₀ hRR₀.le hα hα1.le)
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (plateActualLate_scales hW₁ hRR₁.le hα hα1.le)
  let n₀ := max 1 (max N₀ N₁)
  have hn₀ (n : ℕ) (hn : n₀ ≤ n) : 1 ≤ n ∧ N₀ ≤ n ∧ N₁ ≤ n := by dsimp [n₀] at hn; omega
  let band := plateGridScaleBand C logCoord M₀ L₀ k
  let revBand := plateGridScaleBand D logCoord M₁ L₁ k
  let τ := fun n => (plateScale n)^b
  have hτ (n : ℕ) : 0 < τ n := by unfold τ plateScale; positivity
  have hfirst (n : ℕ) (hn : n₀ ≤ n) :
      (μ.prod ν) (⋃ j ∈ Finset.Ico n (plateInitialEnd α n),
        plateDelayedFirstLoss C D μ ν band revBand τ hτ n j) ≤
      plateDiffuseMass ξ X (plateActualResidual Y k Log) Ac₀ α n +
        (ENNReal.ofReal (plateInitialRealCharge α b (sη-(k:ℝ)+1)
          (Module.finrank ℝ E:ℝ) W₀ B₀ n))^(1/(2:ℝ)) := by
    apply plateActualInitial_delayed_first C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k n b α
    intro G F hG ev htrace hcount
    exact hinit₀ X Y c₀ Ry α b sη Lη W₀ Q₁ ξ η hY hcY hDY
      (fun x hx y hy => hXY ⟨hCX x hx,hy⟩) hYball hξX hQsize1
      hk hc₀ hsmall₀ hRy hα.le hα1.le hLη hsη (zero_lt_one.trans_le hW₀) hQ₁.le
      hFη n G F (hN₀ n (hn₀ n hn).2.1).1 hG ev M₀ L₀ hL₀ hLip0 htrace hw₀ hw₀ hcount
  have hsecond (n : ℕ) (hn : n₀ ≤ n) :
      (μ.prod ν) (⋃ j ∈ Finset.Ico n (plateInitialEnd α n),
        plateDelayedReverseLoss C D μ ν band revBand τ hτ n j) ≤
      plateDiffuseMass η Y (plateActualResidual X k Log) Ac₁ α n +
        (ENNReal.ofReal (plateInitialRealCharge α b (sξ-(k:ℝ)+1)
          (Module.finrank ℝ E:ℝ) W₁ B₁ n))^(1/(2:ℝ)) := by
    apply plateActualInitial_delayed_reverse C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k n b α
    intro G F hG ev htrace hcount
    exact hinit₁ Y X c₁ Rx α b sξ Lξ W₁ Q₀ η ξ hX hcX hCX
      (fun y hy x hx => hYX ⟨hDY y hy,hx⟩) hXball hηY hQsize0
      hk hc₁ hsmall₁ hRx hα.le hα1.le hLξ hsξ (zero_lt_one.trans_le hW₁) hQ₀.le
      hFξ n G F (hN₁ n (hn₀ n hn).2.2).1 hG ev M₁ L₁ hL₁ hLip1 htrace hw₁ hw₁ hcount
  have hlate (n : ℕ) (hn : n₀ ≤ n) (j : ℕ) (hj : plateInitialEnd α n ≤ j) :
      (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ n j \
        plateDelayedSet C D μ ν band revBand τ hτ n (j+1)) ≤
        ENNReal.ofReal (D₀+D₁)*(ENNReal.ofReal q)^j := by
    have hnj := (plateInitialEnd_ge hα hα1.le n).trans hj
    have hj₀ := hN₀ (j+1) ((hn₀ n hn).2.1.trans (hnj.trans (Nat.le_succ _)))
    have hj₁ := hN₁ (j+1) ((hn₀ n hn).2.2.trans (hnj.trans (Nat.le_succ _)))
    have hp := hlate₀ Y c₀' Ry α sη Lη η hcY hDY (fun x hx y hy => hXY ⟨hCX x hx,hy⟩) hYball
      hk hc₀' hsmall₀' hRy hα hα1 hLη hsη hFη μ M₀ L₀ M₁ L₁ hL₀ hL₁ hw₀ hsize1 hLip0 hLip1 n b hb
      hp₀ j (hn₀ n hn).1 hj hj₀.1 hj₀.2
    have hp' := hlate₁ X c₁' Rx α sξ Lξ ξ hcX hCX (fun y hy x hx => hYX ⟨hDY y hy,hx⟩) hXball
      hk hc₁' hsmall₁' hRx hα hα1 hLξ hsξ hFξ ν M₁ L₁ M₀ L₀ hL₁ hL₀ hw₁ hsize0 hLip1 hLip0 n b hb
      hp₁ j (hn₀ n hn).1 hj hj₁.1 hj₁.2
    change (μ.prod ν) (plateDelayedFirstLoss C D μ ν band revBand τ hτ n j) ≤
      ENNReal.ofReal (D₀*(plateScale (j+1))^e₀) at hp
    change (μ.prod ν) (plateDelayedReverseLoss C D μ ν band revBand τ hτ n j) ≤
      ENNReal.ofReal (D₁*(plateScale (j+1))^e₁) at hp'
    rw [(plateDelayedLoss_split C D μ ν band revBand τ hτ n j hnj).2]
    apply (measure_union_le _ _).trans ((add_le_add hp hp').trans ?_)
    rw [← ENNReal.ofReal_add (show 0 ≤ D₀*(plateScale (j+1))^e₀ from mul_nonneg hD₀ (Real.rpow_nonneg (plateScale_pos _).le _))
      (show 0 ≤ D₁*(plateScale (j+1))^e₁ from mul_nonneg hD₁ (Real.rpow_nonneg (plateScale_pos _).le _))]
    calc
      _ ≤ ENNReal.ofReal ((D₀+D₁)*(plateScale (j+1))^(min e₀ e₁)) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ D₀*(plateScale (j+1))^(min e₀ e₁)+D₁*(plateScale (j+1))^(min e₀ e₁) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (plateScale_pos _) (plateScale_le_one _) (min_le_left _ _)) hD₀)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (plateScale_pos _) (plateScale_le_one _) (min_le_right _ _)) hD₁)
          _ = _ := by ring
      _ = ENNReal.ofReal ((D₀+D₁)*q^(j+1)) := by rw [plateScale_rpow_eq]
      _ ≤ ENNReal.ofReal ((D₀+D₁)*q^j) := by
        apply ENNReal.ofReal_le_ofReal
        rw [pow_succ,← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hq1.le
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq]
  let Sf := fun x : E => {v | (x,v) ∈ S}
  let Tf := fun x : E => {y | (x,y) ∈ T}
  have hSf (x : E) : MapsTo (fun v => Exp (x,v)) (Sf x) (Tf x) :=
    fun v hv => (hleft (x,v) hv).1
  have hTf (x : E) : MapsTo (fun y => Log (x,y)) (Tf x) (Sf x) :=
    fun y hy => (hright (x,y) hy).1
  refine ⟨M₀,L₀,M₁,L₁,min e₀ e₁,D₀+D₁,lt_min he₀ he₁,add_nonneg hD₀ hD₁,?_⟩
  intro θ hθ hθ1
  have hpositive := plateActualInitialLimit_eventual C D ξ η coord X Y hX hY hξ hη k Exp Log Sf Tf
    (hLog.continuousOn.mono (hYX.trans hKT')) (hLog.continuousOn.mono (hXY.trans hKT))
    (fun y hy x hx => hKT' (hYX ⟨hy,hx⟩)) (fun x hx y hy => hKT (hXY ⟨hx,hy⟩))
    (fun x _ => hSf x) (fun x _ => hTf x) (fun x _ y hy => (hright (x,y) hy).2)
    (fun x _ v hv => (hleft (x,v) hv).2) hdiff hdiff'
    hα hα1.le hb.le hAc₀ hAc₁ (zero_lt_one.trans_le hW₀) (zero_lt_one.trans_le hW₁)
    hB₀ hB₁ hgapη hgapξ (add_nonneg hD₀ hD₁) hq hq1 homegaVal M₀ L₀ M₁ L₁ n₀ hθ hθ1 hfirst hsecond hlate
  filter_upwards [hpositive, eventually_ge_atTop n₀] with start hpos hstart
  refine ⟨hpos,?_,?_,?_⟩
  · intro N u hlo hhi
    exact plateGrid_actual_coarse_caps C D μ ν logCoord logCoord hL₀ hL₁ hsize0 hsize1 hLip0 hLip1 k start
      hb.le homegaVal.le homegaVal1 N hlo hhi
  · intro N hN
    exact plateCoarseSet_power_tail C D
      (fun j => (plateGridActualDelayed C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k start b j).1)
      (plateDelayedSeq_refinement C D μ ν band revBand τ hτ start)
      (μ.prod ν) omegaVal (min e₀ e₁) homegaVal (lt_min he₀ he₁) (ENNReal.ofReal (D₀+D₁))
      (plateInitialEnd α start) N hN (fun j hj => hlate start hstart j hj)
  · intro N
    exact plateCoarseSet_row_count
      (fun j => (plateGridActualDelayed C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k start b j).1)
      omegaVal homegaVal.le homegaVal1 (fun j => (plateGridActualDelayed C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k start b j).2) N

end
end FrostmanCube
end Falconer
