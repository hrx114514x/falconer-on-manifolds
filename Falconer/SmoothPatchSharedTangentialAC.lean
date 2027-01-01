import Falconer.SmoothPatchActualExpUnequal
import Falconer.SmoothPatchRelativeRankLocus

namespace Falconer
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal InnerProductSpace
set_option maxHeartbeats 4000000 in
theorem smoothPatch_shared_metric_tangential_ac
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ}
    (G : E → E →L[ℝ] E) (U : Set E) (hU : IsOpen U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (S T T₀ : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hT₀ : IsOpen T₀) (hsub : T₀ ⊆ T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hrev : ∀ p ∈ T₀, (p.2,p.1) ∈ T ∧ Log (p.2,p.1) = -(Ray (1,(p.1,Log p))).2)
    (hGauss : ∀ a b, (a,b) ∈ T → coordinateMetricSpeed G a (Log (a,b)) ≠ 0 →
      HasFDerivAt (fun q => coordinateMetricSpeed G a (Log (a,q)))
        (innerSL ℝ (G b ((coordinateMetricSpeed G a (Log (a,b)))⁻¹ •
          (Ray (1,(a,Log (a,b)))).2))) b ∧
      ⟪G b ((coordinateMetricSpeed G a (Log (a,b)))⁻¹ • (Ray (1,(a,Log (a,b)))).2),
        (coordinateMetricSpeed G a (Log (a,b)))⁻¹ • (Ray (1,(a,Log (a,b)))).2⟫_ℝ = 1)
    (hG : ContDiffOn ℝ ∞ G U)
    (distLaw : E × E → ℝ) (hLaw : Measurable distLaw)
    (hLawEq : ∀ p ∈ T₀, distLaw p = coordinateMetricSpeed G p.2 (Log (p.2,p.1)))

    (ψ φ : EuclideanSpace ℝ (Fin (n+1)) → E)
    (P Q : Set (EuclideanSpace ℝ (Fin (n+1))))
    (hP : IsOpen P) (hQ : IsOpen Q)
    (hψ : ContDiffOn ℝ ∞ ψ P) (hφ : ContDiffOn ℝ ∞ φ Q)
    (hiψ : InjOn ψ P) (hiφ : InjOn φ Q)
    (hcψ : ∀ u ∈ P, Function.Injective (fderiv ℝ ψ u))
    (hcφ : ∀ v ∈ Q, Function.Injective (fderiv ℝ φ v))
    (K L : Set (EuclideanSpace ℝ (Fin (n+1))))
    (hK : IsCompact K) (hL : IsCompact L)
    (hKP : K ⊆ P) (hLQ : L ⊆ Q)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) (hss : ((n+1:ℕ):ℝ)*2-1 < 2*(s:ℝ))
    (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
    (hk : 2 ≤ n+1) :
    let V := {p : E × E | p ∈ T₀ ∧ p.1 ∈ U ∧ p.2 ∈ U ∧ (p.1,0) ∈ S ∧ (p.2,0) ∈ S ∧ p.1 ≠ p.2}
    let A := {p ∈ K ×ˢ L | (ψ p.1,φ p.2) ∈ V ∧
      Log (φ p.2,ψ p.1) ∈ LinearMap.range (fderiv ℝ φ p.2).toLinearMap}
    (((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))).restrict
      ((fun p => (ψ p.1,φ p.2)) '' A)).map distLaw ≪ volume := by
  dsimp
  let V := {p : E × E | p ∈ T₀ ∧ p.1 ∈ U ∧ p.2 ∈ U ∧ (p.1,0) ∈ S ∧ (p.2,0) ∈ S ∧ p.1 ≠ p.2}
  let F := fun p : EuclideanSpace ℝ (Fin (n+1)) × EuclideanSpace ℝ (Fin (n+1)) => (ψ p.1,φ p.2)
  let A := {p ∈ K ×ˢ L | F p ∈ V ∧
      Log (φ p.2,ψ p.1) ∈ LinearMap.range (fderiv ℝ φ p.2).toLinearMap}
  let Eqt := fun p : EuclideanSpace ℝ (Fin (n+1)) × EuclideanSpace ℝ (Fin (n+1)) =>
    LinearMap.range (fderiv ℝ ψ p.1).toLinearMap =
      (LinearMap.range (fderiv ℝ φ p.2).toLinearMap).map
       (fderiv ℝ (fun z => Exp (φ p.2,z)) (Log (φ p.2,ψ p.1))).toLinearMap
  let R := {p ∈ A | Eqt p}
  let Bad := {p ∈ A | ¬ Eqt p}
  have hV : IsOpen V := by
    change IsOpen (T₀ ∩ (Prod.fst ⁻¹' U ∩ (Prod.snd ⁻¹' U ∩
      ((fun p : E × E => (p.1,(0:E))) ⁻¹' S ∩
      ((fun p : E × E => (p.2,(0:E))) ⁻¹' S ∩ {p : E × E | p.1 ≠ p.2})))))
    exact hT₀.inter ((hU.preimage continuous_fst).inter ((hU.preimage continuous_snd).inter
      ((hS.preimage (continuous_fst.prodMk continuous_const)).inter
        ((hS.preimage (continuous_snd.prodMk continuous_const)).inter
          (isClosed_eq continuous_fst continuous_snd).isOpen_compl))))
  let α := μ.restrict (ψ '' K)
  let β := ν.restrict (φ '' L)
  have hRac : ((α.prod β).restrict (F '' R)).map distLaw ≪ volume := by
    apply smoothPatch_chart_rank_locus_ac μ ν distLaw hLaw ψ φ K L hK hL
      (hψ.continuousOn.mono hKP) (hφ.continuousOn.mono hLQ) (hiψ.mono hKP) (hiφ.mono hLQ)
      R (fun p hp => hp.1.1)
    intro p hp'
    obtain ⟨⟨hpKL,hcol,htan⟩,hEq⟩ := hp'
    have hu := hKP hpKL.1
    have hv := hLQ hpKL.2
    have hdψ := hψ.contDiffAt (hP.mem_nhds hu)
    have hdφ := hφ.contDiffAt (hQ.mem_nhds hv)
    have hg : ContinuousAt F p := (hdψ.continuousAt.comp continuous_fst.continuousAt).prodMk
      (hdφ.continuousAt.comp continuous_snd.continuousAt)
    have he : F ⁻¹' V ∈ 𝓝 p := hg.preimage_mem_nhds (hV.mem_nhds hcol)
    have hn : P ×ˢ Q ∩ F ⁻¹' V ∈ 𝓝 p :=
      inter_mem ((hP.prod hQ).mem_nhds ⟨hu,hv⟩) he
    obtain ⟨a,ha,haSub⟩ := Metric.mem_nhds_iff.mp hn
    have haMap (q : EuclideanSpace ℝ (Fin (n+1)) × EuclideanSpace ℝ (Fin (n+1)))
        (hq : q ∈ ball p.1 a ×ˢ ball p.2 a) : q ∈ P ×ˢ Q ∩ F ⁻¹' V := by
      apply haSub
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨mem_ball.mp hq.1,mem_ball.mp hq.2⟩
    have haP : ball p.1 a ⊆ P := fun x hx => (haMap (x,p.2) ⟨hx,mem_ball_self ha⟩).1.1
    have haQ : ball p.2 a ⊆ Q := fun y hy => (haMap (p.1,y) ⟨mem_ball_self ha,hy⟩).1.2
    let H := LinearMap.range (fderiv ℝ φ p.2).toLinearMap
    obtain ⟨e,he,heA,hLocal⟩ := smoothPatch_shared_metric_original_rank_besov
      G U hU hp hsym Exp Log Ray S T T₀ hS hT hT₀ hsub hExp hLog hright hleft hzero hrev hGauss
      hG distLaw hLaw hLawEq p.1 p.2 a ha ψ φ (hψ.mono haP) (hφ.mono haQ) (hiψ.mono haP) (hiφ.mono haQ)
      H (fderiv ℝ ψ p.1) (fderiv ℝ φ p.2)
      (hdψ.differentiableAt (by simp)).hasFDerivAt (hdφ.differentiableAt (by simp)).hasFDerivAt
      (hcψ _ hu) (fun t => by change _ ∈ _; rw [← hEq]; exact ⟨t,rfl⟩)
      (fun η hη => hη) (fun q hq => (haMap q hq).2) hk
    refine ⟨e/4,by positivity,e/4,by positivity,?_⟩
    intro A B hA hB hAs hBs
    obtain ⟨θ,hθ,hθ',ρ,hρm,hρi,hρp,hlaw,D₀,C,hD₀,hC,hmod,hdec⟩ :=
      hLocal μ ν s s.coe_nonneg hss hμ hν A B hA hB hAs hBs
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  have hm : (n:ℝ≥0) < s := by
    exact_mod_cast (show (n:ℝ) < (s:ℝ) from by push_cast at hss; linarith)
  have hn := hμ.null_actual_smooth_exp_unequal (ν := ν) hm Exp Log T S hT hS
    (hLog.of_le (m := 2) (by exact WithTop.coe_le_coe.mpr le_top)) (hExp.of_le (m := 1) (by norm_num)) hright (fun p hp => (hleft p hp).2)
    ψ φ P Q hP hQ (hψ.of_le (m := 2) (by exact WithTop.coe_le_coe.mpr le_top)) (hφ.of_le (m := 2) (by exact WithTop.coe_le_coe.mpr le_top)) K L hK hL hKP hLQ
    (hiψ.mono hKP) (hiφ.mono hLQ) (fun u hu => hcψ u (hKP hu)) (fun v hv => hcφ v (hLQ hv))
  let B' := (fun p : EuclideanSpace ℝ (Fin (n+1)) × EuclideanSpace ℝ (Fin (n+1)) =>
    (φ p.1,ψ p.2)) '' {p ∈ L ×ˢ K | (φ p.1,ψ p.2) ∈ T ∧
        Log (φ p.1,ψ p.2) ∈ LinearMap.range (fderiv ℝ φ p.1).toLinearMap ∧
        LinearMap.range (fderiv ℝ ψ p.2).toLinearMap ≠
          (LinearMap.range (fderiv ℝ φ p.1).toLinearMap).map
            (fderiv ℝ (fun z => Exp (φ p.1,z)) (Log (φ p.1,ψ p.2))).toLinearMap}
  have hBn : (ν.prod μ) B' = 0 := hn
  have hswap : (μ.prod ν) (Prod.swap ⁻¹' B') = 0 := by
    rw [← Measure.prod_swap] at hBn
    exact ((MeasurableEquiv.prodComm (α := E) (β := E)).map_apply B').symm.trans hBn
  have hBad : (μ.prod ν) (F '' Bad) = 0 := by
    apply measure_mono_null _ hswap
    rintro _ ⟨p,⟨⟨hpKL,hpV,hpt⟩,hne⟩,rfl⟩
    exact ⟨(p.2,p.1),⟨⟨hpKL.2,hpKL.1⟩,(hrev _ hpV.1).1,hpt,hne⟩,rfl⟩
  have hBad' : (α.prod β) (F '' Bad) = 0 := by
    change ((μ.restrict (ψ '' K)).prod (ν.restrict (φ '' L))) (F '' Bad) = 0
    rw [Measure.prod_restrict]
    exact le_antisymm ((Measure.restrict_le_self (s := (ψ '' K) ×ˢ (φ '' L))) (F '' Bad) |>.trans_eq hBad) (zero_le _)
  refine Measure.AbsolutelyContinuous.mk ?_
  intro t ht hz
  have hR0 := hRac hz
  rw [Measure.map_apply hLaw ht,Measure.restrict_apply (hLaw ht)] at hR0
  rw [Measure.map_apply hLaw ht,Measure.restrict_apply (hLaw ht)]
  apply measure_mono_null _ (measure_union_null hR0 hBad')
  rintro p ⟨hpt,q,hq,rfl⟩
  by_cases heq : Eqt q
  · exact Or.inl ⟨hpt,q,⟨hq,heq⟩,rfl⟩
  · exact Or.inr ⟨q,⟨hq,heq⟩,rfl⟩

end Falconer
