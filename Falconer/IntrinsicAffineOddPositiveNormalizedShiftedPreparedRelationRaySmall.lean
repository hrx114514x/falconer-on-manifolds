import Falconer.IntrinsicChargedLocalShellShifted
import Falconer.NormalizedLocalPreparedShifted
import Falconer.SmoothPatchIntrinsicMixedAffineDiffuseChargedShiftedRaySmall
import Falconer.SmoothPatchIntrinsicChargedAffineOriginalShiftedACSmall
import Falconer.PlateExpActualPositivePairCases
import Falconer.PlateExpActualEuclideanPatch
import Falconer.NormalizedLocalPreparedShell
import Falconer.PositiveOriginalComponentRelation
import Falconer.PlateAmbientSwap

namespace Falconer
open Set Metric MeasureTheory Filter ChartedSpace
open scoped Topology ContDiff InnerProductSpace Manifold NNReal ENNReal
set_option maxHeartbeats 4000000 in
theorem exists_intrinsic_affine_odd_positive_normalized_shifted_prepared_relation_with_ray_small
    {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    {Gorig : E→E→L[ℝ] E} {U : Set E} {Q : M→E→ℝ} (z : M) (o : E) (Lnorm : E≃L[ℝ] E)
    {scale : ℝ} (hs : 0 < scale) (hU : IsOpen U) (h0 : (0:E)∈U)
    (hchart : (fun u:E=>o+Lnorm u) '' U ⊆ (chartAt E z).target)
    (hGorig : ContinuousOn Gorig ((fun u:E=>o+Lnorm u) '' U))
    (hG : ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o Lnorm) U)
    (hp : ∀ x∈U,∀ v≠0,0<⟪actualMetricAffinePullback Gorig o Lnorm x v,v⟫_ℝ)
    (hsy : ∀ x∈U,∀ v w,⟪actualMetricAffinePullback Gorig o Lnorm x v,w⟫_ℝ =
      ⟪actualMetricAffinePullback Gorig o Lnorm x w,v⟫_ℝ)
    (hpull : ∀ u∈(fun u:E=>o+Lnorm u) '' U,∀ v:E,
      ⟪Gorig u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (distLaw : E×E→ℝ) (hLaw : Measurable distLaw)
    (hIntrinsic : ∀ p:E×E,p.1∈U→p.2∈U→
      distLaw p=sInf ((fun P : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm p.2))
        ((chartAt E z).symm (o+Lnorm p.1))=>scale*P.length) '' univ)) :
    ∃ δ₁>0, ∃ δ₂>0, ∃ Log Exp : E×E→E, ∃ ExpS ExpT : Set (E×E), ∃ Ray : ℝ×(E×E)→E×E,
      ActualSharedSprayCertificate (actualMetricAffinePullback Gorig o Lnorm) U Exp Log ExpS ExpT Ray δ₁ distLaw ∧ IsOpen ExpS ∧ IsOpen ExpT ∧ ContDiffOn ℝ ∞ Exp ExpS ∧ ContDiffOn ℝ ∞ Log ExpT ∧
      (∀ p∈ExpT,(p.1,Log p)∈ExpS ∧ Exp (p.1,Log p)=p.2) ∧
      (∀ p∈ExpS,(p.1,Exp p)∈ExpT ∧ Log (p.1,Exp p)=p.2) ∧ ball (0:E×E) δ₁⊆ExpT ∧
      ∀ (ε a : ℝ) (ha : 0<a) (haε : a≤ε/2)
        (O : Set E) (hO : IsOpen O) (hSphere : ∀ q:E, ‖q‖=1 → q∈O)
        (Φraw : E×E→ℝ) (hΦ : ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*(a/80))))
        (w₀ : FixedFrameMorseParameter E→E) (hWm : Measurable w₀),
      (∀ x∈closedBall (0:E) (a/80), ∀ y∈closedBall (0:E) (a/80),
        let d := sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y)) => scale * path.length) '' univ)
        let f := fun w => Φraw (w,y)-Φraw (w,x)
        ∃ w:E, ‖w‖=1 ∧ f w=d ∧ f (-w)= -d ∧ ∀ w:E, ‖w‖=1 → -d≤f w ∧ f w≤d) →
      (∀ p ∈ Icc (-(ε/2)) (ε/2) ×ˢ retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
        p.1=a → 0<p.2.2.1 →
        ‖w₀ p‖=1 ∧ Φraw (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2))-Φraw (w₀ p,a • p.2.1) =
          actualAffineIntrinsicZoomDistance Q scale z o Lnorm p) →
      ∀ (rShell:ℝ) (hrShell:0<rShell) (hShellA:rShell≤a/80),
      let w := fun x y : E => w₀ (smoothPatchPhysicalMorseParameter a (x,y))
      let C := {p : E×E | p∈ball (0:E×E) (min (min δ₁ δ₂) rShell) ∧ p.1≠p.2}
      ∀ (k : ℕ) (hk : 2≤k) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (s : ℝ≥0) (hss : ((k:ℕ):ℝ)*2-1<2*(s:ℝ)) (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s)
      (rel : Set (E×E)) (hrel : MeasurableSet rel) (hrelC : rel⊆C) (hpos : 0<(μ.prod ν) rel)
      (hSym : ∀ p∈C,distLaw p=distLaw p.swap)
      (S σ nθ : ℝ) (hS : 0≤S) (hSs : S<s) (hσ : 0<σ) (hnθ : 0≤nθ)
      (hShell : IntrinsicChargedLocalShellShifted distLaw w (max (min δ₁ rShell) (min δ₂ rShell)) s S σ nθ)
      (hDiffuse : ∀ (μ' ν' : Measure E) [IsFiniteMeasure μ'] [IsFiniteMeasure ν'],
        FrostmanBound μ' s → FrostmanBound ν' s →
        (∀ y : E,∀ H : Submodule ℝ E,Module.finrank ℝ H=k →
          μ' ((fun v=>Exp (y,v)) '' ({v | (y,v)∈ExpS}∩H))=0) →
        (∀ y : E,∀ H : Submodule ℝ E,Module.finrank ℝ H=k →
          ν' ((fun v=>Exp (y,v)) '' ({v | (y,v)∈ExpS}∩H))=0) →
        0<(μ'.prod ν') rel → NormalizedLocalPreparedShell μ' ν' (shiftedPhysicalDistance distLaw) rel),
      ∃ Γ⊆rel,MeasurableSet Γ ∧ 0<(μ.prod ν) Γ ∧ ((μ.prod ν).restrict Γ).map distLaw≪volume := by
  obtain ⟨δ₁,hδ₁,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,hMixed⟩ :=
    exists_intrinsic_affine_mixed_diffuse_charged_shifted_AC_with_ray_small z o Lnorm hs hU h0 hchart hGorig hG hp hsy hpull distLaw hLaw hIntrinsic
  obtain ⟨δ₂,hδ₂,hCharged⟩ :=
    exists_intrinsic_affine_charged_same_A_original_shifted_AC_small z o Lnorm hs hU h0 hchart hGorig hG hp hsy hpull distLaw hLaw hIntrinsic
  refine ⟨δ₁,hδ₁,δ₂,hδ₂,Log,Exp,ExpS,ExpT,Ray,hCert,hES,hET,hExp,hLog,hr,hl,hV,?_⟩
  intro ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA w C k hk μ ν iμ iν s hss hμ hν rel hrel hrelC hpos hSym
    S σ nθ hS hSs hσ hnθ hShell hDiffuse
  have hShell₁ := intrinsicChargedLocalShellShifted_mono distLaw w (le_max_left _ _) hShell
  have hShell₂ := intrinsicChargedLocalShellShifted_mono distLaw w (le_max_right _ _) hShell
  let C₁ := {p : E×E | p∈ball (0:E×E) (min δ₁ rShell) ∧ p.1≠p.2}
  let C₂ := {p : E×E | p∈ball (0:E×E) (min δ₂ rShell) ∧ p.1≠p.2}
  have hC₁ : C⊆C₁ := fun p hp=>⟨ball_subset_ball (min_le_min (min_le_left _ _) le_rfl) hp.1,hp.2⟩
  have hC₂ : C⊆C₂ := fun p hp=>⟨ball_subset_ball (min_le_min (min_le_right _ _) le_rfl) hp.1,hp.2⟩
  have hCm : MeasurableSet C := isOpen_ball.measurableSet.inter (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have hCs : ∀ p,p.swap∈C↔p∈C := by
    intro p
    change (p.2,p.1)∈ball (0:E×E) (min (min δ₁ δ₂) rShell) ∧ p.2≠p.1 ↔
      p∈ball (0:E×E) (min (min δ₁ δ₂) rShell) ∧ p.1≠p.2
    simp only [mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff]
    exact ⟨fun h=>⟨⟨h.1.2,h.1.1⟩,h.2.symm⟩,fun h=>⟨⟨h.1.2,h.1.1⟩,h.2.symm⟩⟩
  obtain ⟨P,Q,hP,hQ,hPm,hQm,hPdiff,hQdiff,hCases⟩ := plateExpRank_positive_pair_cases μ ν Exp ExpS hES hExp.continuousOn k rel hrel hpos
  let A₀ := (⋃ n,P n)ᶜ
  let B₀ := (⋃ n,Q n)ᶜ
  let μ₀ := μ.restrict A₀
  let ν₀ := ν.restrict B₀
  let Ap := fun i=>disjointed P i
  let Bp := fun j=>disjointed Q j
  have hAm : MeasurableSet A₀ := (MeasurableSet.iUnion hPm).compl
  have hBm : MeasurableSet B₀ := (MeasurableSet.iUnion hQm).compl
  have hApm : ∀ i,MeasurableSet (Ap i) := MeasurableSet.disjointed hPm
  have hBpm : ∀ j,MeasurableSet (Bp j) := MeasurableSet.disjointed hQm
  rcases hCases with h00 | ⟨i,hi,h10⟩ | ⟨j,hj,h01⟩ | ⟨i,j,hi,hj,h11⟩
  · obtain ⟨Γ,hΓs,hΓ,hΓpos,hΓac⟩ := normalized_local_prepared_positive_original_shifted μ₀ ν₀ distLaw hLaw rel hrel
      (hDiffuse μ₀ ν₀ (hμ.restrict _) (hν.restrict _) hPdiff hQdiff h00)
    exact positive_original_relation_of_component μ ν A₀ B₀ hAm hBm rel Γ hrel hΓ distLaw hLaw (by rw [inter_eq_right.mpr hΓs]; exact hΓpos) hΓac
  · let μp := μ.restrict (Ap i)
    obtain ⟨φ,Qc,L,hQc,hφ,hiφ,hcφ,hL,hLQ,he⟩ :=
      plateExpRankFamily_euclidean_patch Exp Log ExpS ExpT hES hET hExp hLog hl hi
    have heq : μp.restrict (φ '' L)=μp := by
      rw [←he]
      dsimp [μp,Ap]
      rw [Measure.restrict_restrict (hPm i),inter_eq_right.mpr (disjointed_subset P i)]
    have hAC := hMixed ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA φ Qc hQc hφ hiφ hcφ L hL hLQ
      ν₀ μp s (hν.restrict _) (hμ.restrict _) hQdiff S σ nθ hS hSs hσ hnθ hShell₁
    rw [heq] at hAC
    have hAcC : ((ν₀.prod μp).restrict C).map distLaw≪volume :=
      (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ hC₁) hLaw)).trans hAC
    have hAcSwap := original_restricted_AC_swap μp ν₀ C distLaw hLaw hCs hSym hAcC
    exact positive_original_relation_of_component μ ν (Ap i) B₀ (hApm i) hBm rel C hrel hCm distLaw hLaw
      (by rw [inter_eq_left.mpr hrelC]; exact h10) hAcSwap
  · let νp := ν.restrict (Bp j)
    obtain ⟨φ,Qc,L,hQc,hφ,hiφ,hcφ,hL,hLQ,he⟩ :=
      plateExpRankFamily_euclidean_patch Exp Log ExpS ExpT hES hET hExp hLog hl hj
    have heq : νp.restrict (φ '' L)=νp := by
      rw [←he]
      dsimp [νp,Bp]
      rw [Measure.restrict_restrict (hQm j),inter_eq_right.mpr (disjointed_subset Q j)]
    have hAC := hMixed ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA φ Qc hQc hφ hiφ hcφ L hL hLQ
      μ₀ νp s (hμ.restrict _) (hν.restrict _) hPdiff S σ nθ hS hSs hσ hnθ hShell₁
    rw [heq] at hAC
    have hAcC : ((μ₀.prod νp).restrict C).map distLaw≪volume :=
      (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ hC₁) hLaw)).trans hAC
    exact positive_original_relation_of_component μ ν A₀ (Bp j) hAm (hBpm j) rel C hrel hCm distLaw hLaw
      (by rw [inter_eq_left.mpr hrelC]; exact h01) hAcC
  · let μp := μ.restrict (Ap i)
    let νp := ν.restrict (Bp j)
    obtain ⟨ψ,Pc,K,hPc,hψ,hiψ,hcψ,hK,hKP,heP⟩ :=
      plateExpRankFamily_euclidean_patch Exp Log ExpS ExpT hES hET hExp hLog hl hi
    obtain ⟨φ,Qc,L,hQc,hφ,hiφ,hcφ,hL,hLQ,heQ⟩ :=
      plateExpRankFamily_euclidean_patch Exp Log ExpS ExpT hES hET hExp hLog hl hj
    have heqP : μp.restrict (ψ '' K)=μp := by
      rw [←heP]
      dsimp [μp,Ap]
      rw [Measure.restrict_restrict (hPm i),inter_eq_right.mpr (disjointed_subset P i)]
    have heqQ : νp.restrict (φ '' L)=νp := by
      rw [←heQ]
      dsimp [νp,Bp]
      rw [Measure.restrict_restrict (hQm j),inter_eq_right.mpr (disjointed_subset Q j)]
    have heK : k-1+1=k := Nat.sub_add_cancel (by omega)
    -- Reindex the actual Euclidean charts only by the dimension equality.
    have hAC : (((μp.restrict (ψ '' K)).prod (νp.restrict (φ '' L))).restrict C₂).map distLaw≪volume := by
      -- k≥2 allows the indexed theorem with n+1=k.
      obtain ⟨n,rfl⟩ : ∃ n : ℕ,k=n+1 := ⟨k-1,heK.symm⟩
      exact hCharged ε a ha haε O hO hSphere Φraw hΦ w₀ hWm hExt hTouch rShell hrShell hShellA
        ψ φ Pc Qc hPc hQc hψ hφ hiψ hiφ hcψ hcφ K L hK hL hKP hLQ μp νp s hss
        (hμ.restrict _) (hν.restrict _) hk S σ nθ hS hSs hσ hnθ hShell₂
    rw [heqP,heqQ] at hAC
    have hAcC : ((μp.prod νp).restrict C).map distLaw≪volume :=
      (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ hC₂) hLaw)).trans hAC
    exact positive_original_relation_of_component μ ν (Ap i) (Bp j) (hApm i) (hBpm j) rel C hrel hCm distLaw hLaw
      (by rw [inter_eq_left.mpr hrelC]; exact h11) hAcC
end Falconer
