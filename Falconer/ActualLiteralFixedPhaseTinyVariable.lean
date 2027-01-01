import Falconer.ActualLiteralSmallPreparedShiftedMask
import Falconer.IntrinsicTinyVariableLocalShellShifted
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [IsFiniteMeasure ((volume:Measure E).toSphere)]
/-- The actual fixed phase package supplies the complete tiny original
variable mask contract once its literal per-class physical bound is
established. The only callback is that physical bound on the very
class/test/cut arrays constructed from the original laws; all root
geometry, cap rounding, support, and filter rates are proved here. -/
theorem intrinsicTinyVariableLocalShellShifted_of_actualLiteral_fixed_phase
    (n j JB Jfar:ℕ) [Fact (Module.finrank ℝ E=n+2)]
    (b:OrthonormalBasis (Fin (n+2)) ℝ E) {D:E×E→ℝ} {U:Set E}
    (F:ActualLiteralFixedAffineAnalytic n j JB Jfar D U)
    (rShell:ℝ) (hrShell:0<rShell) (hShell:4*Real.sqrt (n+2:ℕ)*rShell≤ F.e/160)
    (hrShellPhase:rShell≤ F.e/80)
    (s err lam κ β σ₀ σbase ξ:ℝ) (hs:((n+2:ℕ):ℝ)/2<s)
    (herr:0<err) (hlam:0<lam) (hlam1:lam≤1) (hκ:0<κ) (hβ:0<β)
    (hsmall:β+(err+lam+κ)<(s-((n+2:ℕ):ℝ)/2)/4)
    (hσ₀:0<σ₀) (hErrσ:err≤σ₀) (hlamσ:lam≤σ₀) (hσbase:σbase≤σ₀)
    (hξ:2*ξ<β/2)
    (loss:ℕ) (hLoss:250*(n+2)+6≤loss)
    (q:ℕ→ℕ) (σ:ℕ→ℝ) (Nprep:ℕ)
    (hσ:∀ N≥Nprep,σ₀≤σ N) (hq:∀ N,0<q N)
    (hPhysicalFactory:
      ∀ (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (A B:Set E) (x y:E) (R:ℝ),0<R→ x∈A→ y∈B→
      A⊆closedBall x R→B⊆closedBall y R→16*R≤dist x y→
      IsCompact A→IsCompact B→Disjoint A B→
      A⊆ball (0:E) rShell→B⊆ball (0:E) rShell→
      ContinuousOn D (A×ˢB)→(∀ p∈A×ˢB,0<D p)→
      μ Aᶜ=0→ν Bᶜ=0→ FrostmanBound μ s→ FrostmanBound ν s→
      ∀ (ΓN Gs:ℕ→Set (E×E)),
      ∀ C:FrostmanCube (n+2),C.side=4*rShell→suffixPhysicalCentre b 0 C=0→
      suffixPhysicalCube b 0 C⊆closedBall (0:E) (F.e/160)→
      μ (suffixPhysicalCube b 0 C)=1→ν (suffixPhysicalCube b 0 C)=1→
      ∀ P:ActualLiteralOuterGeometryPacketVarying b 0 C μ ν F.Ψ F.e (F.Φ F.e)
        (Real.sqrt (n+2:ℕ)*C.side) s err lam κ β F.c (fun N=>2*(N:ℝ)+4) F.c_pos q σ
        ΓN Gs (actualLiteralBorelRoot F.e F.w₀ F.pole),
      P.loss=loss→ Nprep≤ P.N₀→
      ∃ Nphysical:ℕ,∀ N≥Nphysical,∀ i∈(P.P N).ids,∀ j∈(P.Q N).ids,
        ∀ X Y:Set E,MeasurableSet X→MeasurableSet Y→
        let R:ℝ:=(2:ℝ)^N
        let A':=actualDyadicCenteredProfile N (n+2) ((P.P N).m i)
        let B':=actualDyadicCenteredProfile N (n+2) ((P.Q N).m j)
        let amp:=actualOuterRectangleAmplitude N b 0 C A' B' (q N) (P.cut N i j)
          (P.F N i) (P.F' N j) F.pole (actualLiteralBorelRoot F.e F.w₀ F.pole) X Y
        (∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate
          (chargedOriginalClassLaw μ ((P.P N).X i))
          (chargedOriginalClassLaw ν ((P.Q N).X j)) D (fun p=>(amp p:ℂ)) (n+1) 1 r‖ₑ^2)≤
            ENNReal.ofReal (R^(-β/2))) :
    IntrinsicTinyVariableLocalShellShifted D
      (fun x y=>F.w₀ (smoothPatchPhysicalMorseParameter F.e (x,y)))
      rShell s (((n+2:ℕ):ℝ)/2) σbase ξ (n+1) := by
  classical
  intro μ ν iμ iν A B x y R hR hx hy hAx hBy hsep hA hB hdis hAr hBr hDc hDp hμA hνB hμ hν
    I idx X Y hCount hMeas hDis ΓN hΓsub Gs hG hGeom
  let w:=actualLiteralBorelRoot F.e F.w₀ F.pole
  let wraw:=fun p:E×E=>F.w₀ (smoothPatchPhysicalMorseParameter F.e p)
  have hμRoot:μ (closedBall (0:E) rShell)ᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr (hAr.trans ball_subset_closedBall)) hμA
  have hνRoot:ν (closedBall (0:E) rShell)ᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr (hBr.trans ball_subset_closedBall)) hνB
  have hABnon:(A×ˢB).Nonempty := ⟨(x,y),hx,hy⟩
  obtain ⟨p,hp,hmin⟩ := (hA.prod hB).exists_isMinOn hABnon hDc
  obtain ⟨z,hz,hmax⟩ := (hA.prod hB).exists_isMaxOn hABnon hDc
  let a:=D p
  let b₀:=D z
  have ha:0<a:=hDp p hp
  have hab:a≤b₀:=hmin hz
  have hSupp:∀ᵐ p ∂μ.prod ν,D p∈Icc a b₀ := by
    filter_upwards [ae_iff.mpr (Measure.measure_prod_compl_eq_zero hμA hνB)] with p hp
    exact ⟨hmin hp,hmax hp⟩
  have hSame:∀ N,∀ p∈Gs N,(w p:E)=wraw p := by
    intro N p hp
    have hpAB := hΓsub N ((hG N).2.1 hp)
    have hx' : p.1∈closedBall (0:E) (F.e/80) := ball_subset_closedBall (ball_subset_ball hrShellPhase (hAr hpAB.1))
    have hy' : p.2∈closedBall (0:E) (F.e/80) := ball_subset_closedBall (ball_subset_ball hrShellPhase (hBr hpAB.2))
    have hne:p.1≠p.2:=fun he=>Set.disjoint_left.mp hdis hpAB.1 (he ▸ hpAB.2)
    exact (F.root_touch p.1 hx' p.2 hy' hne).2.1
  obtain ⟨K,rate,hK,hrate,hRate⟩ := hGeom
  have hRate' : ∀ N≥Nprep,(μ.prod ν) ((⋃ i∈idx N,X N i×ˢY N i)\Gs N)≤
      ENNReal.ofReal K*ENNReal.ofReal (((2:ℝ)^N)^(-rate)) := by
    intro N hN
    rw [←ENNReal.ofReal_mul hK]
    exact hRate N
  exact actualLiteral_small_prepared_shifted_mask (by omega) b F.Ψ F.e F.e_pos (F.Φ F.e) F.c F.c_pos w F.outer
    rShell hrShell hShell μ ν hμRoot hνRoot s err lam κ β σ₀ σbase hs herr hlam hlam1 hκ hβ hsmall
    hσ₀ hErrσ hlamσ hσbase loss hLoss hμ hν q σ idx X Y
    (fun N i hi=>(hMeas N i hi).1) (fun N i hi=>(hMeas N i hi).2) hDis Gs (fun N=>(hG N).2.1)
    wraw hSame (ENNReal.ofReal K) ENNReal.ofReal_lt_top rate hrate Nprep hσ hq
    (fun N=>(hG N).1) (fun N _=>(hG N).2.2) hRate' F.pole F.dir_meas D F.D_meas (n+1) ha hab hSupp ξ hξ
    (fun N=>hCount (N+1))
    (hPhysicalFactory μ ν A B x y R hR hx hy hAx hBy hsep hA hB hdis hAr hBr hDc hDp hμA hνB hμ hν ΓN Gs)
end
end Falconer
