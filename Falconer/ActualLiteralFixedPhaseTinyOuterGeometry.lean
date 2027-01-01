import Falconer.ActualLiteralFixedAffineAnalytic
import Falconer.ActualLiteralOuterTinyGeometry
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [IsFiniteMeasure ((volume:Measure E).toSphere)]
/-- For a genuine tiny separated original support pair, choose the
fixed nonunit physical A frame, and keep a full extra terminal-cell
radius of room. The exact Borel original distance and stationary
root equal the analytic frame representatives on the original
product. No cell-dependent physical scales or root choices occur. -/
theorem actualLiteral_fixed_phase_tiny_outer_geometry
    (n j JB Jfar:ℕ) [Fact (Module.finrank ℝ E=n+2)]
    {D:E×E→ℝ} {U:Set E} (F:ActualLiteralFixedAffineAnalytic n j JB Jfar D U)
    (rShell:ℝ) (hrShell:0<rShell) (hrTiny:rShell≤ F.e*F.sep/320) (hrTiny':rShell≤ F.e/160)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B:Set E) (x₀ y₀:E) (R:ℝ) (hR:0<R) (hx:x₀∈A) (hy:y₀∈B)
    (hA:A⊆closedBall x₀ R) (hB:B⊆closedBall y₀ R) (hsep:16*R≤dist x₀ y₀)
    (hdis:Disjoint A B) (hAr:A⊆ball (0:E) rShell) (hBr:B⊆ball (0:E) rShell)
    (hμA:μ Aᶜ=0) (hνB:ν Bᶜ=0) (hDp:∀ p∈A×ˢB,0<D p) :
    ∃ p:ℝ×ℝ×E×E,∃ hp₁:0<p.1,∃ hp₂:0<p.2.1,
      p.1=F.e ∧ p.1≤ F.ε/2 ∧ p.1<F.εB ∧
      p∈actualLiteralPhysicalPtest (actualLiteralHighPtest (E:=E) F.Rloc F.γ F.Bmax) F.e F.Rloc
        (closedBall (0:E) (F.e/80)) ∧
      p.1*p.2.1=dist x₀ y₀/F.sep ∧
      let L := actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne'
      let G := actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne'
      (∀ u∈closedBall (0:E) F.Rloc,∀ v∈closedBall (0:E) F.Rloc,
        (shellCellFrame p (u,v)).2∈retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))) ∧
      (∀ᵐ x ∂μ,x∈closedBall x₀ R) ∧ (∀ᵐ y ∂ν,y∈closedBall y₀ R) ∧
      (∀ x∈closedBall x₀ (R+R),L.symm x∈closedBall (0:E) F.Rloc ∧
        p.1⁻¹ • x∈closedBall (0:E) (1/10)) ∧
      (∀ y∈closedBall y₀ (R+R),G.symm y∈closedBall (0:E) F.Rloc ∧
        p.1⁻¹ • y∈closedBall (0:E) (1/10)) ∧
      (∀ w∈sphere (0:E) 1,∀ x∈closedBall (0:E) (1/10),
        (p.1,(w,x))∈Ioo (-F.ε) F.ε×ˢ(F.O×ˢball (0:E) (1/4))) ∧
      (∀ᵐ z ∂μ.prod ν,0≤D z) ∧
      (∀ᵐ z ∂μ.prod ν,
        let f:=shellCellFrame p (L.symm z.1,G.symm z.2)
        actualLiteralBorelFrameDistance D f=D z ∧ F.w₀ f=(actualLiteralBorelRoot F.e F.w₀ F.pole z:E)) := by
  have hne:x₀≠y₀:=fun he=>Set.disjoint_left.mp hdis hx (he ▸ hy)
  have hxRoot:x₀∈closedBall (0:E) rShell:=ball_subset_closedBall (hAr hx)
  have hyRoot:y₀∈closedBall (0:E) rShell:=ball_subset_closedBall (hBr hy)
  have hBmax:F.sep≤ F.Bmax:=by rw [F.Bmax_eq]; exact le_max_left _ _
  have hWide:R+R≤dist x₀ y₀/8:=by linarith
  obtain ⟨p,hP,hpe,hp₂,hphys,hL,hG,hGeo,hFrame⟩ :=
    actualLiteral_outer_tiny_geometry F.e F.Rloc F.γ F.sep F.Bmax rShell F.e_pos F.e_one F.γ_pos F.sep_pos
      F.Rloc_eq F.separation_margin hBmax hrShell hrTiny hrTiny' x₀ y₀ hxRoot hyRoot hne
      (closedBall x₀ (R+R)) (closedBall y₀ (R+R)) (closedBall_subset_closedBall hWide) (closedBall_subset_closedBall hWide)
  have hp₁:0<p.1:=by rw [hpe];exact F.e_pos
  have hpε:p.1≤ F.ε/2:=by rw [hpe];exact F.e_phase
  have hpB:p.1<F.εB:=by rw [hpe];exact F.e_B
  let L:=actualLowPhysicalLeftCoord p hp₁.ne' hp₂.ne'
  let G:=actualLowPhysicalRightCoord p hp₁.ne' hp₂.ne'
  have hPhysTest := actualLiteralPhysicalPtest_mem _ F.e F.Rloc (closedBall (0:E) (F.e/80)) p hP hpe hp₁ hp₂
    (fun u hu v hv=>⟨(hGeo u hu v hv).1,(hGeo u hu v hv).2.1,(hGeo u hu v hv).2.2.1⟩)
  have hμ:∀ᵐ x ∂μ,x∈closedBall x₀ R := (ae_iff.mpr hμA).mono (fun x hx=>hA hx)
  have hν:∀ᵐ y ∂ν,y∈closedBall y₀ R := (ae_iff.mpr hνB).mono (fun y hy=>hB hy)
  have hzero:(0:E)∈closedBall (0:E) F.Rloc:=mem_closedBall_self F.Rloc_pos.le
  have hnorm (x:E) (hx:x∈closedBall (0:E) (F.e/80)) :
      p.1⁻¹ • x∈closedBall (0:E) (1/10) := by
    rw [mem_closedBall,dist_zero_right,hpe,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr F.e_pos)]
    rw [mem_closedBall,dist_zero_right] at hx
    calc
      _≤ F.e⁻¹*(F.e/80) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr F.e_pos.le)
      _=1/80 := by field_simp [F.e_pos.ne']
      _≤_ := by norm_num
  have hProd:∀ᵐ z ∂μ.prod ν,z∈A×ˢB :=
    ae_iff.mpr (Measure.measure_prod_compl_eq_zero hμA hνB)
  refine ⟨p,hp₁,hp₂,hpe,hpε,hpB,hPhysTest,hphys,
    (fun u hu v hv=>(hGeo u hu v hv).2.2.2),hμ,hν,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hLx:L.symm x∈closedBall (0:E) F.Rloc:=hL ⟨x,hx,rfl⟩
    have hxPhase:x∈closedBall (0:E) (F.e/80):=by
      have hh := (hGeo (L.symm x) hLx 0 hzero).1
      change L (L.symm x)∈closedBall (0:E) (F.e/80) at hh
      rwa [L.apply_symm_apply] at hh
    exact ⟨hLx,hnorm x hxPhase⟩
  · intro y hy
    have hGy:G.symm y∈closedBall (0:E) F.Rloc:=hG ⟨y,hy,rfl⟩
    have hyPhase:y∈closedBall (0:E) (F.e/80):=by
      have hh := (hGeo 0 hzero (G.symm y) hGy).2.1
      change G (G.symm y)∈closedBall (0:E) (F.e/80) at hh
      rwa [G.apply_symm_apply] at hh
    exact ⟨hGy,hnorm y hyPhase⟩
  · intro w hw x hx
    refine ⟨⟨by linarith [F.ε_pos],by linarith [F.ε_pos]⟩,
      F.sphere_O w (by simpa only [mem_sphere,dist_zero_right] using hw),
      closedBall_subset_ball (by norm_num) hx⟩
  · exact hProd.mono (fun z hz=>(hDp z hz).le)
  · filter_upwards [hProd] with z hz
    have hx':z.1∈closedBall (0:E) (F.e/80):=
      closedBall_subset_closedBall (by linarith [F.e_pos,hrTiny']) (ball_subset_closedBall (hAr hz.1))
    have hy':z.2∈closedBall (0:E) (F.e/80):=
      closedBall_subset_closedBall (by linarith [F.e_pos,hrTiny']) (ball_subset_closedBall (hBr hz.2))
    have hne':z.1≠z.2:=fun he=>Set.disjoint_left.mp hdis hz.1 (he ▸ hz.2)
    change actualLiteralBorelFrameDistance D (shellCellFrame p (L.symm z.1,G.symm z.2))=D z ∧
      F.w₀ (shellCellFrame p (L.symm z.1,G.symm z.2))=(actualLiteralBorelRoot F.e F.w₀ F.pole z:E)
    rw [hFrame z.1 z.2]
    exact ⟨actualLiteralBorelFrameDistance_canonical D F.e F.e_pos z.1 z.2 hne',
      (F.root_touch z.1 hx' z.2 hy' hne').2.1.symm⟩
end
end Falconer
