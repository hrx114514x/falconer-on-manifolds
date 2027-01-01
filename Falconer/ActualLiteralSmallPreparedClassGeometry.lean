import Falconer.ActualLiteralFixedAffineAnalytic
import Falconer.ActualCommonSmallRoot
import Falconer.ActualLiteralRadialCapSameRootRounded
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The exact original common half-open root and both literal class
families are now constructed for any tiny prepared pair. The
stationary direction used by the preparation may be the raw vector;
the actual Borel sphere representative gives identically the same
original cap on every prepared pair. All rounded tests use J=2N+4. -/
theorem actualLiteral_small_prepared_class_geometry
    {d:ℕ} (hd:0<d) (b:OrthonormalBasis (Fin d) ℝ E)
    (Ψ:ℝ×(E×E)→ℝ) (e:ℝ) (he:0<e) (Φ:E×E→ℝ)
    (c:ℝ) (hc:0<c) (w:E×E→DirectionSphere E)
    (hOuter:ActualLiteralFixedOuterGeometryRule Ψ e Φ c hc w)
    (rShell:ℝ) (hrShell:0<rShell) (hShell:4*Real.sqrt d*rShell≤e/160)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμRoot:μ (closedBall (0:E) rShell)ᶜ=0) (hνRoot:ν (closedBall (0:E) rShell)ᶜ=0)
    (s err lam κ β σ₀ σbase:ℝ) (hs:(d:ℝ)/2<s) (herr:0<err) (hlam:0<lam)
    (hlam1:lam≤1) (hκ:0<κ) (hβ:0<β) (hsmall:β+(err+lam+κ)<(s-(d:ℝ)/2)/4)
    (hσ₀:0<σ₀) (hErrσ:err≤σ₀) (hlamσ:lam≤σ₀) (hσbase:σbase≤σ₀)
    (loss:ℕ) (hLoss:250*d+6≤loss)
    (hμ:FrostmanBound μ s) (hν:FrostmanBound ν s)
    (q:ℕ→ℕ) (σ:ℕ→ℝ) (ΓN Gs:ℕ→Set (E×E))
    (wraw:E×E→E) (hSame:∀ N,∀ p∈Gs N,(w p:E)=wraw p)
    (K:ℝ≥0∞) (hK:K<⊤) (rate:ℝ) (hrate:0<rate) (Nprep:ℕ)
    (hσ:∀ N≥Nprep,σ₀≤σ N) (hq:∀ N≥Nprep,0<q N)
    (hG:∀ N≥Nprep,MeasurableSet (Gs N))
    (hCap:∀ N≥Nprep,radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>wraw (x,y)) (fun y x=>wraw (x,y))) (Gs N) ((d:ℝ)/2) σbase N)
    (hGeom:∀ N≥Nprep,(μ.prod ν) (ΓN N\Gs N)≤K*ENNReal.ofReal (((2:ℝ)^N)^(-rate))) :
    ∃ C:FrostmanCube d,C.side=4*rShell ∧ suffixPhysicalCentre b 0 C=0 ∧
      suffixPhysicalCube b 0 C⊆closedBall (0:E) (e/160) ∧
      μ (suffixPhysicalCube b 0 C)=1 ∧ ν (suffixPhysicalCube b 0 C)=1 ∧
      ∃ P:ActualLiteralOuterGeometryPacketVarying b 0 C μ ν Ψ e Φ (Real.sqrt d*C.side)
        s err lam κ β c (fun N=>2*(N:ℝ)+4) hc q σ ΓN Gs w,
        P.loss=loss ∧ Nprep≤P.N₀ := by
  have hμ':μ (closedBall (0:E) ((2*rShell)/2))ᶜ=0 := by simpa only [show 2*rShell/2=rShell by ring] using hμRoot
  have hν':ν (closedBall (0:E) ((2*rShell)/2))ᶜ=0 := by simpa only [show 2*rShell/2=rShell by ring] using hνRoot
  obtain ⟨C,hSide,hCentre,_,hRoot,hμC,hνC⟩ :=
    actual_common_small_root b 0 (show 0<2*rShell by positivity) μ ν hμ' hν'
  have hSide' : C.side=4*rShell := by rw [hSide]; ring
  have hRootZ : suffixPhysicalCube b 0 C⊆closedBall (0:E) (e/160) :=
    hRoot.trans (closedBall_subset_closedBall (by nlinarith only [hShell]))
  let Bfull:=Real.sqrt d*C.side
  let Rball:=max 2 (Real.sqrt d)
  have hBfull:0≤Bfull:=mul_nonneg (Real.sqrt_nonneg _) C.pos.le
  have hBfullR:Bfull≤Rball*C.side :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) C.pos.le
  let Jseq:=fun N:ℕ=>2*(N:ℝ)+4
  have hJ:∀ N,0<Jseq N := by intro N; dsimp [Jseq]; positivity
  have hJbound:∀ N,Jseq N≤(4:ℝ)*((N:ℝ)+1)^1 := by
    intro N
    dsimp [Jseq]
    have hN:0≤(N:ℝ):=Nat.cast_nonneg _
    nlinarith
  have hBorelCap:∀ N≥Nprep,radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) (Gs N) ((d:ℝ)/2) (σ N) N := by
    intro N hN
    exact actualLiteral_radial_cap_of_same_root_rounded μ ν (Gs N) (fun p=>(w p:E)) wraw
      (hSame N) ((d:ℝ)/2) σbase (σ N) (hσbase.trans (hσ N hN)) N (hCap N hN)
  obtain ⟨P,hLoss',hPrep⟩ := hOuter b 0 C Bfull Rball (le_max_left _ _) hBfull hBfullR le_rfl (hRootZ.trans (closedBall_subset_closedBall (by linarith)))
    σ₀ err hσ₀ herr.le Jseq 4 1 (by norm_num) hJ hJbound hErrσ loss hLoss hd μ ν hμC hνC
    s lam κ β hs herr hlam hlam1 hlamσ hκ hβ hsmall hμ hν q σ ΓN Gs K hK rate hrate Nprep hσ hq hG hBorelCap hGeom
  exact ⟨C,hSide',hCentre,hRootZ,hμC,hνC,P,hLoss',hPrep⟩
end
end Falconer
