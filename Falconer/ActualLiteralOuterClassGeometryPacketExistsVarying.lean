import Falconer.ActualLiteralOuterClassGeometryPacketVarying
import Falconer.ActualLiteralOuterTestsBadFibresVarying
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Uniform actual literal geometry, including both class populations
and the same rounded test/bad-fibre rate for the outer original mask. -/
theorem exists_actualLiteral_outer_geometry_packet_varying
    (n:ℕ) [Fact (Module.finrank ℝ E=n+1)]
    {Ψ:ℝ×(E×E)→ℝ} {O B:Set E} {δ:ℝ} (hδ:0<δ)
    (hO:IsOpen O) (hB:IsOpen B) (hcB:Convex ℝ B)
    (hΨ:ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢB)))
    (hflat:∀ q∈O,∀ x∈B,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (hSphere:∀ w:E,‖w‖=1→w∈O)
    (hinv:∀ a∈Ioo (-δ) δ,∀ q₁∈O,∀ q₂∈O,∀ x∈B,
      radialNormalize q₁=radialNormalize q₂ → Ψ (a,(q₁,x))=Ψ (a,(q₂,x)))
    (hoddΨ:∀ a∈Ioo (-δ) δ,∀ q∈O,-q∈O→∀ x∈B,Ψ (a,(-q,x))= -Ψ (a,(q,x)))
    (r:ℝ) (hr:closedBall (0:E) r⊆B) :
    ∃ ε>0, ε≤δ ∧ ∀ e,0<e→e<ε→
      ∀ {d:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
      (Bfull Rball:ℝ) (hRball:2≤Rball) (hBfull:0≤Bfull) (hBfullR:Bfull≤Rball*C.side)
      (hBfullLow:Real.sqrt d*C.side≤Bfull)
      (Φ:E×E→ℝ) (V Z:Set E) (hV:IsOpen V) (hZ:IsCompact Z) (hZV:Z⊆V)
      (hrootZ:suffixPhysicalCube b o C⊆Z)
      (hΦ:∀ w∈O,∀ x∈V,Φ (w,x)=e*Ψ (e,(w,e⁻¹ • x)))
      (hΦsmooth:ContDiffOn ℝ ∞ Φ (O×ˢV))
      (hodd:∀ w:E,‖w‖=1→∀ z∈V,Φ (-w,z)= -Φ (w,z))
      (hscaled:∀ x∈suffixPhysicalCube b o C,e⁻¹ • x∈closedBall (0:E) r)
      (σ₀ err c:ℝ) (hσ₀:0<σ₀) (herr:0≤err) (hc:0<c)
      (Jseq:ℕ→ℝ) (Cj:ℝ) (pj:ℕ) (hCj:0≤Cj)
      (hJseq:∀ N,0<Jseq N) (hJbound:∀ N,Jseq N≤Cj*((N:ℝ)+1)^pj)
      (hErrσ:err≤σ₀) (loss:ℕ) (hLoss:250*d+6≤loss),
      ∀ (hd:0<d) (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hμroot:μ (suffixPhysicalCube b o C)=1) (hνroot:ν (suffixPhysicalCube b o C)=1)
      (s lam κ β:ℝ) (hs:(d:ℝ)/2<s) (herrp:0<err) (hlam:0<lam) (hlam1:lam≤1)
      (hlamσ:lam≤σ₀) (hκ:0<κ) (hβ:0<β) (hsmall:β+(err+lam+κ)<(s-(d:ℝ)/2)/4)
      (hμ:FrostmanBound μ s) (hν:FrostmanBound ν s)
      (q:ℕ→ℕ) (σ:ℕ→ℝ) (ΓN Gs:ℕ→Set (E×E)) (w:E×E→DirectionSphere E) (hw:Measurable w)
      (K:ℝ≥0∞) (hK:K<⊤) (rateg:ℝ) (hrateg:0<rateg) (Nprep:ℕ)
      (hσ:∀ N≥Nprep,σ₀≤σ N) (hq:∀ N≥Nprep,0<q N)
      (hG:∀ N≥Nprep,MeasurableSet (Gs N))
      (hcap:∀ N≥Nprep,radialCapEstimate
        (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) (Gs N) ((d:ℝ)/2) (σ N) N)
      (hgeom:∀ N≥Nprep,(μ.prod ν) (ΓN N\Gs N)≤K*ENNReal.ofReal (((2:ℝ)^N)^(-rateg))),
      ∃ P : ActualLiteralOuterGeometryPacketVarying b o C μ ν Ψ e Φ Bfull s err lam κ β c Jseq hc q σ ΓN Gs w,
        P.loss=loss ∧ Nprep≤P.N₀ := by
  classical
  obtain ⟨ε,hε,hεδ,H⟩ := actualLiteral_outer_tests_and_bad_fibres_uniform_varying n hδ hO hB hcB hΨ hflat hSphere hinv hoddΨ r hr
  refine ⟨ε,hε,hεδ,?_⟩
  intro e he heε d b o C Bfull Rball hRball hBfull hBfullR hBfullLow Φ V Z hV hZ hZV hrootZ hΦ hΦsmooth hodd hscaled σ₀ err c hσ₀ herr hc Jseq Cj pj hCj hJseq hJbound hErrσ loss hLoss hd μ ν iμ iν hμroot hνroot s lam κ β hs herrp hlam hlam1 hlamσ hκ hβ hsmall hμ hν q σ ΓN Gs w hw K hK rateg hrateg Nprep hσ hq hG hcap hgeom
  obtain ⟨Ntest,Htest⟩ := H e he heε b o C Bfull Rball hRball hBfull hBfullR hBfullLow Φ V Z hV hZ hZV hrootZ hΦ hΦsmooth hodd hscaled σ₀ err c hσ₀ herr hc Jseq Cj pj hCj hJseq hJbound hErrσ loss hLoss
  obtain ⟨Nclass,hNclass,P,Q,cut,hEarly,hActual,hCL,hCR,hDL,hDR,hcut⟩ :=
    actualLiteral_two_outer_classes_total hd b o C μ ν hμroot hνroot s err lam κ β hs herrp hlam hlam1 hκ hβ hsmall hμ hν (max Nprep Ntest)
  have hNprep : Nprep≤Nclass := (le_max_left _ _).trans hNclass
  have hNtest : Ntest≤Nclass := (le_max_right _ _).trans hNclass
  have hChooseL : ∀ N≥Nclass,∃ F:List ℕ→FullAnchorTests (SuffixAnchorIndex d) E,
    ActualLiteralOuterTestsRealization (P N) μ b o C Ψ e Φ Bfull err (σ N) (Jseq N) c hc loss F ∧
    ∀ t∈(P N).ids,∀ q cutoff:ℕ,0<q→4*cutoff≤N→
        ∀ desc∈outerMaskDescriptors (actualDyadicCenteredProfile N d ((P N).m t)) q N cutoff,∀ x∈(P N).X t,
          ν {y | (x,y)∈Gs N ∧ (x,y)∉outerActualAnchorGood N b o C (F t) 0 desc w}≤ENNReal.ofReal (((2:ℝ)^N)^(-σ N)) := by
    intro N hN
    have hN' := hNprep.trans hN
    obtain ⟨F,hR,hm,hT,hBad⟩ := Htest N (hNtest.trans hN) (hActual N hN).1 (σ N) (hσ N hN') μ μ ν (P N) s lam κ (hActual N hN).2.1 (Gs N) (hG N hN') w hw (hcap N hN')
    refine ⟨F,⟨hR,hm,hT⟩,?_⟩
    intro t ht q cutoff hq hcut desc hd x hx
    exact (hBad t ht q cutoff hq hcut desc hd x hx).1
  have hChooseR : ∀ N≥Nclass,∃ F:List ℕ→FullAnchorTests (SuffixAnchorIndex d) E,
    ActualLiteralOuterTestsRealization (Q N) ν b o C Ψ e Φ Bfull err (σ N) (Jseq N) c hc loss F ∧
    ∀ t∈(Q N).ids,∀ q cutoff:ℕ,0<q→4*cutoff≤N→
        ∀ desc∈outerMaskDescriptors (actualDyadicCenteredProfile N d ((Q N).m t)) q N cutoff,∀ x∈(Q N).X t,
          μ {y | (y,x)∈Gs N ∧ (x,y)∉outerActualAnchorGood N b o C (F t) 0 desc (fun p=>w p.swap)}≤ENNReal.ofReal (((2:ℝ)^N)^(-σ N)) := by
    intro N hN
    have hN' := hNprep.trans hN
    obtain ⟨F,hR,hm,hT,hBad⟩ := Htest N (hNtest.trans hN) (hActual N hN).1 (σ N) (hσ N hN') ν μ ν (Q N) s lam κ (hActual N hN).2.2.1 (Gs N) (hG N hN') w hw (hcap N hN')
    refine ⟨F,⟨hR,hm,hT⟩,?_⟩
    intro t ht q cutoff hq hcut desc hd x hx
    exact (hBad t ht q cutoff hq hcut desc hd x hx).2
  choose F₀ hFL using hChooseL
  choose F₁ hFR using hChooseR
  let F := fun N:ℕ=>if hN:Nclass≤N then F₀ N hN else fun _=>actualLiteralEmptyAnchorTests
  let F' := fun N:ℕ=>if hN:Nclass≤N then F₁ N hN else fun _=>actualLiteralEmptyAnchorTests
  obtain ⟨Ac,hAc,rate,hrate,N₀,hN₀,hRate⟩ := actualLiteral_outer_rounded_filter_rate b o C μ ν s err lam κ σ₀ hlam hlamσ σ P Q ΓN Gs K hK rateg hrateg Nclass
    (fun N hN=>(hActual N hN).2.1) (fun N hN=>(hActual N hN).2.2.1)
    (fun N hN=>hσ N (hNprep.trans hN)) (fun N hN=>hgeom N (hNprep.trans hN))
  refine ⟨⟨P,Q,cut,F,F',loss,N₀,Ac,rate,hAc,hrate,(fun N hN=>hActual N (hN₀.trans hN)),
    ?_,?_,hCL,hCR,hDL,hDR,hcut,?_,?_,?_,?_,hRate⟩,rfl,hNprep.trans hN₀⟩
  · intro N hN
    simpa only [F,dif_pos (hN₀.trans hN)] using (hFL N (hN₀.trans hN)).1
  · intro N hN
    simpa only [F',dif_pos (hN₀.trans hN)] using (hFR N (hN₀.trans hN)).1
  · intro N i hi idx
    by_cases hN:Nclass≤N
    · simpa only [F,dif_pos hN] using (hFL N hN).1.2.1 i hi 0 idx
    · rw [(hEarly N (lt_of_not_ge hN)).1] at hi; simp at hi
  · intro N j hj idx
    by_cases hN:Nclass≤N
    · simpa only [F',dif_pos hN] using (hFR N hN).1.2.1 j hj 0 idx
    · rw [(hEarly N (lt_of_not_ge hN)).2] at hj; simp at hj
  · intro N i hi j hj desc hd x hx
    by_cases hN:Nclass≤N
    · simpa only [F,dif_pos hN] using (hFL N hN).2 i hi (q N) (cut N i j) (hq N (hNprep.trans hN)) (hcut N i hi j hj) desc hd x hx
    · rw [(hEarly N (lt_of_not_ge hN)).1] at hi; simp at hi
  · intro N j hj i hi desc hd y hy
    by_cases hN:Nclass≤N
    · simpa only [F',dif_pos hN] using (hFR N hN).2 j hj (q N) (cut N i j) (hq N (hNprep.trans hN)) (hcut N i hi j hj) desc hd y hy
    · rw [(hEarly N (lt_of_not_ge hN)).2] at hj; simp at hj
end
end Falconer
