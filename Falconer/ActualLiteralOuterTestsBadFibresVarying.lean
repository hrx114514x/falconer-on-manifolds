import Falconer.ActualLiteralOuterTestsBadFibresUniform
import Falconer.ActualLiteralOuterMixedBadUniform
import Falconer.ActualSuffixMixedTestLiteralUniform
import Falconer.ActualLiteralTwoOuterClassesCut
import Falconer.ActualLiteralNamedPolyAbsorb
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
set_option maxHeartbeats 3000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Construct the actual mixed tests on every original occupied class,
uniformly for all rounded σ≥σ₀. Their genuine original projection and
parallel test definitions, radius, measurability, and both complete
outer fibre bad-mass estimates are supplied by the same tests. -/
theorem actualLiteral_outer_tests_and_bad_fibres_uniform_varying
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
      (hJseq:∀ N,0<Jseq N) (hJbound:∀ N,Jseq N≤Cj*((N:ℝ)+1)^pj),
      ∀ (hErrσ:err≤σ₀) (loss:ℕ) (hLoss:250*d+6≤loss),
      ∃ N₀:ℕ,∀ N≥N₀,0<N→∀ σ:ℝ,σ₀≤σ→
      ∀ (μ₀ μ ν:Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (P:ActualLiteralOuterClasses E d N) (s lam κ:ℝ)
      (hP:P.Good b o C μ₀ s err lam κ)
      (G:Set (E×E)) (hG:MeasurableSet G) (w:E×E→DirectionSphere E) (hw:Measurable w)
      (hcap:radialCapEstimate
        (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) G ((d:ℝ)/2) σ N),
      let J := Jseq N
      let R := (2:ℝ)^N
      let A := fun t=>actualDyadicCenteredProfile N d (P.m t)
      let Qprofile := fun t p l=>R^(profileIntervalCost (A t) p p l+2*err+504*σ)
      ∃ F:List ℕ→FullAnchorTests (SuffixAnchorIndex d) E,
      (∀ t∈P.ids,∀ j,(F t).radius j=suffixProjectionRadius R σ c j) ∧
      (∀ t∈P.ids,∀ n j,MeasurableSet ((F t).good n j)) ∧
      (∀ t∈P.ids,
        let ρ := chargedOriginalClassLaw μ₀ (P.X t)
        ∃ PT:FullAnchorTests (SuffixAnchorIndex d) E,
        ∃ odd:∀ j (w : DirectionSphere E),suffixProjectionCovector Φ b o C j (-w)= -suffixProjectionCovector Φ b o C j w,
        ∃ gap:∀ n j (w v:DirectionSphere E),dist w v<4*suffixProjectionRadius R σ c j→
          ∀ xy∈suffixProjectionDomain b o C j,
          ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
            suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
            suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j,
        let T := suffixOriginalProjectionTests Φ b o C ρ R σ J c hc (Qprofile t) odd gap
        F t=suffixMixedTests PT T ∧
        (∀ n p g (hp:p≤N) (hg:g≤p) (j:bCanonicalOccupiedPrefixes (P.leaves t) p),
          PT.good n ((p,p-g,false),j.val)=retainedPhysicalParallelGood Finset.univ Ψ e
            (fun k:bCanonicalOccupiedPrefixes (P.leaves t) p=>e⁻¹ • suffixPhysicalCentre b o (C.descend k.val))
            j (Bfull/(2:ℝ)^g) (directionTestWidth R σ J n p)
            (actualParallelThreshold R σ loss (fun g p=>profileIntervalCost (A t) p g p) g p:ℝ≥0∞)) ∧
        (∀ n p l (hpl:p≤l) (j:List (Fin d→Bool)) (hj:j.length=p) (v:DirectionSphere E),
          v∈T.good n ((p,l-p,true),j)↔
          (ρ.prod ρ) {xy∈suffixPhysicalCube b o (C.descend j)×ˢsuffixPhysicalCube b o (C.descend j) |
              |suffixProjectionCovector Φ b o C ((p,l-p,true),j) v (xy.1-xy.2)|≤
                directionTestWidth R σ J n l}≤ENNReal.ofReal
              (Qprofile t p l*((2:ℝ)^(l-p))⁻¹*(ρ (suffixPhysicalCube b o (C.descend j))).toReal^2))) ∧
      ∀ t∈P.ids,∀ q cutoff:ℕ,0<q→4*cutoff≤N→
        ∀ desc∈outerMaskDescriptors (A t) q N cutoff,∀ x∈P.X t,
          ν {y | (x,y)∈G ∧ (x,y)∉outerActualAnchorGood N b o C (F t) 0 desc w}≤ENNReal.ofReal (R^(-σ)) ∧
          μ {y | (y,x)∈G ∧ (x,y)∉outerActualAnchorGood N b o C (F t) 0 desc (fun p=>w p.swap)}≤ENNReal.ofReal (R^(-σ)) := by
  classical
  obtain ⟨ε,hε,hεδ,H⟩ := actualLiteral_outer_mixed_bad_uniform n hδ hO hB hcB hΨ hflat hSphere hinv hoddΨ r hr
  refine ⟨ε,hε,hεδ,?_⟩
  intro e he heε d b o C Bfull Rball hRball hBfull hBfullR hBfullLow Φ V Z hV hZ hZV hrootZ hΦ hΦsmooth hodd hscaled σ₀ err c hσ₀ herr hc Jseq Cj pj hCj hJseq hJbound hErrσ loss hLoss
  obtain ⟨N₁,H₁⟩ := H e he heε b o C Bfull Rball hRball hBfull hBfullR σ₀ hσ₀
  let U := Ioo (-δ) δ×ˢ(O×ˢB)
  have hU : IsOpen U := isOpen_Ioo.prod (hO.prod hB)
  let S := closedBall (0:E) r
  have heI : e∈Ioo (-δ) δ := ⟨by linarith [hδ],heε.trans_le hεδ⟩
  have hdom : ∀ t∈({e}:Set ℝ),∀ w∈sphere (0:E) 1,∀ x∈S,(t,(w,x))∈U := by
    intro t ht w hw x hx
    have ht' : t=e := ht
    subst t
    exact ⟨heI,hSphere w (by simpa [mem_sphere,dist_zero_right] using hw),hr hx⟩
  obtain ⟨M,hM,K,hK,Htests⟩ := suffix_actual_mixed_tests_literal_uniform hU hΨ
    (I:={e}) (S:=S) isCompact_singleton (isCompact_closedBall _ _) (convex_closedBall _ _) hdom
    e (by simp) b o C hscaled Φ O V Z hO hV hZ hZV hrootZ hSphere hΦsmooth hodd
  let Ctest := max (4*c*(M*Bfull)) (4*c*K)
  have hCtest : 0≤Ctest := (by positivity : 0≤4*c*(M*Bfull)).trans (le_max_left _ _)
  obtain ⟨N₂,H₂⟩ := actualLiteral_dyadic_poly_absorb (mul_nonneg hCtest hCj) (show 0<450*σ₀ by positivity) pj
  let Sdim := (d:ℝ)/2
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hNp σ hσlo μ₀ μ ν iμ₀ iμ iν P s lam κ hP G hG w hw hcap
  let J := Jseq N
  have hJ : 0<J := hJseq N
  let R := (2:ℝ)^N
  let A := fun t=>actualDyadicCenteredProfile N d (P.m t)
  let Qprofile := fun t p l=>R^(profileIntervalCost (A t) p p l+2*err+504*σ)
  have hR : 0<R := by positivity
  have hR1 : 1≤R := one_le_pow₀ (by norm_num)
  have hσ : 0<σ := hσ₀.trans_le hσlo
  have htest : Ctest*J≤R^(450*σ) := by
    calc
      _≤Ctest*(Cj*((N:ℝ)+1)^pj) := mul_le_mul_of_nonneg_left (hJbound N) hCtest
      _=(Ctest*Cj)*((N:ℝ)+1)^pj := by ring
      _≤R^(450*σ₀) := H₂ N (by omega)
      _≤_ := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hsmall : 4*c*(M*Bfull)*R^(50*σ)≤R^(500*σ)/J := by
    apply (le_div_iff₀ hJ).mpr
    calc
      _=(4*c*(M*Bfull)*J)*R^(50*σ) := by ring
      _≤R^(450*σ)*R^(50*σ) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_left _ _) hJ.le).trans htest) (by positivity)
      _=_ := by rw [←Real.rpow_add hR]; congr 1; ring
  have hgap : 4*c*K*J≤R^(450*σ) := (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ.le).trans htest
  have hloss : 2*err+(500*Sdim+4)*σ≤σ*loss := by
    have hlo : (250*(d:ℝ)+6)≤(loss:ℝ) := by exact_mod_cast hLoss
    have hh := mul_le_mul_of_nonneg_right hlo hσ.le
    have hh' : err≤σ := hErrσ.trans hσlo
    dsimp [Sdim]
    nlinarith only [hh,hh']
  have hroot : suffixPhysicalCube b o C⊆V := hrootZ.trans hZV
  have hchoose : ∀ t∈P.ids,∃ F:FullAnchorTests (SuffixAnchorIndex d) E,
      (∀ j,F.radius j=suffixProjectionRadius R σ c j) ∧
      (∀ n j,MeasurableSet (F.good n j)) ∧
      (let ρ := chargedOriginalClassLaw μ₀ (P.X t)
        ∃ PT:FullAnchorTests (SuffixAnchorIndex d) E,
        ∃ odd:∀ j (w : DirectionSphere E),suffixProjectionCovector Φ b o C j (-w)= -suffixProjectionCovector Φ b o C j w,
        ∃ gap:∀ n j (w v:DirectionSphere E),dist w v<4*suffixProjectionRadius R σ c j→
          ∀ xy∈suffixProjectionDomain b o C j,
          ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
            suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
            suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j,
        let T := suffixOriginalProjectionTests Φ b o C ρ R σ J c hc (Qprofile t) odd gap
        F=suffixMixedTests PT T ∧
        (∀ n p g (hp:p≤N) (hg:g≤p) (j:bCanonicalOccupiedPrefixes (P.leaves t) p),
          PT.good n ((p,p-g,false),j.val)=retainedPhysicalParallelGood Finset.univ Ψ e
            (fun k:bCanonicalOccupiedPrefixes (P.leaves t) p=>e⁻¹ • suffixPhysicalCentre b o (C.descend k.val))
            j (Bfull/(2:ℝ)^g) (directionTestWidth R σ J n p)
            (actualParallelThreshold R σ loss (fun g p=>profileIntervalCost (A t) p g p) g p:ℝ≥0∞)) ∧
        (∀ n p l (hpl:p≤l) (j:List (Fin d→Bool)) (hj:j.length=p) (v:DirectionSphere E),
          v∈T.good n ((p,l-p,true),j)↔
          (ρ.prod ρ) {xy∈suffixPhysicalCube b o (C.descend j)×ˢsuffixPhysicalCube b o (C.descend j) |
              |suffixProjectionCovector Φ b o C ((p,l-p,true),j) v (xy.1-xy.2)|≤
                directionTestWidth R σ J n l}≤ENNReal.ofReal
              (Qprofile t p l*((2:ℝ)^(l-p))⁻¹*(ρ (suffixPhysicalCube b o (C.descend j))).toReal^2))) ∧
        ∀ q cutoff:ℕ,0<q→4*cutoff≤N→
          ∀ desc∈outerMaskDescriptors (A t) q N cutoff,∀ x∈P.X t,
            ν {y | (x,y)∈G ∧ (x,y)∉outerActualAnchorGood N b o C F 0 desc w}≤ENNReal.ofReal (R^(-σ)) ∧
            μ {y | (y,x)∈G ∧ (x,y)∉outerActualAnchorGood N b o C F 0 desc (fun p=>w p.swap)}≤ENNReal.ofReal (R^(-σ)) := by
    intro t ht
    obtain ⟨_,_,_,hC⟩ := hP
    obtain ⟨hXm,hXsub,hXpos,hweight,hXeq,hρp,hρsupp,hup,hlow,hmlip,hA0,hALip,hAG⟩ := hC t ht
    let ρ := chargedOriginalClassLaw μ₀ (P.X t)
    letI : IsProbabilityMeasure ρ := hρp
    obtain ⟨PT,odd,gap,hRadius,hPTm,hTm,hFm,hPT,hT⟩ :=
      Htests (P.leaves t) ρ Bfull hBfullLow hR hJ hc hsmall hgap loss
        (fun g p=>profileIntervalCost (A t) p g p) (Qprofile t)
    let T := suffixOriginalProjectionTests Φ b o C ρ R σ J c hc (Qprofile t) odd gap
    let F := suffixMixedTests PT T
    refine ⟨F,hRadius,hFm,⟨PT,odd,gap,rfl,hPT,hT⟩,?_⟩
    intro q cutoff hq hcut desc hd x hx
    exact H₁ N (by omega) hNp σ hσlo (P.leaves t) ρ (P.m t) err herr hup hlow Φ V hV hΦ hΦsmooth hroot hscaled
      J c hJ hc loss (Qprofile t) hloss (fun _ _ _ _=>le_rfl) odd gap PT
      (fun p g hp hg j=>by simpa only [Nat.cast_zero] using hPT 0 p g hp hg j) q cutoff hq hcut desc hd x (hXeq ▸ hx)
      (hPTm 0) μ ν G hG w hw hcap
  choose F₀ hF₀ using hchoose
  let F := fun t:List ℕ=>if ht:t∈P.ids then F₀ t ht else actualLiteralEmptyAnchorTests
  refine ⟨F,?_,?_,?_,?_⟩
  · intro t ht
    simpa only [F, dif_pos ht] using (hF₀ t ht).1
  · intro t ht
    simpa only [F, dif_pos ht] using (hF₀ t ht).2.1
  · intro t ht
    simpa only [F, dif_pos ht] using (hF₀ t ht).2.2.1
  · intro t ht
    simpa only [F, dif_pos ht] using (hF₀ t ht).2.2.2
end
end Falconer
