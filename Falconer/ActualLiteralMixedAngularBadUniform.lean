import Falconer.ActualLiteralOuterMixedHelpers
import Falconer.ActualLiteralProjectionBadPaymentUniform
import Falconer.ActualLiteralProjectionGeometry
import Falconer.ActualLiteralParallelBadPower
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact same-phase mixed actual original angular payment for every
literal outer descriptor, including the additional parallel test.
All thresholds are uniform before class, depth, anchor and cap law. -/
theorem actualLiteral_mixed_angular_bad_uniform
    (n:ℕ) [Fact (Module.finrank ℝ E=n+1)]
    {Ψ:ℝ×(E×E)→ℝ} {O B:Set E} {δ:ℝ} (hδ:0<δ)
    (hO:IsOpen O) (hB:IsOpen B) (hcB:Convex ℝ B)
    (hΨ:ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢB)))
    (hflat:∀ q∈O,∀ x∈B,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (hSphere:∀ w:E,‖w‖=1→w∈O)
    (hinv:∀ a∈Ioo (-δ) δ,∀ q₁∈O,∀ q₂∈O,∀ x∈B,
      radialNormalize q₁=radialNormalize q₂→Ψ (a,(q₁,x))=Ψ (a,(q₂,x)))
    (hoddΨ:∀ a∈Ioo (-δ) δ,∀ q∈O,-q∈O→∀ x∈B,Ψ (a,(-q,x))= -Ψ (a,(q,x)))
    (r:ℝ) (hr:closedBall (0:E) r⊆B) :
    ∃ ε>0, ε≤δ ∧ ∀ e,0<e→e<ε→
      ∀ {d:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
      (Bfull Rball:ℝ) (hRball:2≤Rball) (hBfull:0≤Bfull) (hBfullR:Bfull≤Rball*C.side)
      (σ₀:ℝ) (hσ₀:0<σ₀),∃ N₀:ℕ,∀ N≥N₀,0<N→∀ σ:ℝ,σ₀≤σ→
      ∀ (leaves:Finset (FrostmanCube.GridLeaf d N))
      (ρ:Measure E) [IsFiniteMeasure ρ] (m:ℕ→ℝ) (err:ℝ) (herr:0≤err)
      (hup:∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→
        ρ (suffixPhysicalCube b o (C.descend p))≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err)))
      (hlow:∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→(∃ l∈leaves,l.val.take a=p)→
        ENNReal.ofReal (((2:ℝ)^N)^(-m a-err))≤ρ (suffixPhysicalCube b o (C.descend p)))
      (Φ:E×E→ℝ) (V:Set E) (hV:IsOpen V)
      (hΦ:∀ w∈O,∀ x∈V,Φ (w,x)=e*Ψ (e,(w,e⁻¹ • x)))
      (hΦsmooth:ContDiffOn ℝ ∞ Φ (O×ˢV))
      (hroot:suffixPhysicalCube b o C⊆V)
      (hscaled:∀ x∈suffixPhysicalCube b o C,e⁻¹ • x∈closedBall (0:E) r)
      (J c:ℝ) (hJ:0<J) (hc:0<c) (loss:ℕ) (Q:ℕ→ℕ→ℝ),
      let R := (2:ℝ)^N
      let S := (d:ℝ)/2
      let A := actualDyadicCenteredProfile N d m
      ∀ (hloss:2*err+(500*S+4)*σ≤σ*loss)
      (hQ:∀ p t,p≤t→t≤N→R^(profileIntervalCost A p p t+2*err+504*σ)≤Q p t)
      (hodd : ∀ i (w : DirectionSphere E), suffixProjectionCovector Φ b o C i (-w)=
        -suffixProjectionCovector Φ b o C i w)
      (hgap : ∀ l i (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c i →
        ∀ xy∈suffixProjectionDomain b o C i,
        ‖suffixProjectionCovector Φ b o C i v (xy.1-xy.2)-
          suffixProjectionCovector Φ b o C i w (xy.1-xy.2)‖≤
          suffixProjectionWidth R σ J l i-suffixProjectionWidth R σ J (l+1) i)
      (PT:FullAnchorTests (SuffixAnchorIndex d) E)
      (hPT:∀ p g (hp:p≤N) (hg:g≤p) (j:bCanonicalOccupiedPrefixes leaves p),
        PT.good 0 ((p,p-g,false),j.val)=retainedPhysicalParallelGood Finset.univ Ψ e
          (fun k:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre b o (C.descend k.val))
          j (Bfull/(2:ℝ)^g) (directionTestWidth R σ J 0 p)
          (actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A p g p) g p:ℝ≥0∞))
      (q cutoff:ℕ) (hq:0<q) (hcut:4*cutoff≤N)
      (D:MaskDescriptor) (hD:D∈outerMaskDescriptors A q N cutoff)
      (x:E) (hx:x∈literalCanonicalClassSupport b o C leaves)
      (η:Measure (DirectionSphere E)) [IsFiniteMeasure η] (hη:η univ≤1)
      (hcapS:∀ u r,R⁻¹ ≤ r → r ≤ 1 → η (closedBall u r)≤ENNReal.ofReal (R^σ*r^S))
      (hcapE:∀ u:E,∀ r,R⁻¹ ≤ r → r ≤ 1 →
        (η.map ((↑):DirectionSphere E→E)) (closedBall u r)≤ENNReal.ofReal (R^σ*r^S)),
      let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)
      η (F.good 0 (D,(bCanonicalAmbientLeaf b o C N x).val.take D.1))ᶜ≤ENNReal.ofReal (R^(-σ)) := by
  obtain ⟨c₁,hc₁,ε₁,hε₁,hε₁δ,Hpar⟩ :=
    actualLiteral_parallel_bad_power n hδ hO hB hcB hΨ hflat hSphere hinv hoddΨ r hr
  obtain ⟨ε₂,hε₂,hε₂δ,Hgeom⟩ :=
    actual_projection_phase_covector_inputs Ψ O B (closedBall (0:E) r) hO hB (isCompact_closedBall _ _) hr
      hSphere δ hδ hΨ hflat
  let ε := min ε₁ (ε₂/2)
  have hε : 0<ε := lt_min hε₁ (by positivity)
  refine ⟨ε,hε,(min_le_left _ _).trans hε₁δ,?_⟩
  intro e he heε d b o C Bfull Rball hRball hBfull hBfullR σ₀ hσ₀
  obtain ⟨N₁,H₁⟩ := Hpar e he (heε.trans_le (min_le_left _ _)) b o C Bfull Rball hRball hBfull hBfullR σ₀ hσ₀
  obtain ⟨N₂,H₂⟩ := actualLiteral_projection_mixed_bad_uniform b o C hσ₀
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hNp σ hσlo leaves ρ instρ m err herr hup hlow Φ V hV hΦ hΦsmooth hroot hscaled J c hJ hc loss Q
  dsimp only
  intro hloss hQ hodd hgap PT hPT q cutoff hq hcut D hD x hx η instη hη hcapS hcapE
  let R := (2:ℝ)^N
  let A := actualDyadicCenteredProfile N d m
  let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)
  obtain ⟨p,L,isProj⟩ := D
  obtain ⟨hp,hL,hproj⟩ := actualLiteral_outer_descriptor_span A hq hcut (p,L,isProj) hD
  dsimp only at hp hL hproj
  let P := (bCanonicalAmbientLeaf b o C N x).val.take p
  have hPmem : P∈bCanonicalOccupiedPrefixes leaves p := actualLiteral_ambient_anchor_occupied b o C leaves p hp x hx
  let a : bCanonicalOccupiedPrefixes leaves p := ⟨P,hPmem⟩
  have hP : P.length=p := bCanonicalOccupied_length leaves p hp a
  have hlowP : ENNReal.ofReal (R^(-m p-err))≤ρ (suffixPhysicalCube b o (C.descend P)) :=
    hlow p hp P hP (Finset.mem_image.mp hPmem)
  cases isProj
  · let g := p-L
    have hg : g≤p := Nat.sub_le _ _
    have heq : p-g=L := Nat.sub_sub_self hL
    have hbad := H₁ ((le_max_left _ _).trans hN) hNp p g hg hp leaves a
      (fun j=>hscaled _ (C.descend_subset j.val (suffixPhysicalCentre_mem b o _)))
      ρ η hη m err σ J herr hσlo hJ hcapE
      (fun j=>hlow p hp j.val (bCanonicalOccupied_length leaves p hp j) (Finset.mem_image.mp j.property))
      (fun l hl j=>hup l ((Finset.mem_Icc.mp hl).2.trans hp) (j.val.take l)
        (by rw [List.length_take,bCanonicalOccupied_length leaves p hp j,min_eq_left (Finset.mem_Icc.mp hl).2]))
      loss hloss
    rw [←hPT p g hp hg a,heq] at hbad
    simpa [F,suffixMixedTests,P,a] using hbad
  · let t := p+L
    have hpt : p≤t := Nat.le_add_right _ _
    have ht : t≤N := hproj rfl
    have htl : t-p=L := Nat.add_sub_cancel_left _ _
    let idx : SuffixAnchorIndex d := ((p,t-p,true),P)
    let z := suffixPhysicalCentre b o (C.descend P)
    have hz : z∈suffixPhysicalCube b o C := C.descend_subset P (suffixPhysicalCentre_mem b o _)
    obtain ⟨hm,hInv⟩ := Hgeom e he
      (heε.le.trans (min_le_right _ _)) Φ V hV hΦ z (hroot hz) (hscaled z hz)
    have hcont := suffixProjectionCovector_continuous_actual Φ b o C O V hO hV hroot hSphere hΦsmooth idx
    have hmag : ∀ w, (1:ℝ)/2≤‖(InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C idx w)‖ :=
      fun w=>(hm w).1
    have hb := H₂ N ((le_max_right _ _).trans hN) hNp σ hσlo ρ m err herr p t hpt ht P hP hlowP hup
      Φ J c hJ hc Q hodd hgap PT (hQ p t hpt ht) hcont hmag hInv η hη hcapS
    simpa [F,htl,P] using hb
end
end Falconer
