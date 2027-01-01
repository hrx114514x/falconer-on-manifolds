import Falconer.ActualLiteralOuterTestsBadFibresUniform
import Falconer.ActualLiteralTwoOuterClassesTotal
import Falconer.ActualLiteralRoundedFilterRate
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The complete literal mixed-test realization of every actual occupied
class. All data used by the analytic per-class physical shell are
retained, rather than only the good-fibre bound. -/
def ActualLiteralOuterTestsRealization {d N:ℕ}
    (P:ActualLiteralOuterClasses E d N) (μ₀:Measure E)
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (Ψ:ℝ×(E×E)→ℝ) (e:ℝ) (Φ:E×E→ℝ) (Bfull err σ J c:ℝ)
    (hc:0<c) (loss:ℕ) (F:List ℕ→FullAnchorTests (SuffixAnchorIndex d) E) : Prop :=
    let R := (2:ℝ)^N
    let A := fun t=>actualDyadicCenteredProfile N d (P.m t)
    let Qprofile := fun t p l=>R^(profileIntervalCost (A t) p p l+2*err+504*σ)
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
            (Qprofile t p l*((2:ℝ)^(l-p))⁻¹*(ρ (suffixPhysicalCube b o (C.descend j))).toReal^2)))

/-- All actual geometry, original class mass trimming, same phase tests
and uniform rounded fibre costs needed by the shifted physical mask
constructor. Only the actual per-class physical shell energy is not
part of this packet. -/
structure ActualLiteralOuterGeometryPacket {d:ℕ}
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ ν:Measure E)
    (Ψ:ℝ×(E×E)→ℝ) (a:ℝ) (Φ:E×E→ℝ) (Bfull s err lam κ β J c:ℝ)
    (hc:0<c) (q:ℕ→ℕ) (σ:ℕ→ℝ)
    (ΓN Gs:ℕ→Set (E×E)) (w:E×E→DirectionSphere E) where
  P : ∀ N:ℕ,ActualLiteralOuterClasses E d N
  Q : ∀ N:ℕ,ActualLiteralOuterClasses E d N
  cut : ℕ→List ℕ→List ℕ→ℕ
  F : ℕ→List ℕ→FullAnchorTests (SuffixAnchorIndex d) E
  F' : ℕ→List ℕ→FullAnchorTests (SuffixAnchorIndex d) E
  loss : ℕ
  N₀ : ℕ
  Ac : ℝ
  rate : ℝ
  Ac_nonneg : 0≤Ac
  rate_pos : 0<rate
  actual_class : ∀ N≥N₀,0<N ∧ (P N).Good b o C μ s err lam κ ∧ (Q N).Good b o C ν s err lam κ ∧
    ActualLiteralOuterPairCutGood (P N) (Q N) (cut N) β err lam κ
  actual_tests_left : ∀ N≥N₀,ActualLiteralOuterTestsRealization (P N) μ b o C Ψ a Φ Bfull err (σ N) J c hc loss (F N)
  actual_tests_right : ∀ N≥N₀,ActualLiteralOuterTestsRealization (Q N) ν b o C Ψ a Φ Bfull err (σ N) J c hc loss (F' N)
  class_left : ∀ N i,i∈(P N).ids→MeasurableSet ((P N).X i) ∧ (P N).X i⊆suffixPhysicalCube b o C
  class_right : ∀ N i,i∈(Q N).ids→MeasurableSet ((Q N).X i) ∧ (Q N).X i⊆suffixPhysicalCube b o C
  disjoint_left : ∀ N i,i∈(P N).ids→∀ j,j∈(P N).ids→i≠j→Disjoint ((P N).X i) ((P N).X j)
  disjoint_right : ∀ N i,i∈(Q N).ids→∀ j,j∈(Q N).ids→i≠j→Disjoint ((Q N).X i) ((Q N).X j)
  cut_upper : ∀ N i,i∈(P N).ids→∀ j,j∈(Q N).ids→4*cut N i j≤N
  good_left : ∀ N i,i∈(P N).ids→∀ idx,MeasurableSet ((F N i).good 0 idx)
  good_right : ∀ N j,j∈(Q N).ids→∀ idx,MeasurableSet ((F' N j).good 0 idx)
  fibre_left : ∀ N i,i∈(P N).ids→∀ j,j∈(Q N).ids→
    ∀ desc∈outerMaskDescriptors (actualDyadicCenteredProfile N d ((P N).m i)) (q N) N (cut N i j),∀ x∈(P N).X i,
    ν {y | (x,y)∈Gs N ∧ (x,y)∉outerActualAnchorGood N b o C (F N i) 0 desc w}≤
      ENNReal.ofReal (((2:ℝ)^N)^(-σ N))
  fibre_right : ∀ N j,j∈(Q N).ids→∀ i,i∈(P N).ids→
    ∀ desc∈outerMaskDescriptors (actualDyadicCenteredProfile N d ((Q N).m j)) (q N) N (cut N i j),∀ y∈(Q N).X j,
    μ {x | (x,y)∈Gs N ∧ (y,x)∉outerActualAnchorGood N b o C (F' N j) 0 desc (fun p=>w p.swap)}≤
      ENNReal.ofReal (((2:ℝ)^N)^(-σ N))
  bad_rate : ∀ n≥N₀,let k:=n+1;let R:ℝ:=(2:ℝ)^k;let η:=ENNReal.ofReal (R^(-σ k))
    (μ.prod ν) (ΓN k\Gs k)+
      (μ (⋃ i∈(P k).ids,(P k).X i)ᶜ+ν (⋃ j∈(Q k).ids,(Q k).X j)ᶜ+
       ((Q k).ids.card:ℝ≥0∞)*((k+1)*((k+1)*2)+1:ℕ)*η+
       ((P k).ids.card:ℝ≥0∞)*((k+1)*((k+1)*2)+1:ℕ)*η)
      ≤ENNReal.ofReal (Ac*R^(-rate))
end
end Falconer
