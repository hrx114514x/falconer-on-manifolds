import Falconer.ActualLiteralOuterClassGeometryPacket
import Falconer.ActualLiteralTwoOuterClassesTotal
import Falconer.ActualLiteralRoundedFilterRate
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- All actual geometry, original class mass trimming, same phase tests
and uniform rounded fibre costs needed by the shifted physical mask
constructor. Only the actual per-class physical shell energy is not
part of this packet. -/
structure ActualLiteralOuterGeometryPacketVarying {d:ℕ}
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ ν:Measure E)
    (Ψ:ℝ×(E×E)→ℝ) (a:ℝ) (Φ:E×E→ℝ) (Bfull s err lam κ β c:ℝ) (J:ℕ→ℝ)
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
  actual_tests_left : ∀ N≥N₀,ActualLiteralOuterTestsRealization (P N) μ b o C Ψ a Φ Bfull err (σ N) (J N) c hc loss (F N)
  actual_tests_right : ∀ N≥N₀,ActualLiteralOuterTestsRealization (Q N) ν b o C Ψ a Φ Bfull err (σ N) (J N) c hc loss (F' N)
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
