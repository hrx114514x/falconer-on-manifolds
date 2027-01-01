import Falconer.ActualOuterPhysicalFourier
import Falconer.ActualOuterPreparedBesovTransfer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal symmDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem actual_outer_prepared_physical_besov_transfer
    {d : ℕ} [Nontrivial E] {I J L : Type*}
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (D : E×E→ℝ) (hD : Measurable D)
    (Γ : Set (E×E)) (hΓ : MeasurableSet Γ)
    (I₀ : ℕ→Finset I) (J₀ : ℕ→Finset J) (C : ℕ→I→Set E) (B : ℕ→J→Set E)
    (hC : ∀ n i,i∈I₀ n→MeasurableSet (C n i)) (hB : ∀ n j,j∈J₀ n→MeasurableSet (B n j))
    (hCsub : ∀ n i,i∈I₀ n→C n i⊆suffixPhysicalCube b o C₀)
    (hBsub : ∀ n j,j∈J₀ n→B n j⊆suffixPhysicalCube b o C₀)
    (hCdis : ∀ n i,i∈I₀ n→∀ j,j∈I₀ n→i≠j→Disjoint (C n i) (C n j))
    (hBdis : ∀ n i,i∈J₀ n→∀ j,j∈J₀ n→i≠j→Disjoint (B n i) (B n j))
    (A : ℕ→I→ℕ→ℝ) (A' : ℕ→J→ℕ→ℝ) (q : ℕ→ℕ) (hq : ∀ n,0<q n)
    (cut : ℕ→I→J→ℕ) (hc : ∀ n i,i∈I₀ n→∀ j,j∈J₀ n→4*cut n i j≤n)
    (F : ℕ→I→FullAnchorTests (SuffixAnchorIndex d) E)
    (F' : ℕ→J→FullAnchorTests (SuffixAnchorIndex d) E)
    (hgood : ∀ n i,i∈I₀ n→∀ idx,MeasurableSet ((F n i).good 0 idx))
    (hgood' : ∀ n j,j∈J₀ n→∀ idx,MeasurableSet ((F' n j).good 0 idx))
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (hw : Measurable w)
    (rect : ℕ→Finset L) (Srect Trect : ℕ→L→Set E)
    (hSrect : ∀ n j,j∈rect n→MeasurableSet (Srect n j)) (hTrect : ∀ n j,j∈rect n→MeasurableSet (Trect n j))
    (hRctdis : ∀ n i,i∈rect n→∀ j,j∈rect n→i≠j→Disjoint ((Srect n i×ˢTrect n i)) ((Srect n j×ˢTrect n j)))
    (S : ℕ→Set (E×E)) (hS : ∀ n,MeasurableSet (S n))
    (hSsub : ∀ n,S n⊆⋃ j∈rect n,(Srect n j×ˢTrect n j))
    (η η' : ℕ→ℝ≥0∞)
    (hfib : ∀ n i,i∈I₀ n→∀ j,j∈J₀ n→
      ∀ desc∈outerMaskDescriptors (A n i) (q n) n (cut n i j),∀ x∈C n i,
      ν {y | (x,y)∈S n ∧ (x,y)∉outerActualAnchorGood n b o C₀ (F n i) 0 desc w}≤η n)
    (hfib' : ∀ n j,j∈J₀ n→∀ i,i∈I₀ n→
      ∀ desc∈outerMaskDescriptors (A' n j) (q n) n (cut n i j),∀ y∈B n j,
      μ {x | (x,y)∈S n ∧ (y,x)∉outerActualAnchorGood n b o C₀ (F' n j) 0 desc
        (fun p=>w p.swap)}≤η' n)
    (nθ : ℕ) {c₀ d₀ : ℝ} (hc₀ : 0<c₀) (hd₀ : c₀≤d₀)
    (hSupport : ∀ᵐ x ∂μ.prod ν, D x∈Icc c₀ d₀)
    (Ac Bc e γ ξ : ℝ) (hAc : 0≤Ac) (hBc : 0≤Bc) (he : 0<e) (hξ : 2*ξ<γ)
    (hRate : ∀ n : ℕ, let k := n+1; let ΓN := ⋃ j∈rect k,(Srect k j×ˢTrect k j)
      (μ.prod ν) (Γ∆ΓN)+(μ.prod ν) (ΓN\S k)+
      (μ (⋃ i∈I₀ k,C k i)ᶜ+ν (⋃ j∈J₀ k,B k j)ᶜ+
        (J₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η k+
        (I₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η' k)≤
        ENNReal.ofReal (Ac*((2:ℝ)^k)^(-e)))
    (hrect : ∀ n : ℕ, ((rect (n+1)).card:ℝ)≤((2:ℝ)^(n+1))^ξ)
    (hPhysical : ∀ n : ℕ, let k:=n+1;∀ i∈I₀ k,∀ j∈J₀ k,∀ l∈rect k,
      let R := (2:ℝ)^k
      let amp := actualOuterRectangleAmplitude k b o C₀ (A k i) (A' k j) (q k) (cut k i j)
        (F k i) (F' k j) pole w (Srect k l) (Trect k l)
      (∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
        ‖shellPhysicalTargetAggregate (chargedOriginalClassLaw μ (C k i))
          (chargedOriginalClassLaw ν (B k j)) D (fun p=>(amp p:ℂ)) nθ 1 r‖ₑ^2)≤
          ENNReal.ofReal (Bc*R^(-γ))) :
    ActualBesovPowerLaw ((((μ.prod ν).restrict Γ).map D).withDensity
      (fun x=>ENNReal.ofReal (clippedPhysicalDistanceWeight nθ c₀ d₀ x))) := by
  let Rct (n:ℕ) (l:L) := Srect n l×ˢTrect n l
  let weight := clippedPhysicalDistanceWeight nθ c₀ d₀
  have hweight := clippedPhysicalDistanceWeight_properties nθ hc₀ hd₀
  have hRct : ∀ n j,j∈rect n→MeasurableSet (Rct n j) := fun n l hl=>
    (hSrect n l hl).prod (hTrect n l hl)
  have hSsup : ∀ᵐ x ∂(μ.prod ν).restrict Γ,D x∈Icc c₀ d₀ :=
    ae_mono Measure.restrict_le_self hSupport
  refine actual_outer_prepared_besov_transfer μ ν b o C₀ D hD Γ hΓ I₀ J₀ C B hC hB hCsub hBsub hCdis hBdis
    A A' q hq cut hc F F' hgood hgood' pole w hw rect Rct hRct hRctdis S hS hSsub η η' hfib hfib'
    weight hweight.1 (d₀^(-(nθ:ℝ)/2)) (c₀^(-(nθ:ℝ)/2)) hweight.2.1
    (fun y=>(hweight.2.2.1 y).1) (fun y=>(hweight.2.2.1 y).2) c₀ d₀ Ac Bc e γ ξ
    hAc hBc he hξ hSsup hRate hrect ?_
  intro n
  dsimp only
  intro i hi j hj l hl
  let k:=n+1
  let μ' := chargedOriginalClassLaw μ (C k i)
  let ν' := chargedOriginalClassLaw ν (B k j)
  haveI : IsFiniteMeasure μ' := chargedOriginalClassLaw_finite μ _
  haveI : IsFiniteMeasure ν' := chargedOriginalClassLaw_finite ν _
  have hμac : μ'≪μ := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hνac : ν'≪ν := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hpSupport : ∀ᵐ p ∂μ'.prod ν',D p∈Icc c₀ d₀ :=
    (hμac.prod hνac).ae_le hSupport
  exact (actual_outer_rectangle_fourier_bound k μ' ν' b o C₀ (A k i) (A' k j) (q k) (cut k i j)
    (F k i) (F' k j) pole w hw (Srect k l) (Trect k l) (hSrect k l hl) (hTrect k l hl)
    D hD nθ hc₀ hd₀ hpSupport ((2:ℝ)^k) (by positivity)).trans (hPhysical n i hi j hj l hl)

end
end Falconer
