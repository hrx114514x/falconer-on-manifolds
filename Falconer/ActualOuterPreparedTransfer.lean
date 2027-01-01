import Falconer.ActualChargedProductClasses
import Falconer.ActualOuterChargedGood

open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal symmDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Quantitative original prepared transfer using the actual two
endpoint classes, source product, physical outer masks, and cap-controlled
original bad-fibre bounds. The abstract class factorization, mask
plateau, measurable good sets and mask truncation error are obtained
from the exact original objects. Only the actual original shell
estimate and geometry/test means remain as inputs. -/
theorem actual_outer_prepared_transfer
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
    (rect : ℕ→Finset L) (Rct : ℕ→L→Set (E×E))
    (hRct : ∀ n j,j∈rect n→MeasurableSet (Rct n j))
    (hRctdis : ∀ n i,i∈rect n→∀ j,j∈rect n→i≠j→Disjoint (Rct n i) (Rct n j))
    (S : ℕ→Set (E×E)) (hS : ∀ n,MeasurableSet (S n))
    (hSsub : ∀ n,S n⊆⋃ j∈rect n,Rct n j)
    (η η' : ℕ→ℝ≥0∞)
    (hfib : ∀ n i,i∈I₀ n→∀ j,j∈J₀ n→
      ∀ desc∈outerMaskDescriptors (A n i) (q n) n (cut n i j),∀ x∈C n i,
      ν {y | (x,y)∈S n ∧ (x,y)∉outerActualAnchorGood n b o C₀ (F n i) 0 desc w}≤η n)
    (hfib' : ∀ n j,j∈J₀ n→∀ i,i∈I₀ n→
      ∀ desc∈outerMaskDescriptors (A' n j) (q n) n (cut n i j),∀ y∈B n j,
      μ {x | (x,y)∈S n ∧ (y,x)∉outerActualAnchorGood n b o C₀ (F' n j) 0 desc
        (fun p=>w p.swap)}≤η' n)
    (weight : ℝ→ℝ) (hweight : Measurable weight) (wmin wmax : ℝ)
    (hmin : 0<wmin) (hwmin : ∀ y,wmin≤weight y) (hwmax : ∀ y,weight y≤wmax)
    (c₀ d₀ Ac Bc e γ ξ : ℝ) (hAc : 0≤Ac) (hBc : 0≤Bc) (he : 0<e) (hξ : 2*ξ<γ)
    (hSupport : ∀ᵐ x ∂(μ.prod ν).restrict Γ, D x∈Icc c₀ d₀)
    (hRate : ∀ n : ℕ, let k := n+1; let ΓN := ⋃ j∈rect k,Rct k j
      (μ.prod ν) (Γ∆ΓN)+(μ.prod ν) (ΓN\S k)+
      (μ (⋃ i∈I₀ k,C k i)ᶜ+ν (⋃ j∈J₀ k,B k j)ᶜ+
        (J₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η k+
        (I₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η' k)≤
        ENNReal.ofReal (Ac*((2:ℝ)^k)^(-e)))
    (hrect : ∀ n : ℕ, ((rect (n+1)).card:ℝ)≤((2:ℝ)^(n+1))^ξ)
    (hShell : ∀ n : ℕ, let k:=n+1;∀ i∈I₀ k,∀ j∈J₀ k,∀ l∈rect k,
      let R := (2:ℝ)^k
      let law := (((chargedOriginalClassLaw μ (C k i)).prod (chargedOriginalClassLaw ν (B k j))).withDensity
        ((Rct k l).indicator (fun p=>ENNReal.ofReal (weight (D p))*
          actualOuterClassPairMask k b o C₀ (A k i) (A' k j) (q k) (cut k i j) 0 (F k i) (F' k j) pole w p))).map D
      (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
        ENNReal.ofReal (Bc*R^(-γ))) :
    ∃ p : ℝ≥0,1<p ∧ ∃ f : ℝ→ℝ, Measurable f ∧ (∀ x,0≤f x) ∧ Integrable f ∧
      MemLp f (p:ℝ≥0∞) volume ∧ ((μ.prod ν).restrict Γ).map D=volume.withDensity (fun x=>ENNReal.ofReal (f x)) := by
  classical
  let classes (n:ℕ) := (I₀ n).product (J₀ n)
  let CB (n:ℕ) (ij:I×J) : Set (E×E) := C n ij.1×ˢB n ij.2
  let m := μ.prod ν
  let ms (n:ℕ) (ij:I×J) := (chargedOriginalClassLaw μ (C n ij.1)).prod (chargedOriginalClassLaw ν (B n ij.2))
  let mask (n:ℕ) (ij:I×J) := actualOuterClassPairMask n b o C₀ (A n ij.1) (A' n ij.2)
    (q n) (cut n ij.1 ij.2) 0 (F n ij.1) (F' n ij.2) pole w
  have hGex (n:ℕ) := actual_outer_charged_good_set μ ν b o C₀ (I₀ n) (J₀ n) (C n) (B n)
    (hC n) (hB n) (hCsub n) (hBsub n) (hCdis n) (hBdis n) (A n) (A' n) (q n) (hq n)
    (cut n) (hc n) (F n) (F' n) (hgood n) (hgood' n) pole w hw (S n) (hS n) (η n) (η' n)
    (hfib n) (hfib' n)
  choose G hG hGS hplateau hGbad using hGex
  haveI hms : ∀ n ij,IsFiniteMeasure (ms n ij) := fun n ij=>by
    letI := chargedOriginalClassLaw_finite μ (C n ij.1)
    letI := chargedOriginalClassLaw_finite ν (B n ij.2)
    dsimp [ms]
    infer_instance
  have hm : m univ≤1 := by dsimp [m]; simp
  have hCB : ∀ n ij,ij∈classes n→MeasurableSet (CB n ij) := fun n ij hij=>
    (hC n ij.1 (Finset.mem_product.mp hij).1).prod (hB n ij.2 (Finset.mem_product.mp hij).2)
  have hCBdis := fun n=>charged_product_class_disjoint (I₀ n) (J₀ n) (C n) (B n) (hCdis n) (hBdis n)
  have hnorm : ∀ n ij,ij∈classes n→m.restrict (CB n ij)=ENNReal.ofReal ((m (CB n ij)).toReal) • ms n ij :=
    fun n ij hij=>charged_product_class_factorization μ ν (C n ij.1) (B n ij.2)
  have hmask : ∀ n ij,ij∈classes n→Measurable (mask n ij) :=
    fun n ij hij=>actualOuterClassPairMask_measurable n b o C₀ (A n ij.1) (A' n ij.2)
      (q n) (cut n ij.1 ij.2) 0 (F n ij.1) (F' n ij.2) pole w hw
  have hmask1 : ∀ n ij,ij∈classes n→∀ x,mask n ij x≤1 := fun n ij hij x=>
    actualOuterClassPairMask_le_one n b o C₀ (A n ij.1) (A' n ij.2)
      (q n) (cut n ij.1 ij.2) 0 (F n ij.1) (F' n ij.2) pole w x
  refine charged_original_transfer_from_class_shells m hm D hD Γ hΓ classes CB hCB hCBdis
    ms hnorm rect Rct hRct hRctdis G hG (fun n=>(hGS n).trans (hSsub n))
    mask hmask hmask1 hplateau weight hweight wmin wmax hmin hwmin hwmax c₀ d₀ Ac Bc e γ ξ
    hAc hBc he hξ hSupport ?_ hrect ?_
  · intro n
    have H := hRate n
    dsimp only at H ⊢
    have hsub : (⋃ j∈rect (n+1),Rct (n+1) j)\G (n+1)⊆
        ((⋃ j∈rect (n+1),Rct (n+1) j)\S (n+1))∪(S (n+1)\G (n+1)) := by
      intro x hx
      by_cases hs : x∈S (n+1)
      · exact Or.inr ⟨hs,hx.2⟩
      · exact Or.inl ⟨hx.1,hs⟩
    have hh := (measure_mono (μ:=m) hsub).trans (measure_union_le _ _)
    refine (add_le_add_left (hh.trans (add_le_add_left (hGbad (n+1)) _)) _).trans ?_
    simpa only [m,add_assoc] using H
  · intro n ij hij l hl
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    exact hShell n ij.1 hi ij.2 hj l hl
end
end Falconer
