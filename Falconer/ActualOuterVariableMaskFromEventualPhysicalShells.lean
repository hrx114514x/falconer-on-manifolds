import Falconer.ActualFiniteScaleExtension
import Falconer.ActualOuterVariableMaskFromPhysicalShells
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal symmDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
/-- Actual eventual per-class physical shell and good-fibre estimates
give the global exact weighted shell, paying finitely many early
physical scales by true finite class measures. -/
theorem actual_outer_variable_mask_from_eventual_physical_shells
    {d : ℕ} [Nontrivial E] {I J L : Type*}
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (D : E×E→ℝ) (hD : Measurable D)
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
    (N₀ : ℕ) (ηfinite : ∀ n,η n<⊤) (ηfinite' : ∀ n,η' n<⊤)
    (hRate : ∀ n : ℕ, N₀≤n→ let k := n+1; let ΓN := ⋃ j∈rect k,(Srect k j×ˢTrect k j)
      (μ.prod ν) (ΓN\S k)+
      (μ (⋃ i∈I₀ k,C k i)ᶜ+ν (⋃ j∈J₀ k,B k j)ᶜ+
        (J₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η k+
        (I₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η' k)≤
        ENNReal.ofReal (Ac*((2:ℝ)^k)^(-e)))
    (hrect : ∀ n : ℕ, ((rect (n+1)).card:ℝ)≤((2:ℝ)^(n+1))^ξ)
    (hPhysical : ∀ n : ℕ, N₀≤n→ let k:=n+1;∀ i∈I₀ k,∀ j∈J₀ k,∀ l∈rect k,
      let R := (2:ℝ)^k
      let amp := actualOuterRectangleAmplitude k b o C₀ (A k i) (A' k j) (q k) (cut k i j)
        (F k i) (F' k j) pole w (Srect k l) (Trect k l)
      (∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
        ‖shellPhysicalTargetAggregate (chargedOriginalClassLaw μ (C k i))
          (chargedOriginalClassLaw ν (B k j)) D (fun p=>(amp p:ℂ)) nθ 1 r‖ₑ^2)≤
          ENNReal.ofReal (Bc*R^(-γ))) :
    ActualVariablePreparedMaskShell (μ.prod ν) D nθ (fun n=>⋃ j∈rect n,(Srect n j×ˢTrect n j)) S := by
  classical
  let Rct (n:ℕ) (l:L) := Srect n l×ˢTrect n l
  let v (n:ℕ) : ℝ≥0∞ :=
    let k:=n+1
    let ΓN := ⋃ j∈rect k,Rct k j
    (μ.prod ν) (ΓN\S k)+
      (μ (⋃ i∈I₀ k,C k i)ᶜ+ν (⋃ j∈J₀ k,B k j)ᶜ+
        (J₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η k+
        (I₀ k).card*((k+1)*((k+1)*2)+1:ℕ)*η' k)
  have hv : ∀ n,v n<⊤ := by
    intro n
    dsimp only [v]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,measure_lt_top _ _⟩,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)) (ηfinite _)⟩,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)) (ηfinite' _)⟩⟩
  obtain ⟨Ac',hAc',hRall⟩ := dyadic_eventual_power_extend v e Ac hAc hv N₀ hRate
  let ids (n:ℕ) := (I₀ (n+1)).product ((J₀ (n+1)).product (rect (n+1)))
  let energy (n:ℕ) (i:I×J×L) : ℝ≥0∞ :=
    let k:=n+1
    let R := (2:ℝ)^k
    let amp := actualOuterRectangleAmplitude k b o C₀ (A k i.1) (A' k i.2.1) (q k) (cut k i.1 i.2.1)
      (F k i.1) (F' k i.2.1) pole w (Srect k i.2.2) (Trect k i.2.2)
    ∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
      ‖shellPhysicalTargetAggregate (chargedOriginalClassLaw μ (C k i.1))
        (chargedOriginalClassLaw ν (B k i.2.1)) D (fun p=>(amp p:ℂ)) nθ 1 r‖ₑ^2
  have hEfinite : ∀ n i,i∈ids n→energy n i<⊤ := by
    intro n i hi
    obtain ⟨hi₁,hij⟩ := Finset.mem_product.mp hi
    obtain ⟨hi₂,hi₃⟩ := Finset.mem_product.mp hij
    let k:=n+1
    let μ' := chargedOriginalClassLaw μ (C k i.1)
    let ν' := chargedOriginalClassLaw ν (B k i.2.1)
    letI := chargedOriginalClassLaw_finite μ (C k i.1)
    letI := chargedOriginalClassLaw_finite ν (B k i.2.1)
    have hμac : μ'≪μ := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    have hνac : ν'≪ν := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    have hpSupport : ∀ᵐ p ∂μ'.prod ν',D p∈Icc c₀ d₀ :=
      (hμac.prod hνac).ae_le hSupport
    let amp := actualOuterRectangleAmplitude k b o C₀ (A k i.1) (A' k i.2.1) (q k) (cut k i.1 i.2.1)
      (F k i.1) (F' k i.2.1) pole w (Srect k i.2.2) (Trect k i.2.2)
    have hamp := actualOuterRectangleAmplitude_measurable k b o C₀ (A k i.1) (A' k i.2.1) (q k)
      (cut k i.1 i.2.1) (F k i.1) (F' k i.2.1) pole w hw
      (Srect k i.2.2) (Trect k i.2.2) (hSrect k i.2.2 hi₃) (hTrect k i.2.2 hi₃)
    have hbound : ∀ᵐ p ∂μ'.prod ν',c₀≤D p ∧ 0≤amp p ∧ amp p≤1 :=
      hpSupport.mono (fun p hp=>⟨hp.1,actualOuterRectangleAmplitude_bounds k b o C₀
        (A k i.1) (A' k i.2.1) (q k) (cut k i.1 i.2.1) (F k i.1) (F' k i.2.1) pole w
        (Srect k i.2.2) (Trect k i.2.2) p⟩)
    exact original_physical_shell_finite μ' ν' D hD amp hamp nθ hc₀ hbound (2*Real.pi*(2:ℝ)^k)
  have hEn : ∀ n≥N₀,∀ i∈ids n,energy n i≤ENNReal.ofReal (Bc*((2:ℝ)^(n+1))^(-γ)) := by
    intro n hn i hi
    obtain ⟨hi₁,hij⟩ := Finset.mem_product.mp hi
    obtain ⟨hi₂,hi₃⟩ := Finset.mem_product.mp hij
    exact hPhysical n hn i.1 hi₁ i.2.1 hi₂ i.2.2 hi₃
  obtain ⟨Bc',hBc',hEall⟩ := dyadic_eventual_uniform_power_extend ids energy γ Bc hBc hEfinite N₀ hEn
  refine actual_outer_variable_mask_from_physical_shells μ ν b o C₀ D hD I₀ J₀ C B hC hB hCsub hBsub hCdis hBdis
    A A' q hq cut hc F F' hgood hgood' pole w hw rect Srect Trect hSrect hTrect hRctdis S hS hSsub η η' hfib hfib'
    nθ hc₀ hd₀ hSupport Ac' Bc' e γ ξ hAc' hBc' he hξ hRall hrect ?_
  intro n
  dsimp only
  intro i hi j hj l hl
  exact hEall n (i,j,l) (Finset.mem_product.mpr ⟨hi,Finset.mem_product.mpr ⟨hj,hl⟩⟩)

end
end Falconer
