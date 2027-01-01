import Falconer.ActualOuterVariableMaskFromEventualPhysicalShells
import Falconer.ActualShiftedPhysicalMaskScale
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
/-- The actual physical outer per-class energy at R=2^N directly
produces the weighted masked shell in the temporary exact distance
coordinate D/(2π). All classes, masks, cutoff, angle and depths remain
the original ones; the fixed weight/Jacobian constant is paid once. -/
theorem actual_outer_shifted_mask_from_eventual_physical_shells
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
      (∫⁻ r in Icc (R/2) (2*R),
        ‖shellPhysicalTargetAggregate (chargedOriginalClassLaw μ (C k i))
          (chargedOriginalClassLaw ν (B k j)) D (fun p=>(amp p:ℂ)) nθ 1 r‖ₑ^2)≤
          ENNReal.ofReal (Bc*R^(-γ))) :
    ActualVariablePreparedMaskShell (μ.prod ν) (shiftedPhysicalDistance D) nθ (fun n=>⋃ j∈rect n,(Srect n j×ˢTrect n j)) S := by

  let a := 2*Real.pi
  have ha : 0<a := by positivity
  have hai : 0<a⁻¹ := inv_pos.mpr ha
  let D' := shiftedPhysicalDistance D
  have hD' : Measurable D' := shiftedPhysicalDistance_measurable hD
  have hc' : 0<a⁻¹*c₀ := mul_pos hai hc₀
  have hd' : a⁻¹*c₀≤a⁻¹*d₀ := mul_le_mul_of_nonneg_left hd₀ hai.le
  have hSupport' : ∀ᵐ p ∂μ.prod ν,D' p∈Icc (a⁻¹*c₀) (a⁻¹*d₀) :=
    hSupport.mono (fun p hp=>⟨mul_le_mul_of_nonneg_left hp.1 hai.le,mul_le_mul_of_nonneg_left hp.2 hai.le⟩)
  let Cscale := a*a⁻¹^(-(nθ:ℝ))
  have hCscale : 0≤Cscale := by positivity
  refine actual_outer_variable_mask_from_eventual_physical_shells μ ν b o C₀ D' hD' I₀ J₀ C B hC hB hCsub hBsub hCdis hBdis
    A A' q hq cut hc F F' hgood hgood' pole w hw rect Srect Trect hSrect hTrect hRctdis S hS hSsub η η' hfib hfib'
    nθ hc' hd' hSupport' Ac (Cscale*Bc) e γ ξ hAc (mul_nonneg hCscale hBc) he hξ N₀ ηfinite ηfinite' hRate hrect ?_
  intro n hn
  dsimp only
  intro i hi j hj l hl
  let k:=n+1
  let R := (2:ℝ)^k
  let μ' := chargedOriginalClassLaw μ (C k i)
  let ν' := chargedOriginalClassLaw ν (B k j)
  let amp := actualOuterRectangleAmplitude k b o C₀ (A k i) (A' k j) (q k) (cut k i j)
    (F k i) (F' k j) pole w (Srect k l) (Trect k l)
  haveI : IsFiniteMeasure μ' := chargedOriginalClassLaw_finite μ _
  haveI : IsFiniteMeasure ν' := chargedOriginalClassLaw_finite ν _
  have hμac : μ'≪μ := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hνac : ν'≪ν := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hpSupp : ∀ᵐ p ∂μ'.prod ν',D p∈Icc c₀ d₀ := (hμac.prod hνac).ae_le hSupport
  have hp : ∀ᵐ p ∂μ'.prod ν',0≤D p := hpSupp.mono (fun p hp=>hc₀.le.trans hp.1)
  have hamp : Measurable amp := actualOuterRectangleAmplitude_measurable k b o C₀ (A k i) (A' k j)
    (q k) (cut k i j) (F k i) (F' k j) pole w hw (Srect k l) (Trect k l) (hSrect k l hl) (hTrect k l hl)
  change (∫⁻ r in Icc ((2*Real.pi*R)/2) (2*(2*Real.pi*R)),
    ‖shellPhysicalTargetAggregate μ' ν' (shiftedPhysicalDistance D) (fun p=>(amp p:ℂ)) nθ 1 r‖ₑ^2)≤_
  rw [shellPhysicalTargetEnergy_shifted μ' ν' D hD (fun p=>(amp p:ℂ)) (Complex.continuous_ofReal.measurable.comp hamp) nθ hp R]
  have hh := hPhysical n hn i hi j hj l hl
  refine (mul_le_mul_left' hh _).trans_eq ?_
  change ENNReal.ofReal Cscale*ENNReal.ofReal (Bc*R^(-γ))=_
  rw [←ENNReal.ofReal_mul hCscale]
  congr 1
  ring
end
end Falconer
