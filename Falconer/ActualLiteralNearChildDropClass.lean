import Falconer.ActualLiteralNamedFullChildDrop
import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualNamedShellReachedDrop
import Falconer.ActualShellNamedHighDirect

open Set MeasureTheory Metric
open scoped ENNReal BigOperators ContDiff ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- In one actual original child, the unchanged lifted parent
symbol pays a finite family of literal lifted descendant words;
all reached derivative factors are independent of spatial position.
The selected real child is a genuine maximum over the exact word
splits, not an independent induction-energy premise. -/
theorem actualLiteralLiftedChild_drop_class
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (a₀ t₀ a b v i : ℕ) (hab : a≤b) (hbN : b≤N)
    (P Q : List (Fin d→Bool)) (hP : P.length=b) (hQ : Q.length=b)
    (u₁ u₂ : ActualLiteralLiftedEndpoint E V) (hW₁ : 0<u₁.scale) (hW₂ : 0<u₂.scale)
    (hΦ : Measurable ctx.phase)
    (hu₁ : ∀ j, Measurable ((u₁.childWord j).symbol ctx a₀ t₀ b i))
    (hu₂ : ∀ j, Measurable ((u₂.childWord j).symbol ctx a₀ t₀ b i))
    (hb₁ : ∀ j x (w : DirectionSphere E), ‖(u₁.childWord j).symbol ctx a₀ t₀ b i (x,w)‖≤1)
    (hb₂ : ∀ j x (w : DirectionSphere E), ‖(u₂.childWord j).symbol ctx a₀ t₀ b i (x,w)‖≤1)
    (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
    {S : Set E} (hS : MeasurableSet S) (F G : E≃ᵐ E)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (c : ℝ)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(c,(w,x))∈U) (C₁ C₂ : ℝ≥0∞)
    (K : Set E) (hK : MeasurableSet K) (hclass : ∀ᵐ x ∂ctx.measure,x∈K) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P∩K
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q∩K
    let r := (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).filter (fun D=>D.1≤b)
    let f₁ := bCanonicalReachedCoeff ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube
      (suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P))
    let f₂ := bCanonicalReachedCoeff ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube
      (suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend Q))
    let c₁ := fun (j : Fin (endpointWordSplits u₁.word).length) (w : DirectionSphere E)=>
      star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits u₁.word)[j]).1
        (fun v=>f₁ (gnomonicChart u₁.pole u₁.tangent v)) u₁.scale (shellAxialInverse u₁.axial w))
    let c₂ := fun (j : Fin (endpointWordSplits u₂.word).length) (w : DirectionSphere E)=>
      star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits u₂.word)[j]).1
        (fun v=>f₂ (gnomonicChart u₂.pole u₂.tangent v)) u₂.scale (shellAxialInverse u₂.axial w))
    ∀ (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
      (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,ctx.phase (w,x)=c*Ψ (c,(w,F x)))
      (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,ctx.phase (w,y)=c*Ψ (c,(w,G y)))
      (hc₁ : ∀ j w,‖c₁ j w‖ₑ≤C₁) (hc₂ : ∀ j w,‖c₂ j w‖ₑ≤C₂),
      ∃ j : Fin (endpointWordSplits u₁.word).length,
      ∃ k : Fin (endpointWordSplits u₂.word).length,
      let child := ActualLiteralFullState.lifted a₀ t₀ b v i P Q (u₁.childWord j) (u₂.childWord k)
      shellNamedH ctx.measure ctx.measure X Y (ctx.mass b) (ctx.mass b) ctx.phase ctx.phase
        (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i) d ((2:ℝ)^b) ((2:ℝ)^v) ≤
      (((endpointWordSplits u₁.word).length:ℝ≥0∞)*((endpointWordSplits u₂.word).length:ℝ≥0∞))^2*
      (C₁*C₂)^2*ENNReal.ofReal (ctx.fullEnergy child) := by
  dsimp only
  intro hXS hYS hP₁ hP₂ hc₁ hc₂
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P∩K
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q∩K
  let I := Fin (endpointWordSplits u₁.word).length
  let J := Fin (endpointWordSplits u₂.word).length
  let Echild := fun j : I×J=>ctx.fullEnergy (.lifted a₀ t₀ b v i P Q (u₁.childWord j.1) (u₂.childWord j.2))
  have hn₁ : 0<(endpointWordSplits u₁.word).length := by
    rw [endpointWordSplits_length]
    positivity
  have hn₂ : 0<(endpointWordSplits u₂.word).length := by
    rw [endpointWordSplits_length]
    positivity
  haveI : Nonempty I := ⟨⟨0,hn₁⟩⟩
  haveI : Nonempty J := ⟨⟨0,hn₂⟩⟩
  obtain ⟨z,hz,hmax⟩ := (Finset.univ : Finset (I×J)).exists_max_image Echild Finset.univ_nonempty
  refine ⟨z.1,z.2,?_⟩
  have hH : ∀ (j : I) (k : J), shellNamedH ctx.measure ctx.measure X Y (ctx.mass b) (ctx.mass b)
      ctx.phase ctx.phase ((u₁.childWord j).symbol ctx a₀ t₀ b i) ((u₂.childWord k).symbol ctx a₀ t₀ b i)
      d ((2:ℝ)^b) ((2:ℝ)^v) ≤ ENNReal.ofReal (Echild z) := by
    intro j k
    have H := shellNamedH_eq_actualGraph_real hS F G ctx.measure ctx.measure X Y
      ((suffixPhysicalCube_measurable _ _ _).inter hK) ((suffixPhysicalCube_measurable _ _ _).inter hK) hXS hYS hU hΨ c
      (ctx.mass b) (ctx.mass b) hdom ctx.phase ctx.phase ((u₁.childWord j).symbol ctx a₀ t₀ b i)
      ((u₂.childWord k).symbol ctx a₀ t₀ b i) hΦ hΦ (hu₁ j) (hu₂ k) hP₁ hP₂ (hb₁ j) (hb₂ k)
      d (R:=(2:ℝ)^v) (P:=(2:ℝ)^b) (by positivity) (by positivity)
    have hfin := H.trans_ne ENNReal.ofReal_ne_top
    have heq : ENNReal.ofReal (Echild (j,k)) = shellNamedH ctx.measure ctx.measure X Y (ctx.mass b) (ctx.mass b)
      ctx.phase ctx.phase ((u₁.childWord j).symbol ctx a₀ t₀ b i) ((u₂.childWord k).symbol ctx a₀ t₀ b i)
      d ((2:ℝ)^b) ((2:ℝ)^v) := by
      change ENNReal.ofReal ((shellNamedH ctx.measure ctx.measure
        (SuffixParent ctx.basis ctx.origin ctx.cube P) (SuffixParent ctx.basis ctx.origin ctx.cube Q)
        (ctx.mass b) (ctx.mass b) ctx.phase ctx.phase ((u₁.childWord j).symbol ctx a₀ t₀ b i)
        ((u₂.childWord k).symbol ctx a₀ t₀ b i) d ((2:ℝ)^b) ((2:ℝ)^v)).toReal)=_
      rw [shellNamedH_original_class_inter ctx.measure ctx.measure _ _ K K hclass hclass]
      exact ENNReal.ofReal_toReal hfin
    rw [←heq]
    exact ENNReal.ofReal_le_ofReal (hmax (j,k) (Finset.mem_univ _))
  have H := shellNamedH_reached_blocks_drop (Finset.univ : Finset I) (Finset.univ : Finset J)
    hS F G ctx.measure ctx.measure X Y ((suffixPhysicalCube_measurable _ _ _).inter hK) ((suffixPhysicalCube_measurable _ _ _).inter hK)
    hXS hYS hU hΨ c (ctx.mass b) (ctx.mass b) hdom ctx.phase ctx.phase
    (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
    (fun j=>(u₁.childWord j).symbol ctx a₀ t₀ b i) (fun j=>(u₂.childWord j).symbol ctx a₀ t₀ b i)
    _ _ hΦ hΦ hm₁ hm₂ (fun j _=>hu₁ j) (fun j _=>hu₂ j) (fun j _=>hb₁ j) (fun j _=>hb₂ j) hP₁ hP₂
    (fun x hx w=>u₁.reached ctx a₀ t₀ a b i hab hbN P hP hW₁ x hx.1 w)
    (fun x hx w=>u₂.reached ctx a₀ t₀ a b i hab hbN Q hQ hW₂ x hx.1 w)
    d (R:=(2:ℝ)^v) (P:=(2:ℝ)^b) (by positivity) (by positivity) C₁ C₂ (ENNReal.ofReal (Echild z))
    (fun j _=>hc₁ j) (fun j _=>hc₂ j) (fun j _ k _=>hH j k)
  simpa only [Finset.card_univ,I,J,Fintype.card_fin] using H

end
end Falconer
