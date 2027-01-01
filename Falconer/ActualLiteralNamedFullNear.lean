import Falconer.ActualLiteralNamedFullChildDrop
import Falconer.ActualShellNamedNear

open Set MeasureTheory Metric
open scoped ENNReal BigOperators ContDiff ComplexConjugate
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

def ActualLiteralLiftedEndpoint.reachedCoeff (ctx : ActualLiteralNamedContext E d N)
    (a₀ t₀ a b i : ℕ) (P : List (Fin d→Bool)) (u : ActualLiteralLiftedEndpoint E V)
    (j : Fin (endpointWordSplits u.word).length) (w : DirectionSphere E) : ℂ :=
    let r := (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).filter (fun D=>D.1≤b)
    let f := bCanonicalReachedCoeff ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube
      (suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P))
    star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits u.word)[j]).1
      (fun v=>f (gnomonicChart u.pole u.tangent v)) u.scale (shellAxialInverse u.axial w))

def actualLiteralLiftedSplitCost (u₁ u₂ : ActualLiteralLiftedEndpoint E V) (C₁ C₂ : ℝ≥0∞) : ℝ≥0∞ :=
    (((endpointWordSplits u₁.word).length:ℝ≥0∞)*((endpointWordSplits u₂.word).length:ℝ≥0∞))^2*(C₁*C₂)^2

/-- Lifted near rule, preserving all high-A metadata. The actual
child realizes the maximum over original descendant cell labels and
the exact word-split labels, with unchanged cap and W normalization. -/
theorem actualLiteralLiftedNear_transfer
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (a₀ t₀ a b v i : ℕ) (P Q : List (Fin d→Bool)) (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<b) (hb : b=actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v) (hbv : b≤v)
    (hW₁ : 0<u₁.scale) (hW₂ : 0<u₂.scale)
    (hΦ : Measurable ctx.phase)
    (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
    (hB₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
    (hu₁ : ∀ j, Measurable ((u₁.childWord j).symbol ctx a₀ t₀ b i))
    (hu₂ : ∀ j, Measurable ((u₂.childWord j).symbol ctx a₀ t₀ b i))
    (hub₁ : ∀ j x (w : DirectionSphere E), ‖(u₁.childWord j).symbol ctx a₀ t₀ b i (x,w)‖≤1)
    (hub₂ : ∀ j x (w : DirectionSphere E), ‖(u₂.childWord j).symbol ctx a₀ t₀ b i (x,w)‖≤1)
    (C₁ C₂ : ℝ≥0∞) (hC₁ : C₁≠⊤) (hC₂ : C₂≠⊤)
    (hM : 0<ctx.mass a) (hm : 0<ctx.mass b)
    {S : Set E} (hS : MeasurableSet S) (F G : E≃ᵐ E)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (c : ℝ)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(c,(w,x))∈U)
    (o₁ o₂ : E) {h : ℝ} (hh : 0<h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ)) (hne₁ : s₁.Nonempty) (hne₂ : s₂.Nonempty)
    (path₁ path₂ : (Fin d→ℤ)→List (Fin d→Bool))
    (R₀ I A₀ dstep loss₁ loss₂ : ℝ) (hR₀ : 0<R₀)
    (hscale : ((2:ℝ)^v/(2:ℝ)^a)^d=R₀^dstep*((2:ℝ)^v/(2:ℝ)^b)^d)
    (hratio : (ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a)=R₀^(-2*I))
    (hA₀ : A₀=I-dstep/2)
    (hcard₁ : (s₁.card:ℝ)≤R₀^(I+loss₁)) (hcard₂ : (s₂.card:ℝ)≤R₀^(I+loss₂)) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let B₁ := u₁.symbol ctx a₀ t₀ a i
    let B₂ := u₂.symbol ctx a₀ t₀ a i
    let R := (2:ℝ)^v
    let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
    let C := fun (j : NearShellGridPair d) z => actualGraphChild Ψ c R
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o₁ h X j.1))
        (shellGraphCellMeasure S G ctx.measure (nearShellCell ctx.basis o₂ h Y j.2))
        (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S G B₂) z/
          ((ctx.mass b*ctx.mass b:ℝ):ℂ)
    ∀ (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
      (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,ctx.phase (w,x)=c*Ψ (c,(w,F x)))
      (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,ctx.phase (w,y)=c*Ψ (c,(w,G y)))
      (hs₁ : ∀ x∈X,nearShellAddress ctx.basis o₁ h x∈s₁)
      (hs₂ : ∀ y∈Y,nearShellAddress ctx.basis o₂ h y∈s₂)
      (hp₁ : ∀ j∈s₁, (path₁ j).length=b ∧ (path₁ j).take a=P ∧
        nearShellCell ctx.basis o₁ h X j=SuffixParent ctx.basis ctx.origin ctx.cube (path₁ j))
      (hp₂ : ∀ j∈s₂, (path₂ j).length=b ∧ (path₂ j).take a=Q ∧
        nearShellCell ctx.basis o₂ h Y j=SuffixParent ctx.basis ctx.origin ctx.cube (path₂ j))
      (hc₁ : ∀ j∈s₁,∀ l w,‖u₁.reachedCoeff ctx a₀ t₀ a b i (path₁ j) l w‖ₑ≤C₁)
      (hc₂ : ∀ j∈s₂,∀ l w,‖u₂.reachedCoeff ctx a₀ t₀ a b i (path₂ j) l w‖ₑ≤C₂),
      ∃ j∈s₁×ˢs₂, ∃ l : Fin (endpointWordSplits u₁.word).length, ∃ m : Fin (endpointWordSplits u₂.word).length,
      let child := ActualLiteralFullState.lifted a₀ t₀ b v i (path₁ j.1) (path₂ j.2) (u₁.childWord l) (u₂.childWord m)
      ActualLiteralFullState.valid child ∧ (path₁ j.1).take a=P ∧ (path₂ j.2).take a=Q ∧
      ActualNamedStep ctx.profile ctx.q ctx.s N
        (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u₁ u₂)) child.frame .near ∧
      shellNamedH ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase B₁ B₂ d ((2:ℝ)^a) R ≤ ENNReal.ofReal
        ((((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R₀^(-2*A₀+loss₁+loss₂)*(actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal*ctx.fullEnergy child+
          (R/(2:ℝ)^a)^d*((ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a))^2*
            ‖∫ z,farShellTerm ctx.basis o₁ o₂ h k s₁ s₂ (fun j=>C j z) ∂ρ‖) := by
  dsimp only
  intro hXS hYS hP₁ hP₂ hs₁ hs₂ hp₁ hp₂ hc₁ hc₂
  let X : Set E := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y : Set E := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let R := (2:ℝ)^v
  let L := (R/(2:ℝ)^b)^d
  let B₁ := u₁.symbol ctx a₀ t₀ a i
  let B₂ := u₂.symbol ctx a₀ t₀ a i
  let K := (actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal
  let C := fun (j : NearShellGridPair d) z => actualGraphChild Ψ c R
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o₁ h X j.1))
        (shellGraphCellMeasure S G ctx.measure (nearShellCell ctx.basis o₂ h Y j.2))
        (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S G B₂) z/
          ((ctx.mass b*ctx.mass b:ℝ):ℂ)
  let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
  let J₁ := Fin (endpointWordSplits u₁.word).length
  let J₂ := Fin (endpointWordSplits u₂.word).length
  let T := (s₁×ˢs₂)×ˢ(Finset.univ : Finset (J₁×J₂))
  let Echild := fun z : NearShellGridPair d×(J₁×J₂)=>
    ctx.fullEnergy (.lifted a₀ t₀ b v i (path₁ z.1.1) (path₂ z.1.2) (u₁.childWord z.2.1) (u₂.childWord z.2.2))
  haveI : Nonempty J₁ := ⟨⟨0,by rw [endpointWordSplits_length]; positivity⟩⟩
  haveI : Nonempty J₂ := ⟨⟨0,by rw [endpointWordSplits_length]; positivity⟩⟩
  obtain ⟨z,hz,hmax⟩ := T.exists_max_image Echild ((hne₁.product hne₂).product Finset.univ_nonempty)
  have hfinK : actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂≠⊤ := by
    unfold actualLiteralLiftedSplitCost
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)))
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top hC₁ hC₂))
  have hreal : ∀ l ∈ s₁×ˢs₂, L*(∫ z,‖C l z‖^2 ∂ρ) ≤ K*Echild z := by
    intro l hl
    have hl' := Finset.mem_product.mp hl
    let X' := nearShellCell ctx.basis o₁ h X l.1
    let Y' := nearShellCell ctx.basis o₂ h Y l.2
    have hX' : MeasurableSet X' := nearShellCell_measurable _ _ hh (suffixPhysicalCube_measurable _ _ _) _
    have hY' : MeasurableSet Y' := nearShellCell_measurable _ _ hh (suffixPhysicalCube_measurable _ _ _) _
    have hXS' : ∀ x∈X',F x∈S := fun x hx=>hXS x hx.1
    have hYS' : ∀ x∈Y',G x∈S := fun x hx=>hYS x hx.1
    have hP₁' : ∀ w : DirectionSphere E, ∀ x∈X',ctx.phase (w,x)=c*Ψ (c,(w,F x)) := fun w x hx=>hP₁ w x hx.1
    have hP₂' : ∀ w : DirectionSphere E, ∀ x∈Y',ctx.phase (w,x)=c*Ψ (c,(w,G x)) := fun w x hx=>hP₂ w x hx.1
    have H := shellNamedH_eq_actualGraph_real hS F G ctx.measure ctx.measure X' Y' hX' hY' hXS' hYS'
      hU hΨ c (ctx.mass b) (ctx.mass b) hdom ctx.phase ctx.phase B₁ B₂ hΦ hΦ hm₁ hm₂
      hP₁' hP₂' hB₁ hB₂ d (R:=R) (P:=(2:ℝ)^b) (by positivity) (by positivity)
    change shellNamedH ctx.measure ctx.measure X' Y' (ctx.mass b) (ctx.mass b) ctx.phase ctx.phase B₁ B₂ d ((2:ℝ)^b) R = ENNReal.ofReal (L*(∫ z,‖C l z‖^2 ∂ρ)) at H
    have hxe : X'=SuffixParent ctx.basis ctx.origin ctx.cube (path₁ l.1) := (hp₁ _ hl'.1).2.2
    have hye : Y'=SuffixParent ctx.basis ctx.origin ctx.cube (path₂ l.2) := (hp₂ _ hl'.2).2.2
    obtain ⟨j,k,hdrop⟩ := actualLiteralLiftedChild_drop ctx a₀ t₀ a b v i hsplit.le (hbv.trans hv)
      (path₁ l.1) (path₂ l.2) (hp₁ _ hl'.1).1 (hp₂ _ hl'.2).1 u₁ u₂ hW₁ hW₂ hΦ hu₁ hu₂ hub₁ hub₂ hm₁ hm₂ hS F G
      hU hΨ c hdom C₁ C₂ (hxe ▸ hXS') (hye ▸ hYS') (hxe ▸ hP₁') (hye ▸ hP₂')
      (hc₁ _ hl'.1) (hc₂ _ hl'.2)
    rw [←hxe,←hye] at hdrop
    rw [H] at hdrop
    change ENNReal.ofReal (L*(∫ z,‖C l z‖^2 ∂ρ)) ≤ actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂*
      ENNReal.ofReal (Echild (l,j,k)) at hdrop
    rw [←ENNReal.ofReal_toReal hfinK,← ENNReal.ofReal_mul (ENNReal.toReal_nonneg : 0≤K)] at hdrop
    exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (ctx.fullEnergy_nonneg _))).mp hdrop).trans
      (mul_le_mul_of_nonneg_left (hmax (l,j,k) (Finset.mem_product.mpr ⟨hl,Finset.mem_univ _⟩)) ENNReal.toReal_nonneg)
  have hz' := Finset.mem_product.mp (Finset.mem_product.mp hz).1
  refine ⟨z.1,(Finset.mem_product.mp hz).1,z.2.1,z.2.2,
      ⟨(hp₁ _ hz'.1).1,(hp₂ _ hz'.2).1,hbv⟩,(hp₁ _ hz'.1).2.1,(hp₂ _ hz'.2).2.1,?_,?_⟩
  · subst b
    exact ActualNamedStep.near hwidth hv ha₀ hvt hslack hsplit
  · exact shellNamedH_physical_near_actual hS F G ctx.measure ctx.measure X Y
      (suffixPhysicalCube_measurable _ _ _) (suffixPhysicalCube_measurable _ _ _) hXS hYS hU hΨ c
      (ctx.mass a) (ctx.mass a) (ctx.mass b*ctx.mass b) hM hM (mul_pos hm hm) hdom
      ctx.phase ctx.phase B₁ B₂ hΦ hΦ hm₁ hm₂ hP₁ hP₂ hB₁ hB₂ d (R:=R) (P:=(2:ℝ)^a)
      (by positivity) (by positivity) ctx.basis o₁ o₂ hh k s₁ s₂ hs₁ hs₂ K (Echild z) L R₀ I A₀ dstep loss₁ loss₂
      ENNReal.toReal_nonneg (ctx.fullEnergy_nonneg _) (by positivity) hR₀ hscale hratio hA₀ hcard₁ hcard₂ hreal

end
end Falconer
