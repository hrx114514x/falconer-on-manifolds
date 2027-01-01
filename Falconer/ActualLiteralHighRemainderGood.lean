import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualLowNamedHighRemainder
import Falconer.ActualNamedShellCoordinate

open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 500000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Aggregate actual high shells into the same original positive
Fourier remainder. Each band supplies a genuine lifted high child
with exact named frame; the finite highest-energy child pays every
band, with no separate assigned high energy. -/
theorem actualLiteralHigh_remainder_select_good
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a t p v i n : ℕ) (hwidth : a+100*ctx.q<t) (ht : t≤N)
    (hp : IsSelectedRepresentative ctx.profile ctx.q N a t p) (hhalf : 2*p≤a+t)
    (hlo : v<t) (hpv : p≤v+1) (hslack : t-v≤ctx.s)
    (good : ActualLiteralFullState E V d→Prop)
    (P Q : List (Fin d→Bool)) (hM : 0<ctx.mass a)
    (hD : Measurable ctx.distance) (hw : Measurable ctx.direction)
    (dmin : ℝ) (hdmin : 0<dmin)
    (hsep : ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
      dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2))
    (κ : ℝ×ℝ×E×E) (hκ₁ : κ.1≠0) (hκ₂ : κ.2.1≠0)
    (hscale : (κ.1*κ.2.1)⁻¹=(2:ℝ)^a)
    (Dframe : FixedFrameMorseParameter E→ℝ) (hDf : Measurable Dframe)
    (w₀ : FixedFrameMorseParameter E→E) (hw₀ : Measurable w₀)
    (hgeom : ∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P, ∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,
      let r := shellCellFrame κ ((actualLowPhysicalLeftCoord κ hκ₁ hκ₂).symm x,(actualLowPhysicalRightCoord κ hκ₁ hκ₂).symm y)
      Dframe r=ctx.distance (x,y) ∧ w₀ r=(ctx.direction (x,y):E))
    (KA err : ℝ) (hKA : 0≤KA) (herr : 0≤err) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let F := actualLowPhysicalLeftCoord κ hκ₁ hκ₂
    let G := actualLowPhysicalRightCoord κ hκ₁ hκ₂
    let μ₁ := shellModelMeasure (ctx.measure.map F.symm) (F.symm '' X) (ctx.mass a)
    let μ₂ := shellModelMeasure (ctx.measure.map G.symm) (G.symm '' Y) (ctx.mass a)
    let a₁ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
      ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
    let a₂ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
      ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
    let μ := ctx.measure.comap ((↑):X→E)
    let ν := ctx.measure.comap ((↑):Y→E)
    let D' := fun xy : X×Y=>ctx.distance (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity ctx.profile ctx.q a t i n (ctx.mass a) D' ctx.tests ctx.pole
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q))
    ∀ (hA : ∀ j∈Finset.Ico v t, ∃ P' Q' : List (Fin d→Bool), ∃ u₁ u₂ : ActualLiteralLiftedEndpoint E V,
      P'.length=p ∧ Q'.length=p ∧ P'.take a=P ∧ Q'.take a=Q ∧
      good (.lifted a t p (j+1) i P' Q' u₁ u₂) ∧
      ENNReal.ofReal (((2:ℝ)^a)⁻¹)*(∫⁻ r in Icc ((2:ℝ)^(j+1)/2) (2*((2:ℝ)^(j+1))),
        ‖shellPhysicalTargetAggregate μ₁ μ₂ (fun z=>Dframe (shellCellFrame κ z))
          (fun z : E×E=>a₁ (z.1,w₀ (shellCellFrame κ z))*star (a₂ (z.2,w₀ (shellCellFrame κ z)))) n ((2:ℝ)^a) r‖ₑ^2) ≤
          ENNReal.ofReal (KA*ctx.fullEnergy (.lifted a t p (j+1) i P' Q' u₁ u₂)+err)),
      ∃ j∈Finset.Ico v t, ∃ P' Q' : List (Fin d→Bool), ∃ u₁ u₂ : ActualLiteralLiftedEndpoint E V,
      let child := ActualLiteralFullState.lifted a t p (j+1) i P' Q' u₁ u₂
      child.valid ∧ P'.take a=P ∧ Q'.take a=Q ∧ good child ∧
      ActualNamedStep ctx.profile ctx.q ctx.s N
        (ActualLiteralFullState.frame (.raw (.positive a t i P Q) : ActualLiteralFullState E V d))
        child.frame .high ∧
      ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r)≤
        ((t-v:ℕ):ℝ)*(KA*ctx.fullEnergy child+err) := by
  dsimp only
  intro hA
  let F := actualLowPhysicalLeftCoord κ hκ₁ hκ₂
  let G := actualLowPhysicalRightCoord κ hκ₁ hκ₂
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let μ₁ := shellModelMeasure (ctx.measure.map F.symm) (F.symm '' X) (ctx.mass a)
  let μ₂ := shellModelMeasure (ctx.measure.map G.symm) (G.symm '' Y) (ctx.mass a)
  let a₁ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (F z.1,z.2):ℂ)
  let a₂ := fun z : E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole (G z.1,z.2):ℂ)
  let T : Finset ℕ := Finset.Ico v t
  let C := fun j : T=>Classical.choose (hA j j.property)
  let D := fun j : T=>Classical.choose (Classical.choose_spec (hA j j.property))
  let U₁ := fun j : T=>Classical.choose (Classical.choose_spec (Classical.choose_spec (hA j j.property)))
  let U₂ := fun j : T=>Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hA j j.property))))
  let Echild := fun j : T=>ctx.fullEnergy (.lifted a t p (j.val+1) i (C j) (D j) (U₁ j) (U₂ j))
  have HC (j : T) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hA j j.property))))
  haveI : Nonempty T := ⟨⟨v,Finset.mem_Ico.mpr ⟨le_rfl,hlo⟩⟩⟩
  obtain ⟨j,hj,hmax⟩ := (Finset.univ : Finset T).exists_max_image Echild Finset.univ_nonempty
  have hj' := Finset.mem_Ico.mp j.property
  refine ⟨j,j.property,C j,D j,U₁ j,U₂ j,⟨(HC j).1,(HC j).2.1,show p≤j.val+1 by omega⟩,
    (HC j).2.2.1,(HC j).2.2.2.1,(HC j).2.2.2.2.1,ActualNamedStep.high hwidth ht hp hhalf (by omega) (by omega) (by omega),?_⟩
  let H := fun _ : ℕ=>KA*Echild j+err
  have hH : ∀ l∈Finset.Ico v t,0≤H l := fun _ _=>add_nonneg (mul_nonneg hKA (ctx.fullEnergy_nonneg _)) herr
  have hA' : ∀ l∈Finset.Ico v t,
      ENNReal.ofReal (((κ.1*κ.2.1)⁻¹)⁻¹)*(∫⁻ r in Icc ((2:ℝ)^(l+1)/2) (2*((2:ℝ)^(l+1))),
        ‖shellPhysicalTargetAggregate ((shellModelMeasure ctx.measure X (ctx.mass a)).map F.symm)
          ((shellModelMeasure ctx.measure Y (ctx.mass a)).map G.symm)
          (fun z=>Dframe (shellCellFrame κ z))
          (fun z : E×E=>a₁ (z.1,w₀ (shellCellFrame κ z))*star (a₂ (z.2,w₀ (shellCellFrame κ z)))) n ((κ.1*κ.2.1)⁻¹) r‖ₑ^2) ≤
          ENNReal.ofReal (H l) := by
    intro l hl
    let l' : T := ⟨l,hl⟩
    rw [hscale,shellModelMeasure_map_equiv,shellModelMeasure_map_equiv]
    exact (HC l').2.2.2.2.2.trans (ENNReal.ofReal_le_ofReal
      (add_le_add_right (mul_le_mul_of_nonneg_left (hmax l' (Finset.mem_univ _)) hKA) err))
  have HB := actualLowNamed_highRemainder_of_normalizedA (N:=N)
    ctx.basis ctx.origin ctx.cube P Q ctx.measure ctx.profile ctx.q a t v i n hlo.le (ctx.mass a) hM
    ctx.distance hD dmin hdmin hsep ctx.tests ctx.pole ctx.direction hw κ hκ₁ hκ₂ hscale Dframe hDf w₀ hw₀ hgeom H hH hA'
  refine HB.trans_eq ?_
  simp only [H,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Echild]

end
end Falconer
