import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualLowNamedTransition

open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Select the greatest actual low-band D child in the same fixed
context. The high-frequency remainder is the literal original
full-list weighted distance law, not a separately assigned bound. -/
theorem actualLiteralNamedLow_transfer :
    ∃ Cstar : ℝ, 0≤Cstar ∧ ∀ {d N : ℕ} [Nontrivial E]
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a t p v i n : ℕ) (hwidth : a+100*ctx.q<t) (ht : t≤N)
    (hp : IsSelectedRepresentative ctx.profile ctx.q N a t p) (hbranch : 2*p≤a+t)
    (hav : a<v) (hvt : v+ctx.s≤t)
    (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
    (hM : 0<ctx.mass a) (hD : Measurable ctx.distance)
    (dmin dmax : ℝ) (hdmin : 0<dmin) (hdmax : 0<dmax)
    (hsep : ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
      dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2) ∧ (2:ℝ)^a*ctx.distance (xy.1,xy.2)≤dmax)
    (hG : MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a t i ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
    (hG' : ∀ j,MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a j (i+1) ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
    (hC : 2*Real.pi≤ctx.cutoff)
    (K₁ K₂ : ℝ) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hMass₁ : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ctx.mass a*K₁)
    (hMass₂ : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q)≤ctx.mass a*K₂),
    let μ := ctx.measure.comap ((↑):SuffixParent ctx.basis ctx.origin ctx.cube P→E)
    let ν := ctx.measure.comap ((↑):SuffixParent ctx.basis ctx.origin ctx.cube Q→E)
    let D' := fun xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q=>ctx.distance (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity ctx.profile ctx.q a t i n (ctx.mass a) D' ctx.tests ctx.pole
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q))
    ∃ j∈Finset.Ico a v,
      let child := ActualLiteralNamedState.positive a (j+1) (i+1) P Q
      ActualLiteralNamedState.valid child ∧ ActualNamedStep ctx.profile ctx.q ctx.s N
          (ActualLiteralNamedState.frame (.positive a t i P Q : ActualLiteralNamedState E d)) child.frame .low ∧
      ctx.positiveEnergy a t i P Q ≤
        (2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2))*
        ((dmin^(-(n:ℝ)/2)*K₁*K₂)^2+
          Cstar*(dmin^(-(n:ℝ)/2))^2*((v-a:ℕ):ℝ)*ctx.energy child+
          ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r)) := by
  obtain ⟨Cstar,hCstar,H⟩ := actual_low_named_transition (E:=E)
  refine ⟨Cstar,hCstar,?_⟩
  intro d N inst ctx iρ a t p v i n hw ht hp hb hav hvt P Q hP hQ hM hD dmin dmax hdmin hdmax hsep hG hG' hC K₁ K₂ hK₁ hK₂ hMass₁ hMass₂
  dsimp only
  let e := fun j=>ctx.positiveEnergy a (j+1) (i+1) P Q
  have hne : (Finset.Ico a v).Nonempty := ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,hav⟩⟩
  obtain ⟨j,hj,hmax⟩ := (Finset.Ico a v).exists_max_image e hne
  have hj' := Finset.mem_Ico.mp hj
  refine ⟨j,hj,⟨hP,hQ,show a≤j+1 by omega⟩,ActualNamedStep.low hw ht hp hb (by omega) (by omega),?_⟩
  have hupper := H ctx.basis ctx.origin ctx.cube P Q ctx.measure ctx.profile ctx.q a t v i n hav.le
    (by omega) (ctx.mass a) hM ctx.distance hD dmin dmax hdmin hdmax ctx.tests ctx.pole
    (ctx.directionOn P Q) hsep hG hG' ctx.cutoff hC K₁ K₂ hK₁ hK₂ hMass₁ hMass₂
  unfold ActualLiteralNamedContext.positiveEnergy at *
  refine hupper.trans (mul_le_mul_of_nonneg_left ?_ (by have hcut : 0≤ctx.cutoff := (by positivity : 0≤2*Real.pi).trans hC; positivity))
  apply add_le_add_right
  apply add_le_add_left
  have hsum := Finset.sum_le_sum hmax
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum
  have h' := mul_le_mul_of_nonneg_left hsum (show 0≤Cstar*(dmin^(-(n:ℝ)/2))^2 by positivity)
  simpa only [e,mul_assoc,ActualLiteralNamedContext.energy,ActualLiteralNamedContext.positiveEnergy] using h'

end
end Falconer
