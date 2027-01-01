import Falconer.ActualLiteralNamedLowStopChild
import Falconer.ActualLowNamedTransition

open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The low maximum includes the genuine terminal a=a state, so
the trivial near-zero-frequency contribution is paid by an actual
D child rather than treated as a nondecaying numerical error.
The same original Fourier high remainder remains unchanged. -/
theorem actualLiteralNamedLow_stop_transfer :
    ∃ Cstar : ℝ, 0≤Cstar ∧ ∀ {d N : ℕ} [Nontrivial E]
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a t p v i n : ℕ) (hwidth : a+100*ctx.q<t) (ht : t≤N)
    (hp : IsSelectedRepresentative ctx.profile ctx.q N a t p) (hbranch : 2*p≤a+t)
    (hav : a≤v) (hvt : v+ctx.s≤t)
    (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
    (hM : 0<ctx.mass a) (hD : Measurable ctx.distance)
    (dmin dmax : ℝ) (hdmin : 0<dmin) (hdmax : 0<dmax)
    (hsep : ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
      dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2) ∧ (2:ℝ)^a*ctx.distance (xy.1,xy.2)≤dmax)
    (hG : MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a t i ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
    (hG' : ∀ j,MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q a j (i+1) ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
    (hC : 2*Real.pi≤ctx.cutoff) (hCstop : dmax-dmin≤ctx.cutoff),
    let μ := ctx.measure.comap ((↑):SuffixParent ctx.basis ctx.origin ctx.cube P→E)
    let ν := ctx.measure.comap ((↑):SuffixParent ctx.basis ctx.origin ctx.cube Q→E)
    let D' := fun xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q=>ctx.distance (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity ctx.profile ctx.q a t i n (ctx.mass a) D' ctx.tests ctx.pole
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q))
    ∃ j∈Finset.Icc a v,
      let child := ActualLiteralNamedState.positive a j (i+1) P Q
      ActualLiteralNamedState.valid child ∧ ActualNamedStep ctx.profile ctx.q ctx.s N
          (ActualLiteralNamedState.frame (.positive a t i P Q : ActualLiteralNamedState E d)) child.frame .low ∧
      ctx.positiveEnergy a t i P Q ≤
        (2*ctx.cutoff/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2))*
        ((dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ))*ctx.energy child+
          ((2:ℝ)^a)⁻¹*(∫ r in ((2:ℝ)^v)..((2:ℝ)^t),lowDistanceEnergy m D' r)) := by
  obtain ⟨Cstar,hCstar,H⟩ := actual_low_named_transition (E:=E)
  refine ⟨Cstar,hCstar,?_⟩
  intro d N inst ctx iρ a t p v i n hw ht hp hb hav hvt P Q hP hQ hM hD dmin dmax hdmin hdmax hsep hG hG' hC hCstop
  dsimp only
  let K₁ := ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P)/ctx.mass a
  let K₂ := ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q)/ctx.mass a
  have hK₁ : 0≤K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0≤K₂ := by dsimp [K₂]; positivity
  have hM₁ : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P)≤K₁*ctx.mass a := by
    dsimp [K₁]
    rw [div_mul_cancel₀ _ hM.ne']
  have hM₂ : ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q)≤K₂*ctx.mass a := by
    dsimp [K₂]
    rw [div_mul_cancel₀ _ hM.ne']
  let e := fun j=>ctx.positiveEnergy a j (i+1) P Q
  have hne : (Finset.Icc a v).Nonempty := ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,hav⟩⟩
  obtain ⟨j,hj,hmax⟩ := (Finset.Icc a v).exists_max_image e hne
  have hj' := Finset.mem_Icc.mp hj
  refine ⟨j,hj,⟨hP,hQ,show a≤j from hj'.1⟩,ActualNamedStep.low hw ht hp hb hj'.1 (by omega),?_⟩
  have hstop : (K₁*K₂)^2=e a := (actualLiteralNamedLow_stop_child_eq ctx a (i+1) P Q hM hD dmin dmax hsep hCstop).symm
  have hupper := H ctx.basis ctx.origin ctx.cube P Q ctx.measure ctx.profile ctx.q a t v i n hav
    (by omega) (ctx.mass a) hM ctx.distance hD dmin dmax hdmin hdmax ctx.tests ctx.pole
    (ctx.directionOn P Q) hsep hG hG' ctx.cutoff hC K₁ K₂ hK₁ hK₂ (by simpa [mul_comm] using hM₁) (by simpa [mul_comm] using hM₂)
  have hsum : (∑ l∈Finset.Ico a v,e (l+1))≤((v-a:ℕ):ℝ)*e j := by
    have HH : (∑ l∈Finset.Ico a v,e (l+1)) ≤ ∑ l∈Finset.Ico a v,e j := by
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_Ico.mp hl
      exact hmax (l+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rwa [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico] at HH
  have hst : (K₁*K₂)^2≤e j := hstop.trans_le (hmax a (Finset.mem_Icc.mpr ⟨le_rfl,hav⟩))
  change _ ≤ _*((dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ))*e j+_)
  refine hupper.trans (mul_le_mul_of_nonneg_left ?_ (by
    have hc' : 0≤ctx.cutoff := (by positivity : 0≤2*Real.pi).trans hC
    positivity))
  apply add_le_add_right
  change (dmin^(-(n:ℝ)/2)*K₁*K₂)^2 + Cstar*(dmin^(-(n:ℝ)/2))^2*(∑ l∈Finset.Ico a v,e (l+1))≤_
  calc
    _ = (dmin^(-(n:ℝ)/2))^2*(K₁*K₂)^2 +
          Cstar*(dmin^(-(n:ℝ)/2))^2*(∑ l∈Finset.Ico a v,e (l+1)) := by ring
    _ ≤ (dmin^(-(n:ℝ)/2))^2*e j+Cstar*(dmin^(-(n:ℝ)/2))^2*(((v-a:ℕ):ℝ)*e j) :=
      add_le_add (mul_le_mul_of_nonneg_left hst (sq_nonneg _)) (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring

end
end Falconer
