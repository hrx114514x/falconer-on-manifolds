import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualNamedTerminal

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

def actualLiteralSphereClip (b : E×E→ℂ) : E×E→ℂ :=
  fun z=>if ‖z.2‖=1 then b z else 0

theorem actualLiteralSphereClip_bound (b : E×E→ℂ)
    (hb : ∀ x (w : DirectionSphere E), ‖b (x,w)‖≤1) :
    ∀ z, ‖actualLiteralSphereClip b z‖≤1 := by
  intro z
  by_cases hz : ‖z.2‖=1
  · simpa [actualLiteralSphereClip,hz] using hb z.1 ⟨z.2,mem_sphere_zero_iff_norm.mpr hz⟩
  · simp [actualLiteralSphereClip,hz]

theorem shellNamedH_sphereClip_eq
    (μ ν : Measure E) (X Y : Set E) (M₁ M₂ : ℝ) (Φ₁ Φ₂ : E×E→ℝ)
    (b₁ b₂ : E×E→ℂ) (d : ℕ) (P R : ℝ) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ (actualLiteralSphereClip b₁) (actualLiteralSphereClip b₂) d P R =
      shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R := by
  have he (b : E×E→ℂ) :
      (fun z : (ℝ×sphere (0:E) 1)×E=>actualLiteralSphereClip b (z.2,z.1.2)) =
      (fun z : (ℝ×sphere (0:E) 1)×E=>b (z.2,z.1.2)) := by
    funext z
    simp [actualLiteralSphereClip,mem_sphere_zero_iff_norm.mp z.1.2.property]
  unfold shellNamedH
  rw [he b₁,he b₂]

/-- A continuous or otherwise infinite family of genuine nonnegative
child energies need not attain its supremum. A factor-two actual
member always suffices under a finite uniform bound. -/
theorem actualLiteral_energy_choice {I : Type*} [Nonempty I] (f : I→ℝ)
    (hf : ∀ i,0≤f i) (hb : BddAbove (range f)) :
    ∃ i,∀ j,f j≤2*f i := by
  classical
  let m := sSup (range f)
  let x : I := Classical.choice inferInstance
  have hle : ∀ i, f i ≤ m := fun i=>le_csSup hb (mem_range_self i)
  have hM : 0 ≤ m := (hf x).trans (hle x)
  by_cases hm : m=0
  · exact ⟨x,fun j=>(hle j).trans (show m ≤ 2*f x by rw [hm]; exact mul_nonneg (by norm_num) (hf x))⟩
  · have hmpos : 0 < m := lt_of_le_of_ne hM (Ne.symm hm)
    have hp : m/2 < sSup (range f) := by change m/2 < m; linarith
    obtain ⟨z,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (range_nonempty f) hp
    exact ⟨i,fun j=>(hle j).trans (by linarith)⟩

/-- Uniform bound on actual full-sphere lifted states, independent
of continuous modulation choices and original descendant cell labels. -/
theorem actualLiteralLifted_family_dominant {I : Type*} [Nonempty I]
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (a₀ t₀ b v i : ℕ) (P Q : I→List (Fin d→Bool))
    (u₁ u₂ : I→ActualLiteralLiftedEndpoint E V) (hM : 0<ctx.mass b)
    (hb₁ : ∀ j x (w : DirectionSphere E), ‖(u₁ j).symbol ctx a₀ t₀ b i (x,w)‖≤1)
    (hb₂ : ∀ j x (w : DirectionSphere E), ‖(u₂ j).symbol ctx a₀ t₀ b i (x,w)‖≤1) :
    ∃ j,∀ k,
      shellNamedH ctx.measure ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube (P k))
        (SuffixParent ctx.basis ctx.origin ctx.cube (Q k)) (ctx.mass b) (ctx.mass b) ctx.phase ctx.phase
        ((u₁ k).symbol ctx a₀ t₀ b i) ((u₂ k).symbol ctx a₀ t₀ b i) d ((2:ℝ)^b) ((2:ℝ)^v) ≤
        ENNReal.ofReal (2*ctx.fullEnergy (.lifted a₀ t₀ b v i (P j) (Q j) (u₁ j) (u₂ j))) := by
  let K := ctx.measure.real univ / ctx.mass b
  have hK : 0≤K := by dsimp [K]; positivity
  let B : ℝ≥0∞ := ENNReal.ofReal (((2:ℝ)^v/(2:ℝ)^b)^d)*ENNReal.ofReal 4*
    (((volume : Measure E).toSphere univ)^2*(ENNReal.ofReal K*ENNReal.ofReal K)^2)
  have hB : B≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _))
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))
  let H := fun k=>shellNamedH ctx.measure ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube (P k))
        (SuffixParent ctx.basis ctx.origin ctx.cube (Q k)) (ctx.mass b) (ctx.mass b) ctx.phase ctx.phase
        ((u₁ k).symbol ctx a₀ t₀ b i) ((u₂ k).symbol ctx a₀ t₀ b i) d ((2:ℝ)^b) ((2:ℝ)^v)
  have hmass : ∀ X : Set E,ctx.measure.real X≤K*ctx.mass b := by
    intro X
    rw [show K*ctx.mass b=ctx.measure.real univ from div_mul_cancel₀ _ hM.ne']
    exact measureReal_mono (subset_univ _)
  have hupper : ∀ k,H k≤B := by
    intro k
    have HH := shellNamedH_terminal_bound ctx.measure ctx.measure
      (SuffixParent ctx.basis ctx.origin ctx.cube (P k)) (SuffixParent ctx.basis ctx.origin ctx.cube (Q k))
      hM hM hK hK (hmass _) (hmass _) ctx.phase ctx.phase
      (actualLiteralSphereClip ((u₁ k).symbol ctx a₀ t₀ b i)) (actualLiteralSphereClip ((u₂ k).symbol ctx a₀ t₀ b i))
      (actualLiteralSphereClip_bound _ (hb₁ k)) (actualLiteralSphereClip_bound _ (hb₂ k))
      d (P:=(2:ℝ)^b) (R:=(2:ℝ)^v) (by positivity) (by positivity)
    rw [shellNamedH_sphereClip_eq] at HH
    exact HH
  have hfinite (k : I) : H k≠⊤ := ne_top_of_le_ne_top hB (hupper k)
  let f := fun k : I=>(H k).toReal
  have hf : BddAbove (range f) := ⟨B.toReal,by
    rintro y ⟨k,rfl⟩
    exact ENNReal.toReal_mono hB (hupper k)⟩
  obtain ⟨j,hj⟩ := actualLiteral_energy_choice f (fun _=>ENNReal.toReal_nonneg) hf
  refine ⟨j,fun k=>?_⟩
  change H k≤ENNReal.ofReal (2*f j)
  rw [←ENNReal.ofReal_toReal (hfinite k)]
  exact ENNReal.ofReal_le_ofReal (hj k)

end
end Falconer
