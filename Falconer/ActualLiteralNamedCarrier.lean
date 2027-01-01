import Falconer.ActualNamedDescentFrames
import Falconer.ActualNamedFarCoarsePoly
import Falconer.ActualNamedShellH
import Falconer.ActualNamedActiveSupport

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- One fixed original class, phase, distance, test family, stationary
direction and model mass profile. The variables below never change
when the frame moves from H back to D. -/
structure ActualLiteralNamedContext (E : Type) (d N : ℕ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  basis : OrthonormalBasis (Fin d) ℝ E
  origin : E
  cube : FrostmanCube d
  measure : Measure E
  profile : ℕ→ℝ
  q : ℕ
  s : ℕ
  tests : FullAnchorTests (SuffixAnchorIndex d) E
  pole : DirectionSphere E
  distance : E×E→ℝ
  phase : E×E→ℝ
  direction : E×E→DirectionSphere E
  cutoff : ℝ
  mass : ℕ→ℝ

/-- The concrete carrier has actual original dyadic paths. Angular
states retain their original base interval and independent bounded
spatial multipliers; their angular masks are derived, not fields. -/
inductive ActualLiteralNamedState (E : Type) (d : ℕ)
  | positive (a t i : ℕ) (P Q : List (Fin d→Bool))
  | angular (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)

def ActualLiteralNamedState.frame : ActualLiteralNamedState E d→ActualDescentFrame
  | .positive a t i P Q => .positive a t i
  | .angular a₀ t₀ a v i P Q m₁ m₂ => .angular a₀ t₀ a v i

def ActualLiteralNamedState.paths : ActualLiteralNamedState E d→List (Fin d→Bool)×List (Fin d→Bool)
  | .positive _ _ _ P Q => (P,Q)
  | .angular _ _ _ _ _ P Q _ _ => (P,Q)

def ActualLiteralNamedState.valid (x : ActualLiteralNamedState E d) : Prop :=
  x.paths.1.length=x.frame.start ∧ x.paths.2.length=x.frame.start ∧ x.frame.start≤x.frame.finish

def ActualLiteralNamedContext.directionOn (ctx : ActualLiteralNamedContext E d N)
    (P Q : List (Fin d→Bool)) :
    SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q→DirectionSphere E :=
  fun xy=>ctx.direction (xy.1,xy.2)

def ActualLiteralNamedContext.positiveEnergy (ctx : ActualLiteralNamedContext E d N)
    (a t i : ℕ) (P Q : List (Fin d→Bool)) : ℝ :=
  suffixNamedD (N:=N) ctx.profile ctx.q a t i ctx.basis ctx.origin ctx.cube P Q
    ctx.tests (ctx.directionOn P Q) ctx.distance ctx.measure ctx.cutoff (ctx.mass a)

def ActualLiteralNamedContext.angularSymbol (ctx : ActualLiteralNamedContext E d N)
    (a₀ t₀ a i : ℕ) (m : E→ℂ) : E×E→ℂ :=
  anchoredAngularSymbol (ctx.tests.toBAnchor N) i
    (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a)
    ctx.pole (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) m

def ActualLiteralNamedContext.angularEnergy (ctx : ActualLiteralNamedContext E d N)
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ) : ℝ≥0∞ :=
  shellNamedH ctx.measure ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)
    (SuffixParent ctx.basis ctx.origin ctx.cube Q) (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase
    (ctx.angularSymbol a₀ t₀ a i m₁) (ctx.angularSymbol a₀ t₀ a i m₂) d ((2:ℝ)^a) ((2:ℝ)^v)

def ActualLiteralNamedContext.energy (ctx : ActualLiteralNamedContext E d N) :
    ActualLiteralNamedState E d→ℝ
  | .positive a t i P Q => ctx.positiveEnergy a t i P Q
  | .angular a₀ t₀ a v i P Q m₁ m₂ => (ctx.angularEnergy a₀ t₀ a v i P Q m₁ m₂).toReal

theorem ActualLiteralNamedContext.energy_nonneg (ctx : ActualLiteralNamedContext E d N)
    (x : ActualLiteralNamedState E d) : 0≤ctx.energy x := by
  cases x with
  | positive a t i P Q =>
    exact suffixNamedD_nonneg (N:=N) ctx.profile ctx.q a t i ctx.basis ctx.origin ctx.cube P Q
      ctx.tests (ctx.directionOn P Q) ctx.distance ctx.measure ctx.cutoff (ctx.mass a)
  | angular => exact ENNReal.toReal_nonneg

/-- A genuine far child retains the same context, and its frame
is precisely the manuscript's angular-to-positive far transition. -/
theorem actualLiteralNamedFar_frame (ctx : ActualLiteralNamedContext E d N)
    {a₀ t₀ a v i b : ℕ} (P Q P' Q' : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v) (hab : a<b) (hbv : b<v) :
    ActualNamedStep ctx.profile ctx.q ctx.s N
      (ActualLiteralNamedState.frame (.angular a₀ t₀ a v i P Q m₁ m₂ : ActualLiteralNamedState E d))
      (ActualLiteralNamedState.frame (.positive b v (i+1) P' Q' : ActualLiteralNamedState E d)) .far :=
  ActualNamedStep.far hwidth hv ha₀ hvt hslack hsplit hab hbv

/-- The child energy is attained by an actual original cell-pair
label, rather than a synthetic maximum. The selected label is from
a supplied finite genuine list of possible far pairs. -/
theorem actualLiteralNamedFar_select (ctx : ActualLiteralNamedContext E d N)
    (b v i : ℕ) (Q : Finset (List (Fin d→Bool)×List (Fin d→Bool))) (hQ : Q.Nonempty)
    (hlen : ∀ p∈Q,p.1.length=b ∧ p.2.length=b) (hbv : b≤v) :
    ∃ p∈Q, ActualLiteralNamedState.valid (.positive b v (i+1) p.1 p.2 : ActualLiteralNamedState E d) ∧
      ∀ r∈Q, ctx.positiveEnergy b v (i+1) r.1 r.2 ≤
        ctx.energy (.positive b v (i+1) p.1 p.2) := by
  obtain ⟨p,hp,hmax⟩ := Q.exists_max_image
    (fun p=>ctx.positiveEnergy b v (i+1) p.1 p.2) hQ
  exact ⟨p,hp,⟨(hlen p hp).1,(hlen p hp).2,hbv⟩,hmax⟩

end
end Falconer
