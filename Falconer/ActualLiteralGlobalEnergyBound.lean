import Falconer.ActualLiteralGlobalAdmissible
import Falconer.ActualNamedDescentExponent
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d N:ℕ}

/-- Quantitative actual global recurrence once every six-transition
local witness is supplied for the same original invariant. The
terminal estimate is derived from its actual model masses and sphere
unit bound rather than supplied as an unrelated D/H upper bound. -/
theorem actualLiteral_global_energy_bound
    (ctx:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume:Measure E).toSphere)]
    (m:ℕ→ℝ) (hModel:ctx.mass=actualDyadicModelMass N m)
    (hProfile:ctx.profile=actualDyadicCenteredProfile N d m) (hN:0<N)
    (hd:0<d) (hq:0<ctx.q) (hs:0<ctx.s) (hsq:ctx.s≤ctx.q) (hD:Measurable ctx.distance)
    (hLip:∀ a c:ℕ,a≤c→|ctx.profile c-ctx.profile a|≤(d:ℝ)/N*((c:ℝ)-a))
    (good:ActualLiteralFullState E V d→Prop)
    (hSphere:∀ x,good x→x.sphereBound ctx)
    (hFinish:∀ x,good x→x.frame.finish≤N)
    (errMass σ η common expensive target β B:ℝ)
    (herrMass:0≤errMass) (herrσ:errMass≤σ) (hη:0≤η) (hσ:0≤σ) (hc:0≤common) (he:0≤expensive)
    (hT:η≤target)
    (hup:∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→
      ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube p)≤
        ENNReal.ofReal (((2:ℝ)^N)^(-m a+errMass)))
    (hSphereConst:4*((volume:Measure E).toSphere.real univ)^2≤((2:ℝ)^N)^η)
    (hLocal:∀ (x:ActualLiteralAdmissible E V d good),
      x.val.frame.start+100*ctx.q<x.val.frame.finish→
        Nonempty (ActualLiteralLocalWitness ctx good ((2:ℝ)^N) (((2:ℝ)^N)^(-target)) common expensive x))
    (hK:(((4*(N/ctx.q)+5)+N/ctx.s:ℕ):ℝ)≤((2:ℝ)^N)^η)
    (htwo:2≤((2:ℝ)^N)^η)
    (hBudget:
      let M := 4*(N/ctx.q)+5
      let K := M+N/ctx.s
      (K:ℝ)*common+(M:ℝ)*expensive+((d:ℝ)/N)*(10*ctx.q)+
        (η+(d:ℝ)*(100*ctx.q)/N+4*σ)+η≤β/4)
    (x:ActualLiteralAdmissible E V d good) :
    ctx.fullEnergy x.val≤((2:ℝ)^N)^(2*ctx.profile x.val.frame.start-
      actualFramePotential ctx.profile ((d:ℝ)/N) ctx.q x.val.frame+β/4) := by
  let R := (2:ℝ)^N
  let l := (d:ℝ)/N
  let T := η+(d:ℝ)*(100*ctx.q)/N+4*σ
  have hR:1≤R := one_le_pow₀ (by norm_num)
  have hRp:0<R := by positivity
  have hl:0≤l := by positivity
  have hTnonneg:0≤T := by dsimp [T]; positivity
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hTerm (y:ActualLiteralAdmissible E V d good) (hy:y.val.frame.finish≤y.val.frame.start+100*ctx.q) :
      ctx.fullEnergy y.val≤R^T := by
    have hh := actualLiteral_global_terminal ctx m hModel errMass herrMass hN hup hD y.val y.property.1
      (hSphere _ y.property.2) (hFinish _ y.property.2) hy η hη hSphereConst
    refine hh.trans (Real.rpow_le_rpow_of_exponent_le hR ?_)
    dsimp [T]
    rw [max_eq_right hd']
    linarith
  have HE := actualLiteralLocalWitness_global ctx good hR
    (by positivity : 0≤R^(-target)) hc he hl hq hs hsq hLip hLocal hTerm x (hFinish _ x.property.2)
  dsimp only [actualFramePaidEnergy] at HE
  have hh := actual_named_paid_to_raw_exponent hR hη hTnonneg hK
    (by positivity : 0≤R^(-target)) (le_rfl : R^(-target)≤R^(-target)) hT htwo HE
  refine hh.trans (Real.rpow_le_rpow_of_exponent_le hR ?_)
  dsimp [T,l] at hBudget ⊢
  linarith
end
end Falconer
