import Falconer.PlateExpActualDecomposition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Every compact component in the actual exponential patch family is
carried by a smooth injective rank-k parameterization on its genuine
open tangent slice, with continuous inverse supplied by Log. -/
namespace Falconer
noncomputable section
open Set Filter
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem plateExpRank_actual_parameterization
    (Exp Log : E × E → E) (S T : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (x : E) (H : Submodule ℝ E) :
    let U := {v : H | (x,(v:E)) ∈ S}
    let ψ := fun v : H => Exp (x,(v:E))
    IsOpen U ∧ ContDiffOn ℝ ∞ ψ U ∧ Set.InjOn ψ U ∧
      (∀ v ∈ U, Log (x,ψ v) = (v:E)) ∧
      ContinuousOn (fun y => Log (x,y)) (ψ '' U) ∧
      (∀ v ∈ U, Function.Injective (fderiv ℝ ψ v) ∧
        Module.finrank ℝ (LinearMap.range (fderiv ℝ ψ v).toLinearMap) = Module.finrank ℝ H) := by
  let U : Set H := {v | (x,(v:E)) ∈ S}
  let ψ : H → E := fun v => Exp (x,(v:E))
  have hf : ContDiff ℝ ∞ (fun v : H => (x,(v:E))) :=
    contDiff_const.prodMk H.subtypeL.contDiff
  have hU : IsOpen U := hS.preimage hf.continuous
  have hψ : ContDiffOn ℝ ∞ ψ U := hExp.comp hf.contDiffOn (fun v hv => hv)
  have hleft : ∀ v ∈ U, Log (x,ψ v) = (v:E) := fun v hv => (hl (x,v) hv).2
  have hmaps : MapsTo (fun y : E => (x,y)) (ψ '' U) T := by
    rintro y ⟨v,hv,rfl⟩
    exact (hl (x,v) hv).1
  have hπ : ContDiff ℝ ∞ (fun y : E => (x,y)) := contDiff_const.prodMk contDiff_id
  have hχ : ContinuousOn (fun y : E => Log (x,y)) (ψ '' U) :=
    hLog.continuousOn.comp hπ.continuous.continuousOn hmaps
  refine ⟨hU,hψ,?_,hleft,hχ,?_⟩
  · intro u hu v hv heq
    apply Subtype.ext
    change ψ u = ψ v at heq
    rw [← hleft u hu,← hleft v hv,heq]
  · intro v hv
    have hψd := (hψ.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
    have hχd := ((hLog.contDiffAt (hT.mem_nhds (hl (x,v) hv).1)).comp (ψ v) hπ.contDiffAt).differentiableAt (by simp)
    have heq : ∀ᶠ u in 𝓝 v, Log (x,ψ u) = (u:E) := by
      filter_upwards [hU.mem_nhds hv] with u hu
      exact hleft u hu
    have hd := (hχd.hasFDerivAt.comp v hψd.hasFDerivAt).congr_of_eventuallyEq
      (heq.mono (fun u hu => hu.symm) :
        (fun u : H => (u:E)) =ᶠ[𝓝 v] (fun y : E => Log (x,y)) ∘ ψ)
    have hD := hd.unique H.subtypeL.hasFDerivAt
    have hI : Function.Injective (fderiv ℝ ψ v) := by
      intro a b hab
      have ha := congrArg (fun D : H →L[ℝ] E => D a) hD
      have hb := congrArg (fun D : H →L[ℝ] E => D b) hD
      change fderiv ℝ (fun y : E => Log (x,y)) (ψ v) (fderiv ℝ ψ v a) = (a:E) at ha
      change fderiv ℝ (fun y : E => Log (x,y)) (ψ v) (fderiv ℝ ψ v b) = (b:E) at hb
      rw [hab] at ha
      exact Subtype.ext (ha.symm.trans hb)
    exact ⟨hI,LinearMap.finrank_range_of_inj hI⟩

end
end Falconer
