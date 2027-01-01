import Falconer.ActualNearCoefficientBound
import Falconer.FrozenMorseMoment

open Set Metric Filter
open scoped ContDiff BigOperators Topology
namespace Falconer
noncomputable section
variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem directionalWord_zero (axis : V → V → V) (w : List V) :
    directionalWord axis w (0 : V → ℂ) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => funext x; simp [directionalWord,ih]

/-- If an actual angular mask vanishes in a neighbourhood of the
stationary direction, every genuine direct Gaussian coefficient
vanishes, at every finite order. The predicate is membership of the
actual topological support, not the mask's value at a single point. -/
theorem actualNearDistanceCoefficient_zero_outside_support
    (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (ρ : ℝ) (A : P × V → ℝ) (K : Set P)
    (p : P) (a : E → ℂ) (h s : ℝ) (k : ℕ)
    (htarget : (p,(0:V)) ∈ m.target)
    (hnot : s • gnomonicChart e T (b p + (m.symm (p,0)).2) ∉ tsupport a) :
    actualNearDistanceCoefficient e T m b ρ A K p a h s k = 0 := by
  classical
  by_cases hp : p ∈ K
  · let q := fun v : V => s • gnomonicChart e T (b p + (m.symm (p,v)).2)
    have hm : ContinuousAt m.symm (p,(0:V)) :=
      m.continuousOn_symm.continuousAt (m.open_target.mem_nhds htarget)
    have hc : ContinuousAt (fun v : V => m.symm (p,v)) 0 :=
      hm.comp (continuous_const.prodMk continuous_id).continuousAt
    have hq : ContinuousAt q 0 := ((gnomonicChart_contDiff e T).continuous.continuousAt.comp (continuousAt_const.add hc.snd)).const_smul s
    have hzero : ∀ᶠ v in 𝓝 (0:V), a (q v)=0 := by
      filter_upwards [hq.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds hnot)] with v hv
      by_contra hn
      exact hv (subset_closure hn)
    have hF : actualNearWeightedFiber e T m b ρ A p a s =ᶠ[𝓝 (0:V)] (0 : V → ℂ) := by
      filter_upwards [hzero] with v hv
      have hv' : a (s • gnomonicChart e T (b p + (m.symm (p,v)).2)) = 0 := hv
      simp [actualNearWeightedFiber,hv']
    obtain ⟨r,hr,hrF⟩ := Metric.mem_nhds_iff.mp hF
    have he : EqOn (actualNearWeightedFiber e T m b ρ A p a s) (0 : V → ℂ) (ball 0 r) := hrF
    have hword (σ : Fin k → Fin (Module.finrank ℝ V)) :
        gaussianDirectionWord (actualNearWeightedFiber e T m b ρ A p a s) (k+k)
          (repeatedBasisDirections (stdOrthonormalBasis ℝ V) σ) 0 = 0 := by
      rw [gaussianDirectionWord_list]
      have H := EqOn_directionalWord (fun j : V => fun _ : V => j)
        (List.ofFn (repeatedBasisDirections (stdOrthonormalBasis ℝ V) σ)) isOpen_ball he
        (mem_ball_self hr)
      rw [H,directionalWord_zero]
      rfl
    simp [actualNearDistanceCoefficient,hp,hword]
  · simp [actualNearDistanceCoefficient,hp]
end
end Falconer
