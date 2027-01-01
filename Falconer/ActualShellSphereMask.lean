import Falconer.GnomonicMeasure
import Falconer.ActualShellCellBorel

open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

def shellAxialInverse (L : (ℝ×V)≃L[ℝ] E) (w : E) : V :=
  (L.symm w).1⁻¹ • (L.symm w).2

theorem shellAxialInverse_smoothOn (L : (ℝ×V)≃L[ℝ] E) :
    ContDiffOn ℝ ∞ (shellAxialInverse L) {w | 0<(L.symm w).1} := by
  unfold shellAxialInverse
  exact ((L.symm.contDiff.fst.contDiffOn).inv (fun x hx => (show 0<(L.symm x).1 from hx).ne')).smul
    L.symm.contDiff.snd.contDiffOn

theorem shellAxialInverse_measurable (L : (ℝ×V)≃L[ℝ] E) : Measurable (shellAxialInverse L) := by
  unfold shellAxialInverse
  exact (L.symm.continuous.measurable.fst.inv).smul L.symm.continuous.measurable.snd

theorem shellAxialInverse_left (e : E) (T : V→ₗᵢ[ℝ] E)
    (L : (ℝ×V)≃L[ℝ] E) (hL : ∀ t z, L (t,z)=t • e+T z) (z : V) :
    0<(L.symm (gnomonicChart e T z)).1 ∧
      shellAxialInverse L (gnomonicChart e T z)=z := by
  have hs : 0<(Real.sqrt (1+‖z‖^2))⁻¹ := by positivity
  have h : gnomonicChart e T z = ((Real.sqrt (1+‖z‖^2))⁻¹) • L (1,z) := by
    rw [hL,one_smul,gnomonicChart]
  rw [h,map_smul,ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · simpa using hs
  · unfold shellAxialInverse
    rw [map_smul,ContinuousLinearEquiv.symm_apply_apply]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,inv_inv,smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne',one_smul]

/-- Lift a normalized constant coordinate differential word to an
actual smooth ambient angular mask, with a fixed cutoff equal to one
on the closed gnomonic ball. The lift is independent of radial
frequency and spatially only Borel. -/
theorem shell_gnomonic_derivative_mask_extension
    (e : E) (T : V→ₗᵢ[ℝ] E) (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hd : Module.finrank ℝ E=Module.finrank ℝ V+1) (M : ℝ) :
    ∃ η : E→ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      ∃ L : (ℝ×V)≃L[ℝ] E,
        (∀ t z, L (t,z)=t • e+T z) ∧
        tsupport η⊆{w | 0<(L.symm w).1} ∧
        (∀ θ∈closedBall (0:V) M, η (gnomonicChart e T θ)=1) ∧
        ∀ (I : Type) (axis : I→V) (word : List I) (a : E×E→ℂ)
          (ha : Measurable a) (hs : ∀ x, ContDiff ℝ ∞ (fun w => a (x,w))) (W : ℝ),
        let b := fun z : E×E => η z.2 • normalizedEndpointWord axis word
          (fun θ => a (z.1,gnomonicChart e T θ)) W (shellAxialInverse L z.2)
        Measurable b ∧ (∀ x, ContDiff ℝ ∞ (fun w => b (x,w))) ∧
        (∀ x θ, θ∈closedBall (0:V) M →
          b (x,gnomonicChart e T θ)=normalizedEndpointWord axis word
            (fun θ => a (x,gnomonicChart e T θ)) W θ) := by
  obtain ⟨L,hL⟩ := exists_axialCoordinates e T he ho hd
  let U : Set E := {w | 0<(L.symm w).1}
  let K := gnomonicChart e T '' closedBall (0:V) M
  have hU : IsOpen U := isOpen_lt continuous_const L.symm.continuous.fst
  have hK : IsCompact K := (isCompact_closedBall _ _).image (gnomonicChart_contDiff e T).continuous
  have hKU : K⊆U := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact (shellAxialInverse_left e T L hL θ).1
  obtain ⟨η,hη,hηc,hηs,hη1⟩ := actualShell_compact_plateau hK hU hKU
  refine ⟨η,hη,hηc,L,hL,hηs,fun θ hθ => hη1 _ ⟨θ,hθ,rfl⟩,?_⟩
  intro I axis word a ha hs W
  let f : E×V→ℂ := fun z => a (z.1,gnomonicChart e T z.2)
  have hf : Measurable f := ha.comp (measurable_fst.prodMk ((gnomonicChart_contDiff e T).continuous.measurable.comp measurable_snd))
  have hfs (x : E) : ContDiff ℝ ∞ (fun θ => f (x,θ)) := (hs x).comp (gnomonicChart_contDiff e T)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact (hη.continuous.measurable.comp measurable_snd).smul
      ((measurable_fiber_normalizedWord axis f hf hfs word W).comp
        (measurable_fst.prodMk ((shellAxialInverse_measurable L).comp measurable_snd)))
  · intro x
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : w∈U
    · have hD := (contDiff_directionalWord (fun i _ => axis i) (fun _ => contDiff_const) word _ (hfs x)).div_const ((W^word.length:ℝ):ℂ)
      have hD' : ContDiff ℝ ∞ (fun θ => normalizedEndpointWord axis word (fun θ => f (x,θ)) W θ) := hD
      exact hη.contDiffAt.smul (hD'.contDiffAt.comp w ((shellAxialInverse_smoothOn L).contDiffAt (hU.mem_nhds hw)))
    · have hws : w∉tsupport η := fun h => hw (hηs h)
      have heq : (fun w => η w • normalizedEndpointWord axis word (fun θ => f (x,θ)) W (shellAxialInverse L w)) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hws] with u hu
        have hu' : η u=0 := by
          by_contra hn
          exact hu (subset_closure hn)
        simp [hu']
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · intro x θ hθ
    rw [hη1 _ ⟨θ,hθ,rfl⟩,(shellAxialInverse_left e T L hL θ).2,one_smul]

end
end Falconer
