import Falconer.ActualShellCellBorel
import Falconer.ActualShellSphereTag

open Set MeasureTheory Metric
open scoped InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A single Borel phase extension preserving the actual intrinsic
collar; no independent chart or sphere phase is selected. -/
theorem shellCell_same_intrinsic_phase {N : ℕ}
    (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (he : ∀ i, ‖e i‖=1 ∧ ∀ z, ⟪e i,T i z⟫_ℝ=0)
    {O R B : Set E} (hO : IsOpen O) (hR : IsOpen R)
    (hSphere : ∀ w:E, ‖w‖=1 → w∈O)
    (hΦ : ContinuousOn Φ (O×ˢR))
    (hx : ∀ u∈B, p.1 • (p.2.2.1+p.2.1 • u)∈R)
    (hy : ∀ v∈B, p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))∈R) :
    ∃ Φ' : E×E→ℝ, Measurable Φ' ∧ EqOn Φ' Φ (O×ˢR) ∧
      (∀ i, ∀ u∈B, ∀ r, Continuous (fun θ => shellCellPhase₁ p Φ' e T i ((r,θ),u))) ∧
      (∀ i, ∀ v∈B, ∀ r, Continuous (fun θ => shellCellPhase₂ p Φ' e T i ((r,θ),v))) ∧
      (∀ i, ∀ u∈B, ∀ r θ, shellCellPhase₁ p Φ' e T i ((r,θ),u)=shellCellPhase₁ p Φ e T i ((r,θ),u)) ∧
      (∀ i, ∀ v∈B, ∀ r θ, shellCellPhase₂ p Φ' e T i ((r,θ),v)=shellCellPhase₂ p Φ e T i ((r,θ),v)) := by
  obtain ⟨Φ',hm,heq⟩ := shellCell_phase_borel_extension Φ hO hR hΦ
  have hc : ContinuousOn Φ' (O×ˢR) := hΦ.congr heq
  have hchart (i : Fin N) (θ : V) : gnomonicChart (e i) (T i) θ∈O :=
    hSphere _ (norm_gnomonicChart (e i) (T i) (he i).1 (he i).2 θ)
  have hcont (i : Fin N) (x : E) (hx' : x∈R) :
      Continuous (fun θ => Φ' (gnomonicChart (e i) (T i) θ,x)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact hc.comp (((gnomonicChart_contDiff (e i) (T i)).continuous.prodMk continuous_const).continuousOn)
      (fun θ _ => ⟨hchart i θ,hx'⟩)
  refine ⟨Φ',hm,heq,?_,?_,?_,?_⟩
  · intro i u hu r
    have H := hcont i _ (hx u hu)
    unfold shellCellPhase₁ realPhaseExp
    dsimp only
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul H)).mul continuous_const)).star
  · intro i v hv r
    have H := hcont i _ (hy v hv)
    unfold shellCellPhase₂ realPhaseExp
    dsimp only
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul H)).mul continuous_const)).star
  · intro i u hu r θ
    unfold shellCellPhase₁
    dsimp only
    rw [heq ⟨hchart i θ,hx u hu⟩]
  · intro i v hv r θ
    unfold shellCellPhase₂
    dsimp only
    rw [heq ⟨hchart i θ,hy v hv⟩]

end
end Falconer
