import Falconer.ActualShellPhysicalFactor
import Falconer.ActualShellPairTest
import Falconer.ActualShellWordEnergyInputs

open Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace BigOperators Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Exact integral of one inverse frame, with the Leibniz multiplicities retained.
The geometric coefficient already includes the angular Jacobian and the
physical distance ratio. -/
theorem actualShell_inverse_frame_identity
    (Ψ : ℝ×(E×E)→ℝ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (A : FixedFrameMorseParameter E×V→ℝ)
    (S : ℕ→Finset (ZoomInverseWord V))
    (g : ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (q : FixedFrameMorseParameter E) (a₁ a₂ : E→ℂ)
    (ha₁ : ContDiff ℝ ∞ (fun z => a₁ (gnomonicChart e T z)))
    (ha₂ : ContDiff ℝ ∞ (fun z => a₂ (gnomonicChart e T z)))
    (freq phaseFreq D P W M : ℝ) (t : ℕ) (hW : 0<W)
    (hA : ∀ z, M<‖z‖ → A (q,z)=0)
    (F : ZoomInverseWord V → V → ℂ)
    (phase₁ phase₂ : V→ℂ)
    (hphase : ∀ z∈closedBall (0:V) M, A (q,z)≠0 →
      realPhaseExp phaseFreq (zoomInversePhase Ψ q (gnomonicChart e T z)) = phase₁ z * phase₂ z)
    (hF : ∀ w∈S t, ∀ z∈closedBall (0:V) M,
      ((((freq*D)⁻¹)^t:ℝ):ℂ) *
      ((((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,z)):ℝ):ℂ) * g t w q =
      ((((freq*P)⁻¹)^t:ℝ):ℂ)*F w z)
    (hf0 : ∀ w∈S t, ∀ z∈closedBall (0:V) M, A (q,z)=0 → F w z=0) :
    let axis := fun i => stdOrthonormalBasis ℝ V i
    let K := fun (w : ZoomInverseWord V) (p : List (Fin (Module.finrank ℝ V)) × List (Fin (Module.finrank ℝ V))) z =>
        (((((freq*P)⁻¹)^t * W^w.length:ℝ):ℂ)) * F w z *
        (normalizedEndpointWord axis p.1 (fun u => a₁ (gnomonicChart e T u)) W z * phase₁ z) *
        (normalizedEndpointWord axis p.2 (fun u => a₂ (gnomonicChart e T u)) W z * phase₂ z)
    (((freq*D)⁻¹:ℝ):ℂ)^t * zoomInverseFixedIntegral Ψ e T A S g q
      (fun x => a₁ x*a₂ x) phaseFreq t =
    ∫ z in closedBall (0:V) M, ∑ w∈S t, ((endpointWordSplits w.toList).map (fun p => K w p z)).sum := by
  dsimp only
  rw [zoomInverseFixedIntegral_truncate Ψ e T A S g q _ phaseFreq M t hA, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  dsimp only
  unfold ambientWordApply
  simp_rw [directionalWord_endpoint_product _ _ _ _ ha₁ ha₂]
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hm : ∀ (l : List (Fin (Module.finrank ℝ V)) × List (Fin (Module.finrank ℝ V))),
      l ∈ endpointWordSplits w.toList →
      (((freq*D)⁻¹:ℝ):ℂ)^t *
      ((((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,z)):ℝ):ℂ) *
      (g t w q * (directionalWord (fun i _ => stdOrthonormalBasis ℝ V i) l.1
        (fun u => a₁ (gnomonicChart e T u)) z *
        directionalWord (fun i _ => stdOrthonormalBasis ℝ V i) l.2
        (fun u => a₂ (gnomonicChart e T u)) z)) *
      realPhaseExp phaseFreq (zoomInversePhase Ψ q (gnomonicChart e T z)) =
       (((((freq*P)⁻¹)^t * W^w.length:ℝ):ℂ)) * F w z *
        (normalizedEndpointWord (fun i => stdOrthonormalBasis ℝ V i) l.1 (fun u => a₁ (gnomonicChart e T u)) W z * phase₁ z) *
        (normalizedEndpointWord (fun i => stdOrthonormalBasis ℝ V i) l.2 (fun u => a₂ (gnomonicChart e T u)) W z * phase₂ z) := by
    intro l hl
    by_cases ha : A (q,z)=0
    · simp [ha,hf0 w hw z hz ha]
    · have hword := normalizedEndpointWord_product (fun i => stdOrthonormalBasis ℝ V i)
        w.toList l hl (fun u => a₁ (gnomonicChart e T u)) (fun u => a₂ (gnomonicChart e T u)) z hW
      rw [hphase z hz ha, hword]
      calc
        _ = ((((freq*D)⁻¹:ℝ):ℂ)^t * ((((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ E * A (q,z)):ℝ):ℂ) * g t w q) *
          (W:ℂ)^w.length *
          (normalizedEndpointWord (fun i => stdOrthonormalBasis ℝ V i) l.1 (fun u => a₁ (gnomonicChart e T u)) W z * phase₁ z) *
          (normalizedEndpointWord (fun i => stdOrthonormalBasis ℝ V i) l.2 (fun u => a₂ (gnomonicChart e T u)) W z * phase₂ z) := by
            rw [Complex.ofReal_pow]
            have hlen : w.toList.length = w.length := rfl
            rw [hlen]
            ring
        _ = _ := by
          rw [← Complex.ofReal_pow, hF w hw z hz, Complex.ofReal_mul, Complex.ofReal_pow]
          simp only [Complex.ofReal_pow]
          ring
  -- distributivity over the finite list, without deduplication
  generalize endpointWordSplits w.toList = L at hm ⊢
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← hm p (by simp), ← ih (fun l hl => hm l (by simp [hl]))]
    ring

end
end Falconer
