import Falconer.RadialLogStartingCap
import Falconer.SmoothPatchLogBounds
import Falconer.MetricLogShared

/-! A single genuine diagonal Exp/Log collar gives the starting radial
cap estimate uniformly on separated compact patches after shrinking.
No assumed cap-tube containment or independent logarithm is used. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

theorem radialLog_collar_uniform
    (Exp Log : E × E → E) {S T : Set (E × E)}
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (x₀ : E) (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x) :
    ∃ δ > (0:ℝ), ∃ L R : ℝ≥0, 0 < L ∧ 0 < R ∧
      (∀ x ∈ closedBall x₀ δ,
        LipschitzOnWith L (fun v => Exp (x,v)) (closedBall (0:E) (R:ℝ))) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ, x ≠ y →
        Log (x,y) ≠ 0 ∧ ‖Log (x,y)‖ ≤ R ∧ Exp (x,Log (x,y)) = y) := by
  obtain ⟨ε,hε,A,hA,B,hB,hES,hLT,hEL,hLL⟩ :=
    smoothPatch_local_exp_log_lipschitz Exp Log hS hT hExp hLog x₀ hS0 hT0
  let δ := ε/(2*(B+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : δ ≤ ε := (div_le_iff₀ (show 0 < 2*(B+1) by positivity)).mpr (by nlinarith)
  have hbδε : B*(2*δ) ≤ ε := by
    have hh : δ*(2*(B+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let L : ℝ≥0 := ⟨A,hA.le⟩
  let R : ℝ≥0 := ⟨ε,hε.le⟩
  refine ⟨δ,hδ,L,R,hA,hε,?_,?_⟩
  · intro x hx
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    exact hEL x (closedBall_subset_closedBall hδε hx) u hu v hv
  · intro x hx y hy hxy
    have hxε := closedBall_subset_closedBall hδε hx
    have hyε := closedBall_subset_closedBall hδε hy
    have hE0 : (x,0) ∈ S := hES (by rw [mem_closedBall,Prod.dist_eq,max_le_iff]; exact ⟨hxε,by simpa using hε.le⟩)
    have hLog0 : Log (x,x) = 0 := by simpa [hzero x hE0] using (hl (x,0) hE0).2
    have hpair : (x,y) ∈ T := hLT (by rw [mem_closedBall,Prod.dist_eq,max_le_iff]; exact ⟨hxε,hyε⟩)
    have hinv := (hr (x,y) hpair).2
    refine ⟨?_,?_,hinv⟩
    · intro hz
      rw [hz,hzero x hE0] at hinv
      exact hxy hinv
    · have hdist := hLL x hxε y hyε x hxε
      rw [hLog0,dist_zero_right] at hdist
      have hd : dist y x ≤ 2*δ := by
        have hh := dist_triangle y x₀ x
        rw [dist_comm x₀ x] at hh
        linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
      exact hdist.trans ((mul_le_mul_of_nonneg_left hd hB.le).trans hbδε)

/-- In the smooth actual inverse collar the cap bound holds for every
pin, including pins with empty fibres. It derives the starting estimate
from the fixed original Frostman marginals. -/
theorem radialLog_collar_start
    (Exp Log : E × E → E) {S T : Set (E × E)}
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (x₀ : E) (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x) :
    ∃ δ > (0:ℝ), ∀ (μ ν : Measure E) (Γ : Set (E × E)),
      (∀ p ∈ Γ, p.1 ∈ closedBall x₀ δ ∧ p.2 ∈ closedBall x₀ δ ∧ p.1 ≠ p.2) →
      ∀ {K s : ℝ}, 0 ≤ K →
      (∀ y r, 0 < r → μ (closedBall y r) ≤ ENNReal.ofReal (K*r^s)) →
      (∀ y r, 0 < r → ν (closedBall y r) ≤ ENNReal.ofReal (K*r^s)) →
      ∃ C : ℝ, ∀ p r, 0 < r → r ≤ 1 →
        radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) Γ p r ≤
          ENNReal.ofReal (C*r^(s-1)) := by
  obtain ⟨δ,hδ,L,R,hL,hR,hLip,hInverse⟩ :=
    radialLog_collar_uniform Exp Log hS hT hExp hLog x₀ hS0 hT0 hr hl hzero
  refine ⟨δ,hδ,fun μ ν Γ hΓ K s hK hFμ hFν => ?_⟩
  refine ⟨3*K*(3*(L:ℝ)*(R:ℝ))^s,?_⟩
  apply radialLog_original_pin_start μ ν Exp Log Γ L R hL hR _ _ hK hFμ hFν
  · intro x hx
    rcases hx with ⟨y,hy⟩ | ⟨y,hy⟩
    · exact hLip x (hΓ (x,y) hy).1
    · exact hLip x (hΓ (y,x) hy).2.1
  · intro p hp
    obtain ⟨hx,hy,hne⟩ := hΓ p hp
    exact ⟨hInverse p.1 hx p.2 hy hne,hInverse p.2 hy p.1 hx hne.symm⟩

end
end Falconer
