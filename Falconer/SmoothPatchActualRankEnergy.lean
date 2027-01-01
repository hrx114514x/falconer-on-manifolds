import Falconer.SmoothPatchRankWindowCutoff
import Falconer.SmoothPatchWindowEnergy
import Mathlib.Data.Real.Pi.Bounds

/-! The actual finite window construction now supplies the kernel
hypothesis of the signed smoothing energy theorem. No independent
polynomial decay assumption is needed. -/
open Set Metric MeasureTheory
open scoped ENNReal ContDiff BigOperators
namespace Falconer

abbrev RankEuclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def patchRankBaseAmplitude {n : ℕ} {u₀ v₀ : RankEuclid n}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀)
    (q : (RankEuclid n × ℝ) × RankEuclid n) : ℂ :=
  ((α q.2 * β q.1.1 : ℝ) : ℂ)

theorem patchRankBaseAmplitude_smooth {n : ℕ} {u₀ v₀ : RankEuclid n}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀) :
    ContDiff ℝ ∞ (patchRankBaseAmplitude α β) :=
  Complex.ofRealCLM.contDiff.comp
    ((α.contDiff.comp contDiff_snd).mul (β.contDiff.comp (contDiff_fst.comp contDiff_fst)))

theorem patchRankBaseAmplitude_window {n : ℕ} {u₀ v₀ : RankEuclid n} {t : ℝ}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀) (b : ContDiffBump t)
    (φ : (RankEuclid n × ℝ) × RankEuclid n → ℝ) (r : ℝ) :
    (fun q => (b q.1.2 : ℂ) * smoothPatchOscillatoryAmplitude r φ (patchRankBaseAmplitude α β) q) =
      smoothPatchOscillatoryAmplitude r φ (patchRankWindowAmplitude α β b) := by
  funext q
  simp only [smoothPatchOscillatoryAmplitude,patchRankBaseAmplitude,patchRankWindowAmplitude,Complex.ofReal_mul]
  ring

theorem patchRankSpatialBox_finite {n : ℕ} (v₀ : RankEuclid n) (e : ℝ) (he : 0 < e) :
    volume {w : RankEuclid n | ∀ i : Fin n, w i ∈ Ioc (v₀ i-e) (v₀ i+e)} < ⊤ := by
  apply (measure_mono ?_).trans_lt (isCompact_closedBall v₀ (Real.sqrt n*e)).measure_lt_top
  intro w hw
  have hsup : ‖patchEuclidCoords n (w-v₀)‖ ≤ e := by
    apply (pi_norm_le_iff_of_nonneg he.le).mpr
    intro i
    have hh := hw i
    change ‖w i-v₀ i‖ ≤ e
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hh.1,hh.2]
  rw [mem_closedBall,dist_eq_norm]
  exact (patchEuclidCoords_norm_ge (w-v₀)).trans (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg n))

set_option maxHeartbeats 1500000 in
/-- On every globally smooth charged rank patch, choose the cutoffs
before the original measures or Schwartz kernels. The normalized shell
energy for their independent signed smoothings follows from the
genuine per-window adjoint bounds. -/
theorem patchActualRank_smoothed_energy_small {n : ℕ}
    (φ : (RankEuclid n × ℝ) × RankEuclid n → ℝ)
    (v₀ u₀ : RankEuclid n) (hφ : ContDiff ℝ ∞ φ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hrank : ∀ t : PatchShell,
      Function.Injective (fderiv ℝ (fun v => fderiv ℝ (fun w => φ (w,v)) (v₀,t.1)) u₀)) :
    ∃ (e : ℝ) (α : ContDiffBump u₀) (β : ContDiffBump v₀),
      0 < e ∧ e < r₀ ∧ α.rIn = e/4 ∧ α.rOut = e/2 ∧ β.rIn = e/4 ∧ β.rOut = e/2 ∧
      ∀ (μ : Measure (RankEuclid n)) [IsFiniteMeasure μ]
        (ν : Measure (RankEuclid n)) [IsFiniteMeasure ν]
        (K L : SchwartzMap (RankEuclid n) ℂ)
        (s B₁ B₂ : ℝ), 0 ≤ s → 0 ≤ B₁ → 0 ≤ B₂ →
        (∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s)) →
        (∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s)) →
        ∃ D ≥ (0:ℝ), ∀ R > 0,
          (∫⁻ t in Ioc ((1:ℝ)/2) 2,
            ‖patchSmoothedPair ((volume : Measure (RankEuclid n)).restrict (closedBall u₀ e))
              ((volume : Measure (RankEuclid n)).restrict
                {w | ∀ i : Fin n, w i ∈ Ioc (v₀ i-e) (v₀ i+e)})
              (smoothPatchOscillatoryAmplitude (2*Real.pi*R) φ (patchRankBaseAmplitude α β))
              (smoothPatchSignedDensity μ K R) (smoothPatchSignedDensity ν L R) t‖ₑ^2)
            ≤ ENNReal.ofReal (D*R^((n:ℝ)-2*s)) := by
  classical
  obtain ⟨S,d,b,e,α,β,he,her,hd,hed,hα₁,hα₂,hβ₁,hβ₂,hb,hcov,hK⟩ :=
    patchRankWindow_actualCutoffs_small φ v₀ u₀ hφ r₀ hr₀
      (fun t => patchRankWindow_coordinate_rank φ hφ u₀ (v₀,t.1) (hrank t))
  refine ⟨e,α,β,he,her,hα₁,hα₂,hβ₁,hβ₂,?_⟩
  intro μ _ ν _ K L s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂
  let T := {w : RankEuclid n | ∀ i : Fin n, w i ∈ Ioc (v₀ i-e) (v₀ i+e)}
  let U := closedBall u₀ e
  let A (R : ℝ) := smoothPatchOscillatoryAmplitude (2*Real.pi*R) φ (patchRankBaseAmplitude α β)
  have hA : ∀ R, Measurable (A R) :=
    fun R => smoothPatch_oscillatoryAmplitude_measurable _ _ _
      hφ.continuous.measurable (patchRankBaseAmplitude_smooth α β).continuous.measurable
  have hAb (R : ℝ) (q : (RankEuclid n × ℝ) × RankEuclid n) : ‖A R q‖ ≤ 1 := by
    dsimp only [A]
    rw [smoothPatch_oscillatoryAmplitude_norm]
    simp only [patchRankBaseAmplitude,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg α.nonneg β.nonneg)]
    exact (mul_le_mul α.le_one β.le_one β.nonneg zero_le_one).trans_eq (one_mul 1)
  have hAz (R : ℝ) (w : RankEuclid n × ℝ) (u : RankEuclid n) (hu : u ∉ U) : A R (w,u) = 0 := by
    have hdist : e < dist u u₀ := lt_of_not_ge hu
    have hz : α u = 0 := α.zero_of_le_dist (by rw [hα₂]; linarith)
    simp [A,smoothPatchOscillatoryAmplitude,patchRankBaseAmplitude,hz]
  let ι := {t : PatchShell // t ∈ S}
  let W (j : ι) : ℝ → ℝ := b j.1
  let lo (j : ι) := j.1.1-d j.1/2
  let hi (j : ι) := j.1.1+d j.1/2
  have hW : ∀ j : ι, Measurable (W j) := fun j => (b j.1).continuous.measurable
  have hWB (j : ι) (t : ℝ) : |W j t| ≤ 1 := by
    rw [abs_of_nonneg (b j.1).nonneg]
    exact (b j.1).le_one
  have hWZ (j : ι) (t : ℝ) (ht : t ∉ Ioc (lo j) (hi j)) : W j t = 0 := by
    apply (b j.1).zero_of_le_dist
    rw [(hb j.1).2, Real.dist_eq, le_abs]
    dsimp [lo,hi] at ht
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h <;> [right;left] <;> linarith [hd j.1]
  have hcover (t : ℝ) (ht : t ∈ PatchShell) : 1 ≤ ∑ j : ι, (W j t)^2 := by
    have hh := hcov t ht
    change 1 ≤ ∑ j ∈ S.attach, (b j.1 t)^2
    rw [Finset.sum_attach S (fun x : PatchShell => (b x t)^2)]
    exact hh
  let J := n+1
  have hper (j : ι) := hK j.1 j.2 J
  choose C hC hker using hper
  have hkernel (j : ι) (R : ℝ) (hR : 0 < R) (x : RankEuclid n) (hx : x ∈ U)
      (y : RankEuclid n) (hy : y ∈ U) :
      ‖smoothPatchAdjointKernel (((volume : Measure (RankEuclid n)).restrict T).prod
        (volume.restrict (Ioc (lo j) (hi j)))) (fun q => (W j q.1.2 : ℂ) * A R q) (x,y)‖ ≤
        C j * (1+R*dist x y)^(-(J:ℝ)) := by
    have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have hr : 0 ≤ 2*Real.pi*R := mul_nonneg (by linarith) hR.le
    have hh := hker j x hx y hy (2*Real.pi*R) hr
    rw [show (fun q => (W j q.1.2 : ℂ) * A R q) =
      smoothPatchOscillatoryAmplitude (2*Real.pi*R) φ (patchRankWindowAmplitude α β (b j.1))
        from patchRankBaseAmplitude_window α β (b j.1) φ _]
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (hC j))
    apply Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+R*dist x y) _ (neg_nonpos.mpr (Nat.cast_nonneg J))
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg
  obtain ⟨D,hD,h⟩ := patchWindow_smoothed_pair_energy μ ν volume volume K L U T
    (isCompact_closedBall u₀ e).measure_lt_top (patchRankSpatialBox_finite v₀ e he)
    n (finrank_euclideanSpace_fin) (finrank_euclideanSpace_fin)
    s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂ A hA 1 zero_le_one hAb hAz
    W lo hi hW hWB hWZ hcover (J:ℝ) C (by dsimp [J]; exact_mod_cast Nat.lt_succ_self n) hC hkernel
  exact ⟨D,hD,h⟩

theorem patchActualRank_smoothed_energy {n : ℕ}
    (φ : (RankEuclid n × ℝ) × RankEuclid n → ℝ)
    (v₀ u₀ : RankEuclid n) (hφ : ContDiff ℝ ∞ φ)
    (hrank : ∀ t : PatchShell,
      Function.Injective (fderiv ℝ (fun v => fderiv ℝ (fun w => φ (w,v)) (v₀,t.1)) u₀)) :
    ∃ (e : ℝ) (α : ContDiffBump u₀) (β : ContDiffBump v₀),
      0 < e ∧ α.rIn = e/4 ∧ α.rOut = e/2 ∧ β.rIn = e/4 ∧ β.rOut = e/2 ∧
      ∀ (μ : Measure (RankEuclid n)) [IsFiniteMeasure μ]
        (ν : Measure (RankEuclid n)) [IsFiniteMeasure ν]
        (K L : SchwartzMap (RankEuclid n) ℂ)
        (s B₁ B₂ : ℝ), 0 ≤ s → 0 ≤ B₁ → 0 ≤ B₂ →
        (∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s)) →
        (∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s)) →
        ∃ D ≥ (0:ℝ), ∀ R > 0,
          (∫⁻ t in Ioc ((1:ℝ)/2) 2,
            ‖patchSmoothedPair ((volume : Measure (RankEuclid n)).restrict (closedBall u₀ e))
              ((volume : Measure (RankEuclid n)).restrict
                {w | ∀ i : Fin n, w i ∈ Ioc (v₀ i-e) (v₀ i+e)})
              (smoothPatchOscillatoryAmplitude (2*Real.pi*R) φ (patchRankBaseAmplitude α β))
              (smoothPatchSignedDensity μ K R) (smoothPatchSignedDensity ν L R) t‖ₑ^2)
            ≤ ENNReal.ofReal (D*R^((n:ℝ)-2*s)) := by
  obtain ⟨e,α,β,he,_,hα₁,hα₂,hβ₁,hβ₂,h⟩ :=
    patchActualRank_smoothed_energy_small φ v₀ u₀ hφ 1 zero_lt_one hrank
  exact ⟨e,α,β,he,hα₁,hα₂,hβ₁,hβ₂,h⟩

end Falconer
