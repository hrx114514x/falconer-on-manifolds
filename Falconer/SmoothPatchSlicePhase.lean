import Falconer.SmoothPatchProductSlices
import Falconer.SmoothPatchFrozenKernel
import Falconer.SmoothPatchOscillatoryAdjoint

/-! The genuine chart phase has smooth interval extensions with the exact
local germs on every selected slice. No measurable choice of extension is
needed: the integrated function agrees pointwise with the chart phase on
the box. -/
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Interval
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem patchSlice_phase_extension {n : ℕ}
    (φ : (Fin (n+1) → ℝ) × E → ℝ) {U : Set ((Fin (n+1) → ℝ) × E)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (i : Fin (n+1)) (z : Fin n → ℝ) (u v : E) {a b : ℝ} (hab : a ≤ b)
    (hbox : ∀ t ∈ Icc a b, (i.insertNth t z,u) ∈ U ∧ (i.insertNth t z,v) ∈ U) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧
      ∀ t ∈ Icc a b, P =ᶠ[𝓝 t] fun s =>
        φ (i.insertNth s z,v) - φ (i.insertNth s z,u) := by
  let q (w : E) (t : ℝ) : (Fin (n+1) → ℝ) × E := (i.insertNth t z,w)
  have hq (w : E) : ContDiff ℝ ∞ (q w) :=
    (patchSlice_line_smooth i z).prodMk contDiff_const
  let W := (q u) ⁻¹' U ∩ (q v) ⁻¹' U
  have hW : IsOpen W := (hU.preimage (hq u).continuous).inter (hU.preimage (hq v).continuous)
  have hsub : Icc a b ⊆ W := fun t ht => hbox t ht
  exact patchKernel_interval_smooth_extension hab hW hsub
    (fun s => φ (i.insertNth s z,v) - φ (i.insertNth s z,u))
    ((hφ.comp (hq v).contDiffOn (fun _ ht => ht.2)).sub
      (hφ.comp (hq u).contDiffOn (fun _ ht => ht.1)))

theorem patchSlice_amplitude_bounds {n : ℕ}
    (g : (Fin (n+1) → ℝ) × (E × E) → ℂ)
    (hg : ContDiff ℝ ∞ g) {K : Set ((Fin (n+1) → ℝ) × (E × E))}
    (hK : IsCompact K) :
    ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧
      ∀ (i : Fin (n+1)) (j : ℕ) (z : Fin n → ℝ) (u v : E) (t : ℝ),
      (i.insertNth t z,(u,v)) ∈ K →
      ‖iteratedDeriv j (fun s : ℝ => g (i.insertNth s z,(u,v))) t‖ ≤ A j := by
  let d (i : Fin (n+1)) : (Fin (n+1) → ℝ) × (E × E) := (Pi.single i 1,0)
  obtain ⟨A,hA,h⟩ := patchSliceJet_uniform hg hK d
  refine ⟨A,hA,?_⟩
  intro i j z u v t ht
  have he (s : ℝ) : ((i.insertNth 0 z,(u,v)) : (Fin (n+1) → ℝ) × (E × E)) + s • d i =
      (i.insertNth s z,(u,v)) := by
    simp [d, patchSlice_insertNth_line i z s]
  have hh := h i j (i.insertNth 0 z,(u,v)) t (by rwa [he])
  simpa only [he] using hh

end Falconer

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
/-- Genuine rectangular chart kernel estimate. The frozen coordinate and
its sign are chosen from the actual mixed phase, while the amplitude has
compact support inside every coordinate strip. -/
theorem patchSlice_frozen_box_uniform {n : ℕ}
    (φ : (Fin (n+1) → ℝ) × E → ℝ)
    (p₀ : Fin (n+1) → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀)))
    : ∃ δ > (0:ℝ), δ < R ∧
      ∀ (g : (Fin (n+1) → ℝ) × (E × E) → ℂ), ContDiff ℝ ∞ g → ∀ J : ℕ,
      ∀ a b : Fin (n+1) → ℝ, a ≤ b → Icc a b ⊆ ball p₀ δ →
      ∃ C ≥ (0:ℝ),
        ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ, u ≠ v →
        (∀ i, tsupport (fun p => g (p,(u,v))) ⊆ {p | p i ∈ Ioo (a i) (b i)}) →
        ∀ r : ℝ, ‖∫ p in patchSliceBox (fun i => Ioc (a i) (b i)),
          Complex.exp (((r : ℂ)*Complex.I) * ((φ (p,v) - φ (p,u)) : ℂ)) *
            g (p,(u,v))‖ ≤ C / (1 + |r| * ‖v-u‖)^J := by
  classical
  obtain ⟨ε,hε,hεR,c,hc,hfloor⟩ := smoothPatch_phase_frozen_uniform φ p₀ u₀ R hR hφ hinj
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  have hδR : δ < R := hδε.trans_le hεR
  obtain ⟨Q,hQ,hjets⟩ := patchKernel_uniform_outputJets φ p₀ u₀ hδR hφ
  refine ⟨δ,hδ,hδR,?_⟩
  intro g hg J
  let K := closedBall p₀ δ ×ˢ (closedBall u₀ δ ×ˢ closedBall u₀ δ)
  obtain ⟨A,hA,hamp⟩ := patchSlice_amplitude_bounds g hg (K := K)
    ((isCompact_closedBall p₀ δ).prod ((isCompact_closedBall u₀ δ).prod (isCompact_closedBall u₀ δ)))
  intro a b hab hbox
  let S (i : Fin (n+1)) := patchSliceBox (fun j : Fin n => Ioc (a (i.succAbove j)) (b (i.succAbove j)))
  have hS (i : Fin (n+1)) : (volume : Measure (Fin n → ℝ)) (S i) < ⊤ :=
    patchSlice_Ioc_box_finite _ _
  have hSm (i : Fin (n+1)) : MeasurableSet (S i) := patchSlice_Ioc_box_measurable _ _
  choose B hB hdec using fun i : Fin (n+1) =>
    patchKernel_product_decay (volume : Measure (Fin n → ℝ)) (hS i) hc A Q hA hQ J
  let C := ∑ i : Fin (n+1), (volume : Measure (Fin n → ℝ)).real (S i) * (|b i-a i| * B i)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg _) (hB i)))
  refine ⟨C,hC,?_⟩
  intro u hu v hv hne hsup r
  obtain ⟨i,σ,hσ,hsg⟩ := hfloor u (ball_subset_ball hδε.le hu) v (ball_subset_ball hδε.le hv) hne
  have hline (z : Fin n → ℝ) (hz : z ∈ S i) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      i.insertNth t z ∈ ball p₀ δ := by
    apply hbox
    rw [← patchSlice_Icc_box]
    intro j hj
    cases j using i.succAboveCases
    · simpa using ht
    · simp only [Fin.insertNth_apply_succAbove]
      exact Ioc_subset_Icc_self (hz _ (mem_univ _))
  have huu := ball_subset_ball hδR.le hu
  have hvv := ball_subset_ball hδR.le hv
  have hExt (z : Fin n → ℝ) (hz : z ∈ S i) :=
    patchSlice_phase_extension φ (isOpen_ball.prod isOpen_ball) hφ i z u v (hab i)
      (fun t ht => ⟨⟨ball_subset_ball hδR.le (hline z hz t ht),huu⟩,
        ⟨ball_subset_ball hδR.le (hline z hz t ht),hvv⟩⟩)
  let P (z : Fin n → ℝ) : ℝ → ℝ := if hz : z ∈ S i then Classical.choose (hExt z hz) else 0
  have hP (z : Fin n → ℝ) (hz : z ∈ S i) :
      ContDiff ℝ ∞ (P z) ∧ ∀ t ∈ Icc (a i) (b i),
        P z =ᶠ[𝓝 t] fun s => φ (i.insertNth s z,v)-φ (i.insertNth s z,u) := by
    simpa only [P,dif_pos hz] using Classical.choose_spec (hExt z hz)
  let F (z : Fin n → ℝ) (t : ℝ) := g (i.insertNth t z,(u,v))
  let H (p : Fin (n+1) → ℝ) := Complex.exp (((r : ℂ)*Complex.I) *
    ((φ (p,v)-φ (p,u)) : ℂ)) * g (p,(u,v))
  have hH : ContinuousOn H (Icc a b) := by
    have hφw (w : E) (hw : w ∈ ball u₀ R) : ContinuousOn (fun p => φ (p,w)) (Icc a b) :=
      hφ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun p hp => ⟨ball_subset_ball hδR.le (hbox hp),hw⟩)
    have hph : ContinuousOn (fun p => ((φ (p,v)-φ (p,u)) : ℂ)) (Icc a b) := by
      simpa only [Function.comp_def, Complex.ofReal_sub] using
        Complex.continuous_ofReal.comp_continuousOn ((hφw v hvv).sub (hφw u huu))
    exact (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hph)).mul
        (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hHi := (patchSlice_integrableOn i (fun j => Ioc (a j) (b j))).mpr
    (patchSlice_Ioc_box_integrable a b H hH)
  have heq : EqOn (fun z : (Fin n → ℝ) × ℝ => H (i.insertNth z.2 z.1))
      (fun z => Complex.exp (((r : ℂ)*Complex.I) * (P z.1 z.2 : ℂ)) * F z.1 z.2)
      (S i ×ˢ Ioc (a i) (b i)) := by
    intro z hz
    have hp := ((hP z.1 hz.1).2 z.2 (Ioc_subset_Icc_self hz.2)).eq_of_nhds
    simp [H,F,hp]
  have hInt := hHi.congr_fun heq ((hSm i).prod measurableSet_Ioc)
  have hd := hdec i (hab i) (norm_nonneg (v-u)) hσ P F hInt ?_
  · rw [patchSlice_integral_box i (fun j => Ioc (a j) (b j)) H]
    change ‖∫ z in S i ×ˢ Ioc (a i) (b i), H (i.insertNth z.2 z.1) ∂((volume : Measure (Fin n → ℝ)).prod volume)‖ ≤ _
    rw [setIntegral_congr_fun ((hSm i).prod measurableSet_Ioc) heq]
    apply hd.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.single_le_sum (f := fun i => (volume : Measure (Fin n → ℝ)).real (S i) * (|b i-a i| * B i))
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg _) (hB j))) (Finset.mem_univ i)
  · filter_upwards [ae_restrict_mem (hSm i)] with z hz
    have hf : ContDiff ℝ ∞ (F z) := hg.comp ((patchSlice_line_smooth i z).prodMk contDiff_const)
    refine ⟨(hP z hz).1,hf,patchSlice_endpoint_eventually_zero i z _ _ _ (hsup i) _ (Or.inl le_rfl),
      patchSlice_endpoint_eventually_zero i z _ _ _ (hsup i) _ (Or.inr le_rfl),?_,?_,?_⟩
    · intro t ht
      rw [uIcc_of_le (hab i)] at ht
      have hp := hline z hz t ht
      have hj := patchKernel_slice_jet_from_germ φ (isOpen_ball.prod isOpen_ball) hφ
        i (i.insertNth 0 z) u v (P z) t
        (by rw [← patchSlice_insertNth_line]; exact ⟨ball_subset_ball hδR.le hp,huu⟩)
        (by rw [← patchSlice_insertNth_line]; exact ⟨ball_subset_ball hδR.le hp,hvv⟩)
        (by simpa only [← patchSlice_insertNth_line] using (hP z hz).2 t ht) 1
      rw [iteratedDeriv_one, ← patchSlice_insertNth_line] at hj
      rw [hj]
      exact hsg _ (ball_subset_ball hδε.le hp)
    · intro t ht j hj
      rw [uIcc_of_le (hab i)] at ht
      exact hamp i j z u v t ⟨ball_subset_closedBall (hline z hz t ht),
        ball_subset_closedBall hu,ball_subset_closedBall hv⟩
    · intro t ht j hj hjJ
      rw [uIcc_of_le (hab i)] at ht
      have hp := hline z hz t ht
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ']
      rw [patchKernel_slice_jet_from_germ φ (isOpen_ball.prod isOpen_ball) hφ
        i (i.insertNth 0 z) u v (P z) t
        (by rw [← patchSlice_insertNth_line]; exact ⟨ball_subset_ball hδR.le hp,huu⟩)
        (by rw [← patchSlice_insertNth_line]; exact ⟨ball_subset_ball hδR.le hp,hvv⟩)
        (by simpa only [← patchSlice_insertNth_line] using (hP z hz).2 t ht) (j+1)]
      rw [← patchSlice_insertNth_line]
      exact hjets i j _ (ball_subset_closedBall hp) u (ball_subset_closedBall hu) v (ball_subset_closedBall hv)

theorem patchSlice_frozen_box {n : ℕ}
    (φ : (Fin (n+1) → ℝ) × E → ℝ) (g : (Fin (n+1) → ℝ) × (E × E) → ℂ)
    (p₀ : Fin (n+1) → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀)))
    (hg : ContDiff ℝ ∞ g) (J : ℕ) :
    ∃ δ > (0:ℝ), δ < R ∧
      ∀ a b : Fin (n+1) → ℝ, a ≤ b → Icc a b ⊆ ball p₀ δ →
      ∃ C ≥ (0:ℝ),
        ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ, u ≠ v →
        (∀ i, tsupport (fun p => g (p,(u,v))) ⊆ {p | p i ∈ Ioo (a i) (b i)}) →
        ∀ r : ℝ, ‖∫ p in patchSliceBox (fun i => Ioc (a i) (b i)),
          Complex.exp (((r : ℂ)*Complex.I) * ((φ (p,v) - φ (p,u)) : ℂ)) *
            g (p,(u,v))‖ ≤ C / (1 + |r| * ‖v-u‖)^J := by
  obtain ⟨δ,hδ,hδR,h⟩ := patchSlice_frozen_box_uniform φ p₀ u₀ R hR hφ hinj
  exact ⟨δ,hδ,hδR,h g hg J⟩

end Falconer

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The same estimate on the diagonal, by the zeroth amplitude bound.
This supplies the actual all-pairs bound needed by the Schur estimate. -/
theorem patchSlice_frozen_box_allPairs_uniform {n : ℕ}
    (φ : (Fin (n+1) → ℝ) × E → ℝ)
    (p₀ : Fin (n+1) → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀)))
    : ∃ δ > (0:ℝ), δ < R ∧
      ∀ (g : (Fin (n+1) → ℝ) × (E × E) → ℂ), ContDiff ℝ ∞ g → ∀ J : ℕ,
      ∀ a b : Fin (n+1) → ℝ, a ≤ b → Icc a b ⊆ ball p₀ δ →
      ∃ C ≥ (0:ℝ),
        ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ,
        (∀ i, tsupport (fun p => g (p,(u,v))) ⊆ {p | p i ∈ Ioo (a i) (b i)}) →
        ∀ r : ℝ, ‖∫ p in patchSliceBox (fun i => Ioc (a i) (b i)),
          Complex.exp (((r : ℂ)*Complex.I) * ((φ (p,v) - φ (p,u)) : ℂ)) *
            g (p,(u,v))‖ ≤ C / (1 + |r| * ‖v-u‖)^J := by
  obtain ⟨δ,hδ,hδR,h⟩ := patchSlice_frozen_box_uniform φ p₀ u₀ R hR hφ hinj
  refine ⟨δ,hδ,hδR,?_⟩
  intro g hg J
  let K := closedBall p₀ δ ×ˢ (closedBall u₀ δ ×ˢ closedBall u₀ δ)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall p₀ δ).prod
    ((isCompact_closedBall u₀ δ).prod (isCompact_closedBall u₀ δ))).exists_bound_of_continuousOn
      hg.continuous.continuousOn
  intro a b hab hb
  obtain ⟨C,hC,hbnd⟩ := h g hg J a b hab hb
  let S := patchSliceBox (fun i => Ioc (a i) (b i))
  let D := max C (max M 0 * (volume : Measure (Fin (n+1) → ℝ)).real S)
  refine ⟨D,hC.trans (le_max_left _ _),?_⟩
  intro u hu v hv hsup r
  by_cases he : u = v
  · subst v
    simp only [sub_self, norm_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul, add_zero, one_pow, div_one]
    apply le_trans (norm_setIntegral_le_of_norm_le_const (patchSlice_Ioc_box_finite a b) _)
      (le_max_right _ _)
    intro p hp
    exact (hM (p,(u,u)) ⟨ball_subset_closedBall (hb (patchSlice_Ioc_box_subset a b hp)),
      ball_subset_closedBall hu,ball_subset_closedBall hu⟩).trans (le_max_left _ _)
  · exact (hbnd u hu v hv he hsup r).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

theorem patchSlice_frozen_box_allPairs {n : ℕ}
    (φ : (Fin (n+1) → ℝ) × E → ℝ) (g : (Fin (n+1) → ℝ) × (E × E) → ℂ)
    (p₀ : Fin (n+1) → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀)))
    (hg : ContDiff ℝ ∞ g) (J : ℕ) :
    ∃ δ > (0:ℝ), δ < R ∧
      ∀ a b : Fin (n+1) → ℝ, a ≤ b → Icc a b ⊆ ball p₀ δ →
      ∃ C ≥ (0:ℝ),
        ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ,
        (∀ i, tsupport (fun p => g (p,(u,v))) ⊆ {p | p i ∈ Ioo (a i) (b i)}) →
        ∀ r : ℝ, ‖∫ p in patchSliceBox (fun i => Ioc (a i) (b i)),
          Complex.exp (((r : ℂ)*Complex.I) * ((φ (p,v) - φ (p,u)) : ℂ)) *
            g (p,(u,v))‖ ≤ C / (1 + |r| * ‖v-u‖)^J := by
  obtain ⟨δ,hδ,hδR,h⟩ := patchSlice_frozen_box_allPairs_uniform φ p₀ u₀ R hR hφ hinj
  exact ⟨δ,hδ,hδR,h g hg J⟩

end Falconer

namespace Falconer

open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]

/-- The genuine oscillatory adjoint kernel satisfies the all-pairs
inverse-polynomial bound with output restriction to the actual box. -/
theorem patchSlice_oscillatoryAdjoint_bound_uniform {n : ℕ}
    (φ : (Fin (n+1) → ℝ) × E → ℝ)
    (p₀ : Fin (n+1) → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀)))
    : ∃ δ > (0:ℝ), δ < R ∧
      ∀ (a : (Fin (n+1) → ℝ) × E → ℂ), ContDiff ℝ ∞ a → ∀ J : ℕ,
      ∀ l b : Fin (n+1) → ℝ, l ≤ b → Icc l b ⊆ ball p₀ δ →
      ∃ C ≥ (0:ℝ),
        ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ,
        (∀ i, tsupport (fun p => a (p,u)) ⊆ {p | p i ∈ Ioo (l i) (b i)}) →
        ∀ r : ℝ,
          ‖smoothPatchAdjointKernel ((volume : Measure (Fin (n+1) → ℝ)).restrict
            (patchSliceBox (fun i => Ioc (l i) (b i))))
            (smoothPatchOscillatoryAmplitude r φ a) (u,v)‖ ≤ C / (1 + |r| * ‖v-u‖)^J := by
  obtain ⟨δ,hδ,hδR,h⟩ := patchSlice_frozen_box_allPairs_uniform φ p₀ u₀ R hR hφ hinj
  refine ⟨δ,hδ,hδR,?_⟩
  intro a ha J
  let g (q : (Fin (n+1) → ℝ) × (E × E)) := a (q.1,q.2.1) * conj (a (q.1,q.2.2))
  have hg : ContDiff ℝ ∞ g := by
    have h₁ : ContDiff ℝ ∞ (fun q : (Fin (n+1) → ℝ) × (E × E) => a (q.1,q.2.1)) :=
      ha.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have h₂ : ContDiff ℝ ∞ (fun q : (Fin (n+1) → ℝ) × (E × E) => a (q.1,q.2.2)) :=
      ha.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
    exact h₁.mul (Complex.conjCLE.contDiff.comp h₂)
  intro l b hl hbox
  obtain ⟨C,hC,hbnd⟩ := h g hg J l b hl hbox
  refine ⟨C,hC,?_⟩
  intro u hu v hv hsup r
  rw [smoothPatch_oscillatoryAdjoint_identity]
  simp only [Complex.ofReal_sub]
  apply hbnd u hu v hv _ r
  intro i
  exact tsupport_mul_subset_left.trans (hsup i)

theorem patchSlice_oscillatoryAdjoint_bound {n : ℕ}
    (φ : (Fin (n+1) → ℝ) × E → ℝ) (a : (Fin (n+1) → ℝ) × E → ℂ)
    (p₀ : Fin (n+1) → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀)))
    (ha : ContDiff ℝ ∞ a) (J : ℕ) :
    ∃ δ > (0:ℝ), δ < R ∧
      ∀ l b : Fin (n+1) → ℝ, l ≤ b → Icc l b ⊆ ball p₀ δ →
      ∃ C ≥ (0:ℝ),
        ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ,
        (∀ i, tsupport (fun p => a (p,u)) ⊆ {p | p i ∈ Ioo (l i) (b i)}) →
        ∀ r : ℝ,
          ‖smoothPatchAdjointKernel ((volume : Measure (Fin (n+1) → ℝ)).restrict
            (patchSliceBox (fun i => Ioc (l i) (b i))))
            (smoothPatchOscillatoryAmplitude r φ a) (u,v)‖ ≤ C / (1 + |r| * ‖v-u‖)^J := by
  obtain ⟨δ,hδ,hδR,h⟩ := patchSlice_oscillatoryAdjoint_bound_uniform φ p₀ u₀ R hR hφ hinj
  exact ⟨δ,hδ,hδR,h a ha J⟩

end Falconer
