import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! A frozen mixed minor selects a single scalar output direction for each
input pair, on the entire output box. The sign cannot change on that box.
Higher order output directional derivatives obey the corresponding
input-difference bound on smaller compact product balls. -/
open Set Metric
open scoped ContDiff Topology
namespace Falconer
variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smoothPatch_frozen_error {K : Set E} (hK : Convex ℝ K)
    (g : E → F) (D : E → E →L[ℝ] F) (A : E →L[ℝ] F) (ε : ℝ)
    (hd : ∀ u ∈ K, HasFDerivWithinAt g (D u) K u)
    (hclose : ∀ u ∈ K, ‖D u-A‖ ≤ ε)
    (u v : E) (hu : u ∈ K) (hv : v ∈ K) :
    ‖g v-g u-A (v-u)‖ ≤ ε*‖v-u‖ :=
  hK.norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hclose hu hv

/-- Selection in the finite sup norm. One coordinate and sign, chosen
only from the frozen linear image of the input difference, works for all
perturbed vectors. -/
theorem smoothPatch_frozen_coordinate {n : ℕ} (A : E →L[ℝ] (Fin n → ℝ))
    {m : ℝ} (hm : 0 < m) (hA : ∀ h, m*‖h‖ ≤ ‖A h‖) {h : E} (hh : h ≠ 0) :
    ∃ i : Fin n, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ v : Fin n → ℝ, ‖v-A h‖ ≤ (m/2)*‖h‖ →
        (m/2)*‖h‖ ≤ σ*v i := by
  have hpos : 0 < m*‖h‖ := mul_pos hm (norm_pos_iff.mpr hh)
  have hi : ∃ i : Fin n, m*‖h‖ ≤ ‖A h i‖ := by
    by_contra! he
    exact (not_lt_of_ge (hA h)) ((pi_norm_lt_iff hpos).mpr he)
  obtain ⟨i,hi⟩ := hi
  rw [Real.norm_eq_abs] at hi
  refine ⟨i, if 0 ≤ A h i then 1 else -1, ?_, ?_⟩
  · split_ifs <;> simp
  · intro v hv
    have heb : ‖(v-A h) i‖ ≤ _ := (norm_le_pi_norm (v-A h) i).trans hv
    change ‖v i-A h i‖ ≤ _ at heb
    rw [Real.norm_eq_abs, abs_le] at heb
    split_ifs with hsign
    · rw [abs_of_nonneg hsign] at hi
      rw [one_mul]
      linarith
    · rw [abs_of_neg (lt_of_not_ge hsign)] at hi
      rw [neg_one_mul]
      linarith

/-- Partial input derivative of a jointly differentiable map. -/
theorem smoothPatch_frozen_partial {g : P × E → F} {p : P} {u : E}
    (h : DifferentiableAt ℝ g (p,u)) :
    HasFDerivAt (fun v => g (p,v))
      ((fderiv ℝ g (p,u)).comp (ContinuousLinearMap.inr ℝ P E)) u := by
  have hp := (hasFDerivAt_const (𝕜 := ℝ) p u).prodMk (hasFDerivAt_id u)
  have he : (0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.inr ℝ P E := by ext v <;> rfl
  rw [he] at hp
  exact h.hasFDerivAt.comp u hp

noncomputable def smoothPatchMixed (g : P × E → F) (p : P × E) : E →L[ℝ] F :=
  (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ P E)

theorem smoothPatch_mixed_continuous {g : P × E → F} {U : Set (P × E)}
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContinuousOn (smoothPatchMixed g) U :=
  (hg.continuousOn_fderiv_of_isOpen ho (by simp)).clm_comp continuous_const.continuousOn

/-- Smoothness and injectivity of the frozen mixed derivative yield a
uniform fixed-coordinate and fixed-sign derivative lower bound on all
output points of the smaller product ball. -/
theorem smoothPatch_frozen_uniform [FiniteDimensional ℝ E] {n : ℕ}
    (g : P × E → (Fin n → ℝ)) (p₀ : P) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hg : ContDiffOn ℝ ∞ g (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed g (p₀,u₀))) :
    ∃ δ > (0:ℝ), δ ≤ R ∧ ∃ c > (0:ℝ),
      ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ, u ≠ v →
      ∃ i : Fin n, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ p ∈ ball p₀ δ, c*‖v-u‖ ≤ σ*(g (p,v) i-g (p,u) i) := by
  let A := smoothPatchMixed g (p₀,u₀)
  obtain ⟨K,hK,hanti⟩ := (A.toLinearMap.injective_iff_antilipschitz).mp hinj
  let m := (K:ℝ)⁻¹
  have hm : 0 < m := inv_pos.mpr (by exact_mod_cast hK)
  have hA (v : E) : m*‖v‖ ≤ ‖A v‖ := by
    simpa [m,dist_eq_norm] using hanti.mul_le_dist v 0
  have hc : ContinuousAt (smoothPatchMixed g) (p₀,u₀) :=
    (smoothPatch_mixed_continuous (isOpen_ball.prod isOpen_ball) hg).continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hR,mem_ball_self hR⟩)
  obtain ⟨e,he,hclose⟩ := continuousAt_iff.mp hc (m/2) (by positivity)
  let δ := min R e
  have hδ : 0 < δ := lt_min hR he
  have hδR : δ ≤ R := min_le_left _ _
  have hδe : δ ≤ e := min_le_right _ _
  refine ⟨δ,hδ,hδR,m/2,by positivity,?_⟩
  intro u hu v hv hne
  obtain ⟨i,σ,hσ,hi⟩ := smoothPatch_frozen_coordinate A hm hA (sub_ne_zero.mpr hne.symm)
  refine ⟨i,σ,hσ,fun p hp => ?_⟩
  have hb := smoothPatch_frozen_error (convex_ball u₀ δ) (fun w => g (p,w))
    (fun w => smoothPatchMixed g (p,w)) A (m/2) ?_ ?_ u v hu hv
  · exact hi _ hb
  · intro w hw
    have hmem : (p,w) ∈ ball p₀ R ×ˢ ball u₀ R :=
      ⟨ball_subset_ball hδR hp,ball_subset_ball hδR hw⟩
    exact (smoothPatch_frozen_partial ((hg.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).differentiableAt (by simp))).hasFDerivWithinAt
  · intro w hw
    have hpd : dist p p₀ < e := (mem_ball.mp hp).trans_le hδe
    have hwd : dist w u₀ < e := (mem_ball.mp hw).trans_le hδe
    have hpair : dist (p,w) (p₀,u₀) < e := by rw [Prod.dist_eq]; exact max_lt hpd hwd
    exact le_of_lt (by simpa only [dist_eq_norm,A] using hclose hpair)

/-- A jointly smooth phase's coordinate derivative perpendicular to the
input slice. Its mixed derivative is therefore the genuine second
derivative, not an independent array. -/
noncomputable def smoothPatchOutputGradient {n : ℕ}
    (φ : (Fin n → ℝ) × E → ℝ) (p : (Fin n → ℝ) × E) : Fin n → ℝ :=
  fun i => fderiv ℝ φ p (Pi.single i 1,0)

theorem smoothPatch_outputGradient_smooth {n : ℕ} {φ : (Fin n → ℝ) × E → ℝ}
    {U : Set ((Fin n → ℝ) × E)} (ho : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (smoothPatchOutputGradient φ) U := by
  apply contDiffOn_pi.mpr
  intro i
  exact (hφ.fderiv_of_isOpen ho (by simp)).clm_apply contDiff_const.contDiffOn

theorem smoothPatch_phase_frozen_uniform [FiniteDimensional ℝ E] {n : ℕ}
    (φ : (Fin n → ℝ) × E → ℝ) (p₀ : Fin n → ℝ) (u₀ : E) (R : ℝ) (hR : 0 < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (hinj : Function.Injective (smoothPatchMixed (smoothPatchOutputGradient φ) (p₀,u₀))) :
    ∃ δ > (0:ℝ), δ ≤ R ∧ ∃ c > (0:ℝ),
      ∀ u ∈ ball u₀ δ, ∀ v ∈ ball u₀ δ, u ≠ v →
      ∃ i : Fin n, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ p ∈ ball p₀ δ,
          c*‖v-u‖ ≤ σ*(fderiv ℝ φ (p,v) (Pi.single i 1,0) -
            fderiv ℝ φ (p,u) (Pi.single i 1,0)) :=
  smoothPatch_frozen_uniform _ p₀ u₀ R hR
    (smoothPatch_outputGradient_smooth (isOpen_ball.prod isOpen_ball) hφ) hinj

/-- Joint directional derivative of arbitrary order. Only the output
coordinate is differentiated, so the same input difference persists. -/
noncomputable def smoothPatchOutputJet {n : ℕ}
    (φ : (Fin n → ℝ) × E → ℝ) (i : Fin n) : ℕ → ((Fin n → ℝ) × E → ℝ)
  | 0 => φ
  | k+1 => fun p => fderiv ℝ (smoothPatchOutputJet φ i k) p (Pi.single i 1,0)

theorem smoothPatch_outputJet_smooth {n : ℕ} {φ : (Fin n → ℝ) × E → ℝ}
    {U : Set ((Fin n → ℝ) × E)} (ho : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (i : Fin n) (k : ℕ) :
    ContDiffOn ℝ ∞ (smoothPatchOutputJet φ i k) U := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    exact (ih.fderiv_of_isOpen ho (by simp)).clm_apply contDiff_const.contDiffOn

/-- Every finite-order output jet is Lipschitz in the input on compact
product subballs, uniformly over the output ball. Thus the phase
difference has all higher scalar derivative bounds proportional to the
input difference. -/
theorem smoothPatch_outputJet_difference [FiniteDimensional ℝ E] {n : ℕ}
    (φ : (Fin n → ℝ) × E → ℝ) (p₀ : Fin n → ℝ) (u₀ : E)
    {R δ : ℝ} (hδ : δ < R)
    (hφ : ContDiffOn ℝ ∞ φ (ball p₀ R ×ˢ ball u₀ R))
    (i : Fin n) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ closedBall p₀ δ, ∀ u ∈ closedBall u₀ δ, ∀ v ∈ closedBall u₀ δ,
      ‖smoothPatchOutputJet φ i k (p,v)-smoothPatchOutputJet φ i k (p,u)‖ ≤ C*‖v-u‖ := by
  let g := smoothPatchOutputJet φ i k
  let U := ball p₀ R ×ˢ ball u₀ R
  let K := closedBall p₀ δ ×ˢ closedBall u₀ δ
  have ho : IsOpen U := isOpen_ball.prod isOpen_ball
  have hg : ContDiffOn ℝ ∞ g U := smoothPatch_outputJet_smooth ho hφ i k
  have hKU : K ⊆ U := Set.prod_mono (closedBall_subset_ball hδ) (closedBall_subset_ball hδ)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p₀ δ).prod (isCompact_closedBall u₀ δ)).exists_bound_of_continuousOn
    ((smoothPatch_mixed_continuous ho hg).mono hKU)
  refine ⟨max C 0,le_max_right _ _,fun p hp u hu v hv => ?_⟩
  exact (convex_closedBall u₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (smoothPatch_frozen_partial ((hg.contDiffAt (ho.mem_nhds (hKU ⟨hp,hw⟩))).differentiableAt (by simp))).hasFDerivWithinAt)
    (fun w hw => (hC (p,w) ⟨hp,hw⟩).trans (le_max_left _ _)) hu hv

/-- The recursive joint jets are exactly the ordinary iterated
derivatives along the chosen output line, including for differences
of two phases. The open joint domain supplies all local equalities
needed when differentiating successive derivatives. -/
theorem smoothPatch_outputJet_line_difference {n : ℕ}
    (φ : (Fin n → ℝ) × E → ℝ) {U : Set ((Fin n → ℝ) × E)}
    (ho : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (p : Fin n → ℝ) (i : Fin n) (u v : E) (k : ℕ) (t : ℝ)
    (hu : (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),u) ∈ U) (hv : (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),v) ∈ U) :
    iteratedDeriv k (fun s : ℝ => φ (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),v) -
      φ (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),u)) t =
      smoothPatchOutputJet φ i k (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),v) -
        smoothPatchOutputJet φ i k (p+t • (Pi.single i (1:ℝ) : Fin n → ℝ),u) := by
  let q (w : E) (s : ℝ) := (p,w) + s • ((Pi.single i (1:ℝ) : Fin n → ℝ), (0:E))
  have hq (w : E) (s : ℝ) : q w s = (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),w) := by
    simp [q]
  have hcont (w : E) : Continuous (q w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hd (w : E) (s : ℝ) : HasDerivAt (q w) ((Pi.single i (1:ℝ) : Fin n → ℝ), (0:E)) s := by
    simpa [q] using ((hasDerivAt_id s).smul_const ((Pi.single i (1:ℝ) : Fin n → ℝ), (0:E))).const_add (p,w)
  change iteratedDeriv k (fun s : ℝ => φ (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),v) -
    φ (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),u)) t = _
  have he (w : E) : (fun s : ℝ => (p+s • (Pi.single i (1:ℝ) : Fin n → ℝ),w)) = q w := by
    funext s; exact (hq w s).symm
  simp only [← hq] at hu hv ⊢
  induction k generalizing t with
  | zero => simp [smoothPatchOutputJet]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    let W := (q u) ⁻¹' U ∩ (q v) ⁻¹' U
    have hW : IsOpen W := (ho.preimage (hcont u)).inter (ho.preimage (hcont v))
    have ht : t ∈ W := ⟨hu,hv⟩
    have hEq : iteratedDeriv k (fun s => φ (q v s)-φ (q u s)) =ᶠ[𝓝 t]
        (fun s => smoothPatchOutputJet φ i k (q v s)-smoothPatchOutputJet φ i k (q u s)) := by
      filter_upwards [hW.mem_nhds ht] with s hs
      exact ih s hs.1 hs.2
    rw [hEq.deriv_eq]
    have hjet := smoothPatch_outputJet_smooth ho hφ i k
    have hD (w : E) (hw : q w t ∈ U) :=
      (((hjet.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd w t))
    exact ((hD v hv).sub (hD u hu)).deriv

end Falconer
