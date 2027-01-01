import Falconer.ScaledChartJets
import Falconer.FixedFrameMorseWitness
import Falconer.AngularAmplitudeProduct

/-! Compact scalar-slice jet budgets on a fixed collar. Oscillatory phase
and symbol amplitudes remain separate; only the latter carries scale. -/
open Set Filter Metric
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace Falconer

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffOn_iteratedDeriv_fiber {U : Set (P × ℝ)}
    (hU : IsOpen U) {f : P × ℝ → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ n : ℕ, ContDiffOn ℝ ∞
      (fun z : P × ℝ => iteratedDeriv n (fun t => f (z.1,t)) z.2) U := by
  intro n
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    let g (z : P × ℝ) := iteratedDeriv n (fun t => f (z.1,t)) z.2
    let J := ContinuousLinearMap.inr ℝ P ℝ
    let L := (ContinuousLinearMap.compL ℝ ℝ (P × ℝ) F).flip J
    have h : ContDiffOn ℝ ∞ (fun z : P × ℝ =>
        fderiv ℝ (fun t => g (z.1,t)) z.2) U := by
      apply (L.contDiff.comp_contDiffOn (ih.fderiv_of_isOpen hU (by simp))).congr
      rintro ⟨p,t⟩ ht
      have h' := ((ih.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p t)
      exact h'.fderiv
    have h' := h.clm_apply (contDiffOn_const (c := (1:ℝ)))
    convert h' using 1
    ext z
    rw [iteratedDeriv_succ, fderiv_deriv]

theorem compact_scalar_fiber_jet_bound {U K : Set (P × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : P × ℝ → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ n z, z ∈ K →
      ‖iteratedDeriv n (fun t => f (z.1,t)) z.2‖ ≤ B n := by
  have he (n : ℕ) : ∃ b ≥ (0:ℝ), ∀ z ∈ K,
      ‖iteratedDeriv n (fun t => f (z.1,t)) z.2‖ ≤ b := by
    obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_iteratedDeriv_fiber hU hf n).continuousOn.mono hKU)
    exact ⟨max 0 b, le_max_left _ _,fun z hz => (hb z hz).trans (le_max_right _ _)⟩
  choose B hB hjet using he
  exact ⟨B,hB,hjet⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For fixed axis, parameter and transverse variables are held fixed in
every scalar derivative. Compact pullback gives one phase budget even on
the full closed product, not just on the support. -/
theorem compact_axis_scalar_jet_bound {U : Set (P × V)} (hU : IsOpen U)
    {f : P × V → F} (hf : ContDiffOn ℝ ∞ f U)
    (u : V) {K : Set ((P × V) × ℝ)} (hK : IsCompact K)
    (hKU : ∀ z ∈ K, (z.1.1,z.1.2 + z.2 • u) ∈ U) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ n z, z ∈ K →
      ‖iteratedDeriv n (fun t => f (z.1.1,z.1.2+t • u)) z.2‖ ≤ B n := by
  let g := fun z : (P × V) × ℝ => (z.1.1,z.1.2 + z.2 • u)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))
  exact compact_scalar_fiber_jet_bound (hU.preimage hg.continuous) hK hKU
    (hf.comp hg.contDiffOn (fun _ h => h))

/-- Scalar amplitude budget preserved by a fixed smooth multiplier
whose unscaled derivatives are bounded on the closed slice. -/
theorem remote_scaled_mul_jet {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) {A B : ℕ → ℝ}
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    {W : ℝ} (hW : 1 ≤ W) (x : ℝ) (n : ℕ)
    (jA : ∀ i ≤ n, ‖iteratedDeriv i a x‖ ≤ A i)
    (jB : ∀ i ≤ n, ‖iteratedDeriv i b x‖ ≤ B i * W^i) :
    ‖iteratedDeriv n (fun t => a t * b t) x‖ ≤ angularJetMul A B n * W^n := by
  apply norm_iteratedDeriv_angular_mul_le ha hb hA (by linarith) x n _ jB
  intro i hi
  exact (jA i hi).trans (le_mul_of_one_le_right (hA i) (one_le_pow₀ hW))

/-- Symbol composition with a fixed chart, retaining the scale W^n
rather than incurring additional powers from chart derivatives. -/
theorem remote_scaled_comp_jet {g : ℝ → V} {f : V → ℂ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    {W C M : ℝ} (hW : 1 ≤ W) (x : ℝ) (n : ℕ)
    (ho : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ C * W^i)
    (hi : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ M^i) :
    ‖iteratedDeriv n (f ∘ g) x‖ ≤ n.factorial * C * M^n * W^n := by
  have hWp : 0 < W := by linarith
  have h := norm_iteratedFDeriv_scaled_comp_le hf hg
    (δ := W⁻¹) (inv_pos.mpr hWp) ((inv_le_one₀ hWp).mpr hW) x
    (by simpa only [inv_inv] using ho) hi
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, inv_inv, mul_pow, ← mul_assoc] at h
  exact h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]

/-- Actual normalized phase on the remote chart has one uniform scalar jet
budget on any compact subset of its smooth parameter-angle preimage. Its
scalar derivative has the same budget with a shift of derivative order. -/
theorem actualRemote_fixedAxis_phase_jets
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (e : E) (T : H →ₗᵢ[ℝ] E) (u : H)
    {K : Set ((FixedFrameMorseParameter E × H) × ℝ)} (hK : IsCompact K)
    (hdom : ∀ z ∈ K, fixedFrameMorseInput e T (z.1.1,z.1.2+z.2 • u) ∈
      Ioo (-δ) δ ×ˢ angularSegmentDomain O R) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ n z, z ∈ K →
      ‖iteratedFDeriv ℝ n (deriv (fun t =>
        fixedFrameZoomScalar Ψ e T (z.1.1.1,z.1.1.2,z.1.2+t • u))) z.2‖ ≤ B (n+1) := by
  let D := (fixedFrameMorseInput e T) ⁻¹' (Ioo (-δ) δ ×ˢ angularSegmentDomain O R)
  obtain ⟨hD0,_,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  have hD : IsOpen D :=
    (isOpen_Ioo.prod hD0).preimage (contDiff_fixedFrameMorseInput e T).continuous
  have hf := fixedFrameMorseScalar_contDiffOn hδ hO hR hcR hΨ hflat e T
    (S := D) (fun _ hz => hz)
  obtain ⟨B,hB,hj⟩ := compact_axis_scalar_jet_bound hD hf u hK hdom
  refine ⟨B,hB,fun n z hz => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ']
  exact hj (n+1) z hz


/-- The actual gnomonic chart density times a fixed smooth spherical
cutoff has an unscaled scalar derivative budget uniformly for a compact
set of slice parameters. -/
theorem actualRemote_chart_multiplier_jets
    (e : E) (T : H →ₗᵢ[ℝ] E) (u : H) (d : ℕ)
    (β : P × E → ℝ) (hβ : ContDiff ℝ ∞ β)
    {K : Set ((P × H) × ℝ)} (hK : IsCompact K) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ n z, z ∈ K →
      ‖iteratedDeriv n (fun t => ((β (z.1.1,gnomonicChart e T (z.1.2+t • u)) *
        (Real.sqrt (1+‖z.1.2+t • u‖^2))⁻¹ ^ d : ℝ) : ℂ)) z.2‖ ≤ B n := by
  let f (z : P × H) := ((β (z.1,gnomonicChart e T z.2) *
    (Real.sqrt (1+‖z.2‖^2))⁻¹ ^ d : ℝ) : ℂ)
  have hchart := (gnomonicChart_contDiff e T).comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P × H → H))
  have hcut := hβ.comp (contDiff_fst.prodMk hchart)
  have hq : ContDiff ℝ ∞ (fun z : P × H => 1+‖z.2‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hd := ((hq.sqrt (fun z => by positivity)).inv
    (fun z => (Real.sqrt_pos.2 (by positivity)).ne')).pow d
  have hf : ContDiff ℝ ∞ f := Complex.ofRealLI.contDiff.comp (hcut.mul hd)
  exact compact_axis_scalar_jet_bound isOpen_univ hf.contDiffOn u hK (fun _ _ => mem_univ _)


/-- Uniform scale-sharp jets on every unit-speed slice of a fixed gnomonic
chart; the symbol is differentiated only at its chart image. -/
theorem actualRemote_scaled_chart_symbol_jets
    (e : E) (T : H →ₗᵢ[ℝ] E) (R : ℝ) (n : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ (f : E → ℂ), ContDiff ℝ ∞ f →
      ∀ {W C : ℝ}, 1 ≤ W →
      ∀ (y u : H) (t : ℝ), ‖u‖ ≤ 1 → ‖y+t • u‖ ≤ R →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i f (gnomonicChart e T (y+t • u))‖ ≤ C*W^i) →
      ‖iteratedDeriv n (fun v => f (gnomonicChart e T (y+v • u))) t‖ ≤
        M*C*W^n := by
  choose B hB hBb using (fun i => gnomonicChart_rotated_jet_bound e T R i)
  let m : ℝ := 1 + ∑ i ∈ Finset.range (n+1), B i
  have hm : 1 ≤ m := by
    dsimp [m]
    linarith [Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ => hB i)]
  refine ⟨n.factorial*m^n, by positivity,fun f hf W C hW y u t hu ht ho => ?_⟩
  let g := fun v : ℝ => gnomonicChart e T (y+v • u)
  have hg : ContDiff ℝ ∞ g := (gnomonicChart_contDiff e T).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hi (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i g t‖ ≤ m^i := by
    have hBi : B i ≤ ∑ j ∈ Finset.range (n+1), B j :=
      Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_range.mpr (by omega))
    have h := hBb i (LinearIsometry.id : E →ₗᵢ[ℝ] E) (y+t • u) ht
    have h' : ‖iteratedFDeriv ℝ i (gnomonicChart e T) (y+t • u)‖ ≤ B i := by
      simpa using h
    exact (iteratedFDeriv_affine_line_le (gnomonicChart_contDiff e T) y u hu t i).trans
      (h'.trans ((show B i ≤ m by dsimp [m]; linarith).trans
        (le_self_pow₀ hm (by omega))))
  have h := remote_scaled_comp_jet hg hf hW t n ho hi
  simpa only [g,Function.comp_apply,mul_right_comm (n.factorial : ℝ) C (m^n)] using h


/-- The actual local multiplier and symbol are combined with no
extra scale loss; the constants are independent of the scale and the
symbol chosen. -/
theorem actualRemote_weighted_symbol_jets
    (e : E) (T : H →ₗᵢ[ℝ] E) (u : H) (hu : ‖u‖ ≤ 1) (d : ℕ)
    (β : P × E → ℝ) (hβ : ContDiff ℝ ∞ β)
    {K : Set ((P × H) × ℝ)} (hK : IsCompact K) (R : ℝ)
    (hKR : ∀ z ∈ K, ‖z.1.2 + z.2 • u‖ ≤ R) :
    ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧
      ∀ (f : P → E → ℂ) (hf : ∀ p, ContDiff ℝ ∞ (f p))
      {W : ℝ}, 1 ≤ W → ∀ n z, z ∈ K →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (f z.1.1) (gnomonicChart e T (z.1.2+z.2 • u))‖ ≤ W^i) →
      ‖iteratedDeriv n (fun t =>
        ((β (z.1.1,gnomonicChart e T (z.1.2+t • u)) *
          (Real.sqrt (1+‖z.1.2+t • u‖^2))⁻¹ ^ d : ℝ) : ℂ) *
        f z.1.1 (gnomonicChart e T (z.1.2+t • u))) z.2‖ ≤ A n * W^n := by
  obtain ⟨B,hB,hBj⟩ := actualRemote_chart_multiplier_jets e T u d β hβ hK
  choose C hC hCj using (fun n => actualRemote_scaled_chart_symbol_jets e T R n)
  refine ⟨angularJetMul B C,angularJetMul_nonneg hB hC,fun f hf W hW n z hz hjet => ?_⟩
  let g (t : ℝ) := gnomonicChart e T (z.1.2+t • u)
  let a (t : ℝ) : ℂ := ((β (z.1.1,g t) *
    (Real.sqrt (1+‖z.1.2+t • u‖^2))⁻¹ ^ d : ℝ) : ℂ)
  let b (t : ℝ) : ℂ := f z.1.1 (g t)
  have hline : ContDiff ℝ ∞ (fun t : ℝ => z.1.2+t • u) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg : ContDiff ℝ ∞ g := (gnomonicChart_contDiff e T).comp hline
  have hcut := hβ.comp ((contDiff_const (c := z.1.1)).prodMk hg)
  have hq : ContDiff ℝ ∞ (fun t : ℝ => 1+‖z.1.2+t • u‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp hline)
  have hd := ((hq.sqrt (fun t => by positivity)).inv
    (fun t => (Real.sqrt_pos.2 (by positivity)).ne')).pow d
  have ha : ContDiff ℝ ∞ a := Complex.ofRealLI.contDiff.comp (hcut.mul hd)
  have hb : ContDiff ℝ ∞ b := (hf _).comp hg
  apply remote_scaled_mul_jet ha hb hB hC hW z.2 n
  · intro i hi
    exact hBj i z hz
  · intro i hi
    simpa only [mul_one] using hCj i (f z.1.1) (hf _) (C := 1) hW z.1.2 u z.2 hu
      (hKR z hz) (fun j hj => by simpa only [one_mul] using hjet j (hj.trans hi))


end Falconer
