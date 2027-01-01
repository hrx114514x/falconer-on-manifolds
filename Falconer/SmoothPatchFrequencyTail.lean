import Falconer.RejectedAngularSlice
import Falconer.AnnularFourierTail
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pi
import Falconer.ScaledChartJets

open Set Filter MeasureTheory
open scoped ContDiff Interval ENNReal Topology
namespace Falconer

/-- The max-norm coordinate depends only on the frequency, not the point
in the integration box. -/
theorem smoothPatch_freq_max_coordinate {ι : Type*} [Fintype ι] [Nonempty ι]
    (ξ : ι → ℝ) : ∃ i, |ξ i| = ‖ξ‖ := by
  classical
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => |ξ i|) Finset.univ_nonempty
  refine ⟨i,le_antisymm ?_ ?_⟩
  · simpa [Real.norm_eq_abs] using (norm_le_pi_norm ξ i)
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (ξ i))).2
    intro j
    simpa [Real.norm_eq_abs] using hmax j (Finset.mem_univ j)

open scoped BigOperators

/-- Splitting the actual joint Fourier linear form along one coordinate. -/
theorem smoothPatch_frequency_linear_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ z : ι → ℝ) (i : ι) (x : ℝ) :
    -(∑ j, ξ j * Function.update z i x j) =
      -ξ i*x - ∑ j ∈ Finset.univ.erase i, ξ j*z j := by
  have he := Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun j => ξ j * Function.update z i x j) (Finset.mem_univ i)
  rw [← he]
  simp only [Function.update_self]
  have hsum : (∑ j ∈ Finset.univ.erase i, ξ j*Function.update z i x j) =
      ∑ j ∈ Finset.univ.erase i, ξ j*z j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum]
  ring

/-- For jointly smooth F the derivative of the actual coordinate slice is
the evaluation of the joint derivative on the coordinate unit vector. -/
theorem smoothPatch_frequency_slice_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (z : ι → ℝ) (i : ι) (x : ℝ) :
    HasDerivAt (fun t => F (Function.update z i t))
      (fderiv ℝ F (Function.update z i x) (Pi.single i 1)) x := by
  exact (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_update z i x)

/-- Actual coordinate restriction is an affine line of unit speed, so no
larger constants are needed for any of its derivatives. -/
theorem smoothPatch_frequency_slice_jet {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : (ι → ℝ) → W} (hF : ContDiff ℝ ∞ F) (z : ι → ℝ) (i : ι) (x : ℝ)
    (n : ℕ) : ‖iteratedDeriv n (fun t => F (Function.update z i t)) x‖ ≤
      ‖iteratedFDeriv ℝ n F (Function.update z i x)‖ := by
  have hline (t : ℝ) : Function.update z i t =
      Function.update z i 0 + t • (Pi.single i (1:ℝ) : ι → ℝ) := by
    ext j
    by_cases hj : j=i
    · subst j; simp
    · simp [Function.update_of_ne hj,Pi.single_eq_of_ne hj]
  have hv : ‖(Pi.single i (1:ℝ) : ι → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    by_cases hj : j=i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [show (fun t => F (Function.update z i t)) =
    (fun t => F (Function.update z i 0 + t • (Pi.single i (1:ℝ) : ι → ℝ))) by
      funext t; rw [hline t], hline x]
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact iteratedFDeriv_affine_line_le hF (Function.update z i 0) (Pi.single i 1) hv x n

/-- Dividing by the signed chosen frequency coefficient, rather than by
its absolute value, makes the normalized derivative positive even for
negative coordinates. -/
theorem smoothPatch_frequency_normalized_floor
    {R B lam d : ℝ} (hR : 0 < R) (hB : 1 ≤ B)
    (hlam : 2*B*R ≤ |lam|) (hd : |d| ≤ B) :
    1/2 ≤ 1 + (R/lam)*d ∧ |R/lam| ≤ 1 := by
  have hp : 0 < |lam| := lt_of_lt_of_le (by positivity) hlam
  have hhalf : |R/lam| * B ≤ 1/2 := by
    rw [abs_div, abs_of_pos hR]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [show R / |lam| * B * 2 = (2*B*R)/|lam| by ring]
    exact (div_le_one hp).mpr hlam
  have hterm : |(R/lam)*d| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans hhalf
  constructor
  · linarith [(abs_le.mp hterm).1]
  · have := mul_le_mul_of_nonneg_left hB (abs_nonneg (R/lam))
    linarith

/-- Nonstationary scalar Fourier slice. The slice of the original phase F
has uniform derivative jet budget; the affine frequency term contributes
only the chosen coefficient. A real signed coefficient lam may be negative.
An arbitrary additive constant from other frequency coordinates is retained. -/
theorem smoothPatch_frequency_slice_decay
    (A Q : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {a b R B lam c : ℝ} {F d : ℝ → ℝ} {f : ℝ → ℂ},
      0 < R → 1 ≤ B → 2*B*R ≤ |lam| →
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ d → ContDiff ℝ ∞ f →
      (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt F (d x) x) →
      (∀ x ∈ [[a,b]], |d x| ≤ B) →
      f =ᶠ[𝓝 a] (0 : ℝ → ℂ) → f =ᶠ[𝓝 b] (0 : ℝ → ℂ) →
      (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i f x‖ ≤ A i) →
      (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J → ‖iteratedDeriv i d x‖ ≤ Q i) →
      ‖∫ x in a..b, Complex.exp (Complex.I * ((R*F x + lam*x + c : ℝ) : ℂ)) * f x‖
         ≤ |b-a| * C * (1 / |lam|)^J := by
  obtain ⟨C,hC,hdec⟩ := rejectedAngularSlice_decay (by norm_num : (0:ℝ)<1/2)
    A Q hA hQ J
  refine ⟨C,hC,?_⟩
  intro a b R B lam c F d f hR hB hlam hF hd hf hFd hD ha hb hfa hdb
  have hlamne : lam ≠ 0 := by
    intro he; subst lam; simp at hlam
    have : 0 < 2*B*R := by positivity
    linarith
  let P (x : ℝ) := (R/lam)*F x + x + c/lam
  let q (x : ℝ) := 1 + (R/lam)*d x
  have hq : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_const.mul hd)
  have hP : Continuous P := ((continuous_const.mul hF.continuous).add continuous_id).add continuous_const
  have hPd (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) : HasDerivAt P (1*q x) x := by
    convert ((((hFd x hx).const_mul (R/lam)).add (hasDerivAt_id x)).add_const (c/lam)) using 1
    simp [q]; ring
  have hqpos (x : ℝ) (hx : x ∈ [[a,b]]) : 1/2 ≤ q x :=
    (smoothPatch_frequency_normalized_floor hR hB hlam (hD x hx)).1
  have hqjet (x : ℝ) (hx : x ∈ [[a,b]]) (i : ℕ) (hi : 0 < i) (hij : i ≤ J) :
      ‖iteratedFDeriv ℝ i q x‖ ≤ Q i * 1^i := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold q
    rw [iteratedDeriv_const_add hi,iteratedDeriv_const_mul
      (hd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),norm_mul,Real.norm_eq_abs (R/lam),one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (hdb x hx i hi hij) (abs_nonneg _)).trans
      (mul_le_of_le_one_left (hQ i) (smoothPatch_frequency_normalized_floor hR hB hlam (hD x hx)).2)
  have hv := hdec (a := a) (b := b) (r := lam) (τ := 1) (W := 1) hlamne zero_lt_one zero_le_one
    hP.continuousOn hq hf hPd hqpos ha hb (by simpa using hfa) hqjet
  have he (x : ℝ) : (((lam : ℂ)*Complex.I) * (P x : ℂ)) =
      Complex.I * ((R*F x + lam*x + c : ℝ) : ℂ) := by
    have he' : lam*P x = R*F x + lam*x + c := by dsimp [P]; field_simp; ring
    rw [mul_comm (lam : ℂ) Complex.I, mul_assoc,← Complex.ofReal_mul,he']
  simpa only [he,mul_one] using hv



/-- Direct slice specialization in terms of joint phase and amplitude
jets, for all transverse base points. The original joint Fourier form
is retained; smoothness and the derivative budget of the normalized
slice follow from the joint derivatives and the affine coordinate line. -/
theorem smoothPatch_frequency_joint_slice
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A Q : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (ξ : ι → ℝ) {R B : ℝ}, 0 < R → 1 ≤ B →
      2*B*R ≤ ‖ξ‖ →
      ∃ i, |ξ i| = ‖ξ‖ ∧ ∀ (z : ι → ℝ) {a b : ℝ}
      (F : (ι → ℝ) → ℝ) (f : (ι → ℝ) → ℂ),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ f →
      (∀ x ∈ [[a,b]], ‖fderiv ℝ F (Function.update z i x)‖ ≤ B) →
      (∀ x ∈ [[a,b]], ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ (j+1) F (Function.update z i x)‖ ≤ Q j) →
      (∀ x ∈ [[a,b]], ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j f (Function.update z i x)‖ ≤ A j) →
      (fun x => f (Function.update z i x)) =ᶠ[𝓝 a] (0 : ℝ → ℂ) →
      (fun x => f (Function.update z i x)) =ᶠ[𝓝 b] (0 : ℝ → ℂ) →
      ‖∫ x in a..b,
        Complex.exp (Complex.I * ((R*F (Function.update z i x) -
          ∑ j, ξ j*Function.update z i x j : ℝ) : ℂ)) * f (Function.update z i x)‖
        ≤ |b-a| * C * (1 / ‖ξ‖)^J := by
  obtain ⟨C,hC,hdec⟩ := smoothPatch_frequency_slice_decay A Q hA hQ J
  refine ⟨C,hC,?_⟩
  intro ξ R B hR hB hhigh
  obtain ⟨i,hi⟩ := smoothPatch_freq_max_coordinate ξ
  refine ⟨i,hi,?_⟩
  intro z a b F f hF hf hD hQF hAf ha hb
  let P := fun x => F (Function.update z i x)
  let g := fun x => f (Function.update z i x)
  let d := deriv P
  have hu : ContDiff ℝ ∞ (Function.update z i) := contDiff_update ∞ z i
  have hP : ContDiff ℝ ∞ P := hF.comp hu
  have hg : ContDiff ℝ ∞ g := hf.comp hu
  have hd : ContDiff ℝ ∞ d := by
    have h := hP.contDiff_fderiv_apply (m := ∞) (by simp)
    simpa only [← fderiv_deriv] using h.comp (contDiff_id.prodMk (contDiff_const (c := (1:ℝ))))
  have hPd (x : ℝ) (_ : x ∈ Ioo (min a b) (max a b)) : HasDerivAt P (d x) x :=
    ((hP.differentiable (by simp)).differentiableAt).hasDerivAt
  have hD' (x : ℝ) (hx : x ∈ [[a,b]]) : |d x| ≤ B := by
    change |deriv P x| ≤ B
    rw [(smoothPatch_frequency_slice_derivative hF z i x).deriv,← Real.norm_eq_abs]
    have hv : ‖(Pi.single i (1:ℝ) : ι → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro j; by_cases hj : j=i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    exact ((fderiv ℝ F (Function.update z i x)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa using hD x hx))
  have hQg (x : ℝ) (hx : x ∈ [[a,b]]) (j : ℕ) (hj : 0 < j) (hj' : j ≤ J) :
      ‖iteratedDeriv j d x‖ ≤ Q j := by
    rw [show d = deriv P from rfl, ← iteratedDeriv_succ']
    exact (smoothPatch_frequency_slice_jet hF z i x (j+1)).trans (hQF x hx j hj hj')
  have hAg (x : ℝ) (hx : x ∈ [[a,b]]) (j : ℕ) (hj : j ≤ J) :
      ‖iteratedDeriv j g x‖ ≤ A j :=
    (smoothPatch_frequency_slice_jet hf z i x j).trans (hAf x hx j hj)
  have hlam : 2*B*R ≤ |-ξ i| := by simpa only [abs_neg,hi] using hhigh
  have h := hdec (a := a) (b := b) (R := R) (B := B) (lam := -ξ i)
    (c := -(∑ j ∈ Finset.univ.erase i, ξ j*z j)) hR hB hlam hP hd hg hPd hD'
      ha hb hAg hQg
  have he (x : ℝ) : R*F (Function.update z i x) - ∑ j, ξ j*Function.update z i x j =
      R*P x + (-ξ i)*x + -(∑ j ∈ Finset.univ.erase i, ξ j*z j) := by
    rw [sub_eq_add_neg,smoothPatch_frequency_linear_split]
    dsimp [P]
    ring
  simpa only [he,abs_neg,hi,P,g] using h

/-- Actual sectionwise integral bound along the chosen largest Fourier
coordinate, in any product-box representation of the joint cutoff.
The constant from the other Fourier coordinates is allowed to vary with
the transverse point. -/
theorem smoothPatch_frequency_box_decay
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    (A Q : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (ξ : ι → ℝ) {a b R B : ℝ}, a ≤ b →
      0 < R → 1 ≤ B → 2*B*R ≤ ‖ξ‖ →
      ∃ i : ι, |ξ i| = ‖ξ‖ ∧
        ∀ (F d : X → ℝ → ℝ) (c : X → ℝ) (f : X → ℝ → ℂ),
        IntegrableOn (fun p : X × ℝ =>
          Complex.exp (Complex.I * ((R*F p.1 p.2 - ξ i*p.2 + c p.1 : ℝ) : ℂ))
            * f p.1 p.2) (s ×ˢ Ioc a b) (μ.prod volume) →
        (∀ᵐ z ∂(μ.restrict s), ContDiff ℝ ∞ (F z) ∧ ContDiff ℝ ∞ (d z) ∧
          ContDiff ℝ ∞ (f z) ∧
          (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (F z) (d z x) x) ∧
          (∀ x ∈ [[a,b]], |d z x| ≤ B) ∧ f z =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧
          f z =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
          (∀ x ∈ [[a,b]], ∀ j ≤ J, ‖iteratedDeriv j (f z) x‖ ≤ A j) ∧
          (∀ x ∈ [[a,b]], ∀ j, 0 < j → j ≤ J → ‖iteratedDeriv j (d z) x‖ ≤ Q j)) →
        ‖∫ p in s ×ˢ Ioc a b,
          Complex.exp (Complex.I * ((R*F p.1 p.2 - ξ i*p.2 + c p.1 : ℝ) : ℂ))
            * f p.1 p.2 ∂(μ.prod volume)‖ ≤ μ.real s * (|b-a| * C * (1 / ‖ξ‖)^J) := by
  obtain ⟨C,hC,hdec⟩ := smoothPatch_frequency_slice_decay A Q hA hQ J
  refine ⟨C,hC,?_⟩
  intro ξ a b R B hab hR hB hhigh
  obtain ⟨i,hi⟩ := smoothPatch_freq_max_coordinate ξ
  refine ⟨i,hi,?_⟩
  intro F d c f hint hall
  apply norm_setIntegral_prod_le_of_uniform_section_bound hs hint
  filter_upwards [hall] with z hz
  rcases hz with ⟨hF,hd,hf,hFd,hD,ha,hb,hfa,hdb⟩
  rw [← intervalIntegral.integral_of_le hab]
  have hlam : 2*B*R ≤ |-ξ i| := by simpa only [abs_neg,hi] using hhigh
  have hh := hdec (a := a) (b := b) (R := R) (B := B) (lam := -ξ i)
    (c := c z) hR hB hlam hF hd hf hFd hD ha hb hfa hdb
  simpa only [neg_mul, ← sub_eq_add_neg,abs_neg,hi] using hh

/-- A genuine finite positive measure Fourier integral is bounded by mass.
Only the unit-modulus phase enters this estimate. -/
theorem smoothPatch_Fourier_mass_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (φ : E → ℝ) :
    ‖∫ x, Complex.exp (Complex.I * (φ x : ℂ)) ∂μ‖ ≤ μ.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := (1:ℝ))
    (f := fun x => Complex.exp (Complex.I * (φ x : ℂ))) <|
    Filter.Eventually.of_forall (fun x => by simp only [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,le_rfl])
  simpa using h

/-- Integrate the polynomial pointwise estimate, paying only the bound on
the two finite-measure Fourier factors. The radial integration is actual
Haar integration, and m must exceed the joint coordinate dimension. -/
theorem smoothPatch_frequency_weighted_tail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (m : ℕ) (hm : Module.finrank ℝ E < m)
    (R A M N : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (K F G : E → ℂ)
    (hK : ∀ ξ, R < ‖ξ‖ → ‖K ξ‖ ≤ A/‖ξ‖^m)
    (hF : ∀ ξ, ‖F ξ‖ ≤ M) (hG : ∀ ξ, ‖G ξ‖ ≤ N) :
    (∫⁻ ξ in {ξ | R < ‖ξ‖}, ENNReal.ofReal ‖K ξ * F ξ * G ξ‖ ∂μ) ≤
      ENNReal.ofReal (A*M*N/R^m * (2*R)^Module.finrank ℝ E) *
      μ (Metric.ball 0 1) * (1 - ENNReal.ofReal
      ((2:ℝ)^Module.finrank ℝ E / 2^m))⁻¹ := by
  apply annular_inverse_power_tail μ m hm R (A*M*N) hR (by positivity)
  intro ξ hξ
  apply ENNReal.ofReal_le_ofReal
  simp only [norm_mul]
  calc
    _ ≤ (A / ‖ξ‖^m * M) * N := mul_le_mul
      (mul_le_mul (hK ξ hξ) (hF ξ) (norm_nonneg _) (by positivity))
      (hG ξ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Taking m = dimension + L integrates the joint Fourier tail with
the claimed inverse L-th power in the cutoff scale. The constant is
independent of R and finite for each positive integer L. -/
theorem smoothPatch_frequency_tail_power
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : ℕ) (hL : 0 < L)
    : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (R A M N : ℝ), 0 < R → 0 ≤ A → 0 ≤ M → 0 ≤ N →
      ∀ (K F G : E → ℂ),
      (∀ ξ, R < ‖ξ‖ → ‖K ξ‖ ≤ A/‖ξ‖^(Module.finrank ℝ E + L)) →
      (∀ ξ, ‖F ξ‖ ≤ M) → (∀ ξ, ‖G ξ‖ ≤ N) →
      (∫⁻ ξ in {ξ | R < ‖ξ‖}, ENNReal.ofReal ‖K ξ * F ξ * G ξ‖ ∂μ) ≤
        C * ENNReal.ofReal (A*M*N/R^L) := by
  let d := Module.finrank ℝ E
  let C := ENNReal.ofReal ((2:ℝ)^d) * μ (Metric.ball 0 1) *
    (1 - ENNReal.ofReal ((2:ℝ)^d / 2^(d+L)))⁻¹
  have hq : (2:ℝ)^d / 2^(d+L) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (show d < d+L by omega)
  refine ⟨C, ?_, ?_⟩
  · have hq' : ENNReal.ofReal ((2:ℝ)^d / 2^(d+L)) < 1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr hq
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_ball_lt_top (μ := μ))) (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq'))
  · intro R A M N hR hA hM hN K F G hK hF hG
    have h := smoothPatch_frequency_weighted_tail μ (d+L) (by omega) R A M N
      hR hA hM hN K F G hK hF hG
    apply h.trans_eq
    change ENNReal.ofReal (A*M*N/R^(d+L) * (2*R)^d) * μ (Metric.ball 0 1) *
      (1 - ENNReal.ofReal ((2:ℝ)^d/2^(d+L)))⁻¹ = _
    have he : A*M*N/R^(d+L) * (2*R)^d = 2^d*(A*M*N/R^L) := by
      rw [pow_add,mul_pow]
      field_simp <;> ring
    rw [he, ENNReal.ofReal_mul (by positivity)]
    dsimp [C]
    ac_rfl

end Falconer
