import Falconer.GnomonicMeasure
import Falconer.GnomonicAperture
import Falconer.RejectedAngularSlice
import Falconer.IntegratedEdgeKernel

/-! The selected angle alone is moved to a gnomonic box. The other angle
and the shell variable remain undifferentiated outer parameters. -/

namespace Falconer

open MeasureTheory Set Metric
open scoped Topology ContDiff Interval InnerProductSpace ComplexConjugate

/-- The chosen axis goes in the second coordinate of the box (the inner
integral). Swapping the axial representation introduces no volume factor. -/
theorem exists_volume_preserving_selected_axes
    {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : E) (T : X →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × X) ≃L[ℝ] E) (hL : ∀ t z, L (t,z) = t • e + T z) :
    ∃ S : (X × ℝ) ≃ᵐ E, Measure.map S ((volume : Measure X).prod volume) = volume ∧
      ∀ (y : X) (x : ℝ), S (y,x) = x • e + T y := by
  let S : (X × ℝ) ≃ᵐ E :=
    MeasurableEquiv.prodComm.trans L.toHomeomorph.toMeasurableEquiv
  refine ⟨S, ?_, fun y x => hL x y⟩
  change Measure.map (L ∘ (Prod.swap : X × ℝ → ℝ × X)) (volume.prod volume) = volume
  rw [← Measure.map_map L.continuous.measurable measurable_swap, Measure.prod_swap]
  exact map_volume_prod_axial e T he ho L hL

/-- At an orthogonal frame, both individual coordinates are bounded
by the total norm, and the squared norm is the sum of their squares. -/
theorem selected_axes_norm_squares
    {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (T : X →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (y : X) (x : ℝ) :
    ‖x • e + T y‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 ∧
      ‖y‖ ≤ ‖x • e + T y‖ ∧ |x| ≤ ‖x • e + T y‖ := by
  have h : ‖x • e + T y‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, ho, norm_smul, he, T.norm_map,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  refine ⟨h, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_⟩
  · rw [h]
    linarith [sq_nonneg x]
  · rw [h, sq_abs]
    linarith [sq_nonneg ‖y‖]

/-- A chordal cap of aperture η is inside the image of the selected
coordinate box with each radius 3η, including the endpoint margin. -/
theorem mem_selected_gnomonic_box_of_cap
    {X E V : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (S : (X × ℝ) ≃ᵐ E)
    (hs : ∀ p : X × ℝ, ‖p.1‖ ≤ ‖S p‖ ∧ |p.2| ≤ ‖S p‖)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (angle : sphere (0 : V) 1) (hw : ‖(angle : V) - e‖ ≤ η) :
    angle ∈ (gnomonicSphereChart e T he ho) ''
      (S '' (ball (0 : X) (3 * η) ×ˢ Ioc (-(3 * η)) (3 * η))) := by
  have hunit : ‖(angle : V)‖ = 1 := by simpa only [dist_zero_right] using mem_sphere.mp angle.property
  have hch : ‖(angle : V) - e‖^2 ≤ (1 / 2 : ℝ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hw.trans hη') _
  have hid : ‖(angle : V) - e‖^2 = 2 - 2 * ⟪e,(angle : V)⟫_ℝ := by
    rw [norm_sub_sq_real, hunit, he, real_inner_comm (angle : V) e]
    ring
  rw [hid] at hch
  have hpos : 0 < ⟪e,(angle : V)⟫_ℝ := by linarith
  have hrange : angle ∈ range (gnomonicSphereChart e T he ho) := by
    rw [range_gnomonicSphereChart e T he ho L hL]
    exact hpos
  obtain ⟨z, rfl⟩ := hrange
  have hz := norm_le_of_gnomonic_chord e T he ho z hη' hw
  obtain ⟨p, rfl⟩ := S.surjective z
  have hb : ‖S p‖ < 3 * η := hz.trans_lt (by linarith)
  refine ⟨S p, ⟨p, ⟨?_, ?_⟩, rfl⟩, rfl⟩
  · simpa only [mem_ball, dist_zero_right] using (hs p).1.trans_lt hb
  · have hlt := (hs p).2.trans_lt hb
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩

/-- Change the selected angular integration to a box using one gnomonic
density. The amplitude vanishes outside the image of the box. The product
coordinates come with their volume-preserving transport to the tangent space. -/
theorem integral_selected_gnomonic_box
    {X E V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (S : (X × ℝ) ≃ᵐ E) (μ : Measure X)
    (hvol : (μ.prod volume).map S = (volume : Measure E))
    {s : Set X} (hs : MeasurableSet s) (a b : ℝ)
    (f : sphere (0 : V) 1 → ℂ)
    (hzero : ∀ angle, angle ∉ (gnomonicSphereChart e T he horth) '' (S '' (s ×ˢ Ioc a b)) → f angle = 0) :
    (∫ angle, f angle ∂(volume : Measure V).toSphere) =
      ∫ z in s ×ˢ Ioc a b, ((Real.sqrt (1+‖S z‖^2))⁻¹ ^ Module.finrank ℝ V) •
        f (gnomonicSphereChart e T he horth (S z)) ∂μ.prod volume := by
  let A := S '' (s ×ˢ Ioc a b)
  have hA : MeasurableSet A := S.measurableEmbedding.measurableSet_image.mpr
    (hs.prod measurableSet_Ioc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_gnomonicSphereChart_image e T he horth L hL hA, ← hvol,
    S.measurableEmbedding.setIntegral_map, preimage_image_eq _ S.injective]

/-- With the other factors fixed, the pulled-back amplitude contains
one cap cutoff, the two local symbols, and exactly one chart density. -/
theorem integral_selected_phase_symbols_eq_box
    {X E V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    (S : (X × ℝ) ≃ᵐ E) (μ : Measure X)
    (hvol : (μ.prod volume).map S = (volume : Measure E))
    {s : Set X} (hs : MeasurableSet s) (a b r : ℝ)
    (P : sphere (0 : V) 1 → ℝ) (κ A B : sphere (0 : V) 1 → ℂ)
    (hzero : ∀ angle, angle ∉ (gnomonicSphereChart e T he horth) '' (S '' (s ×ˢ Ioc a b)) → κ angle = 0) :
    let γ := gnomonicSphereChart e T he horth
    (∫ angle, Complex.exp (((r : ℂ) * Complex.I) * (P angle : ℂ)) *
      (κ angle * A angle * conj (B angle)) ∂(volume : Measure V).toSphere) =
      ∫ z in s ×ˢ Ioc a b,
        Complex.exp (((r : ℂ) * Complex.I) * (P (γ (S z)) : ℂ)) *
        (κ (γ (S z)) * A (γ (S z)) * conj (B (γ (S z))) *
          ((((Real.sqrt (1+‖S z‖^2))⁻¹ ^ Module.finrank ℝ V) : ℝ) : ℂ)) ∂μ.prod volume := by
  dsimp only
  rw [integral_selected_gnomonic_box e T he horth L hL S μ hvol hs a b _
    (by intro angle hw; simp [hzero angle hw])]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.real_smul]
  ring

/-- Integrate the selected-angle bound over the shell and other-angle
parameters without differentiating their factor. The lower frequency
can be taken as the shell's left endpoint, as small as one quarter of
the dyadic scale. -/
theorem norm_integrated_selected_angular_box_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (ρ : Measure Z) [IsFiniteMeasure ρ]
    {s : Set X} (hs : μ s < ⊤) {c : ℝ} (hc : 0 < c)
    (A Q : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hQ : ∀ n, 0 ≤ Q n) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b rmin τ W M : ℝ},
      a ≤ b → 0 < rmin → 0 < τ → 0 ≤ W → 0 ≤ M →
      ∀ (r : Z → ℝ) (outside : Z → ℂ) (P q : Z → X → ℝ → ℝ)
        (f : Z → X → ℝ → ℂ) (K : Z → ℂ),
        (∀ᵐ z ∂ρ, ‖outside z‖ ≤ M) →
        (∀ᵐ z ∂ρ, outside z ≠ 0 →
          rmin ≤ r z ∧
          K z = (∫ p in s ×ˢ Ioc a b,
            Complex.exp (((r z : ℂ) * Complex.I) * (P z p.1 p.2 : ℂ)) * f z p.1 p.2 ∂μ.prod volume) ∧
          IntegrableOn
            (fun p : X × ℝ => Complex.exp (((r z : ℂ) * Complex.I) * (P z p.1 p.2 : ℂ)) * f z p.1 p.2)
            (s ×ˢ Ioc a b) (μ.prod volume) ∧
          (∀ᵐ y ∂μ.restrict s,
            ContinuousOn (P z y) [[a,b]] ∧ ContDiff ℝ ∞ (q z y) ∧ ContDiff ℝ ∞ (f z y) ∧
            (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (P z y) (τ * q z y x) x) ∧
            (∀ x ∈ [[a,b]], c ≤ q z y x) ∧
            f z y =ᶠ[𝓝 a] (0 : ℝ → ℂ) ∧ f z y =ᶠ[𝓝 b] (0 : ℝ → ℂ) ∧
            (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i (f z y) x‖ ≤ A i * W ^ i) ∧
            (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J →
              ‖iteratedFDeriv ℝ i (q z y) x‖ ≤ Q i * W ^ i))) →
      ‖∫ z, outside z * K z ∂ρ‖ ≤
        (M * (μ.real s * (|b-a| * C * (W / (rmin * τ)) ^ J))) * ρ.real univ := by
  obtain ⟨C, hC, hbox⟩ := rejectedAngularBox_decay μ hs hc A Q hA hQ J
  refine ⟨C, hC, ?_⟩
  intro a b rmin τ W M hab hmin hτ hW hM r outside P q f K hout hall
  refine norm_weighted_slice_integral_le ρ outside K M _ hM (by positivity) hout ?_
  filter_upwards [hall] with z hz ho
  obtain ⟨hr, hEq, hi, hjet⟩ := hz ho
  have hrpos : 0 < r z := hmin.trans_le hr
  rw [hEq]
  refine (hbox hab hrpos.ne' hτ hW (P z) (q z) (f z) hi hjet).trans ?_
  rw [abs_of_pos hrpos]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) hC)
  apply pow_le_pow_left₀ (div_nonneg hW (mul_nonneg hrpos.le hτ.le))
  exact div_le_div_of_nonneg_left hW (mul_pos hmin hτ)
    (mul_le_mul_of_nonneg_right hr hτ.le)

/-- Either angle can be made the inner variable; no change of the
phase sign is involved when swapping integration order. -/
theorem integral_selected_angle_swap
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (f : A → B → ℂ)
    (hi : Integrable (fun q : A × B => f q.1 q.2) (μ.prod ν)) :
    (∫ α, ∫ β, f α β ∂ν ∂μ) = ∫ β, ∫ α, f α β ∂μ ∂ν :=
  integral_integral_swap hi

/-- The undifferentiated factors can be extracted only after selecting
the inner angle by Fubini. All outer variables may be grouped into Z. -/
theorem integral_selected_angle_factor
    {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (ρ : Measure Z) (ν : Measure Ω) [SFinite ρ] [SFinite ν]
    (outside : Z → ℂ) (f : Z → Ω → ℂ)
    (hi : Integrable (fun p : Z × Ω => outside p.1 * f p.1 p.2) (ρ.prod ν)) :
    (∫ p : Z × Ω, outside p.1 * f p.1 p.2 ∂ρ.prod ν) =
      ∫ z, outside z * (∫ angle, f z angle ∂ν) ∂ρ := by
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul]

/-- At the left endpoint of the radial shell the frequency remains at
least one quarter of the dyadic frequency. -/
theorem selected_shell_frequency_ge (v : ℕ) {s : ℝ} (hs : 1 / 4 ≤ s) :
    (2 : ℝ) ^ v / 4 ≤ (2 : ℝ) ^ v * s := by
  rw [show (2 : ℝ) ^ v / 4 = (2 : ℝ) ^ v * (1 / 4) by ring]
  exact
    mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) v)

end Falconer
