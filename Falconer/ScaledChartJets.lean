import Falconer.NormalizedCapJets
import Falconer.GnomonicJets
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Set
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace Falconer

variable {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem norm_scalarId_le (a : ℝ) :
    ‖a • ContinuousLinearMap.id ℝ V‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro z
  simp [norm_smul]

/-- Keep the scale of the outer jets by transferring a linear dilation
from the outer function to the intermediate chart space. -/
theorem norm_iteratedFDeriv_scaled_comp_le
    {f : V → W} {γ : E → V} (hf : ContDiff ℝ ∞ f) (hγ : ContDiff ℝ ∞ γ)
    {δ C M : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {n : ℕ} (x : E)
    (ho : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (γ x)‖ ≤ C * (δ⁻¹)^i)
    (hi : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i γ x‖ ≤ M^i) :
    ‖iteratedFDeriv ℝ n (f ∘ γ) x‖ ≤ n.factorial * C * (M * δ⁻¹)^n := by
  let L : V →L[ℝ] V := δ • ContinuousLinearMap.id ℝ V
  let J : V →L[ℝ] V := δ⁻¹ • ContinuousLinearMap.id ℝ V
  let F := f ∘ L
  let H := J ∘ γ
  have hδi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hL : ‖L‖ ≤ δ := by simpa [L, Real.norm_of_nonneg hδ.le] using
    (norm_scalarId_le (V := V) δ)
  have hJ : ‖J‖ ≤ δ⁻¹ := by simpa [J, Real.norm_of_nonneg hδi] using
    (norm_scalarId_le (V := V) δ⁻¹)
  have hLJ (z : V) : L (J z) = z := by
    change δ • (δ⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have hF : ContDiff ℝ ∞ F := hf.comp L.contDiff
  have hH : ContDiff ℝ ∞ H := J.contDiff.comp hγ
  have horder (i : ℕ) : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hC : 0 ≤ C := by
    have hh := ho 0 (Nat.zero_le n)
    rw [pow_zero, mul_one] at hh
    exact (norm_nonneg _).trans hh
  have hout (i : ℕ) (hin : i ≤ n) : ‖iteratedFDeriv ℝ i F (H x)‖ ≤ C := by
    change ‖iteratedFDeriv ℝ i (f ∘ L) (H x)‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hf (H x) (horder i)]
    change ‖(iteratedFDeriv ℝ i f (L (J (γ x)))).compContinuousLinearMap (fun _ => L)‖ ≤ _
    rw [hLJ]
    calc
      _ ≤ ‖iteratedFDeriv ℝ i f (γ x)‖ * ‖L‖^i := by
        simpa using (iteratedFDeriv ℝ i f (γ x)).norm_compContinuousLinearMap_le (fun _ => L)
      _ ≤ (C * (δ⁻¹)^i) * δ^i := by gcongr; exact ho i hin
      _ = C := by rw [mul_assoc, ←mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, mul_one]
  have hin' (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i H x‖ ≤ (M * δ⁻¹)^i := by
    change ‖iteratedFDeriv ℝ i (J ∘ γ) x‖ ≤ _
    rw [J.iteratedFDeriv_comp_left hγ.contDiffAt (horder i)]
    have hMi : 0 ≤ M^i := (norm_nonneg _).trans (hi i hi1 hin)
    have hpow : δ⁻¹ ≤ (δ⁻¹)^i :=
      le_self_pow₀ ((one_le_inv₀ hδ).mpr hδ₁) (by omega)
    calc
      _ ≤ ‖J‖ * ‖iteratedFDeriv ℝ i γ x‖ :=
        J.norm_compContinuousMultilinearMap_le _
      _ ≤ δ⁻¹ * M^i := mul_le_mul hJ (hi i hi1 hin) (norm_nonneg _) hδi
      _ ≤ (M * δ⁻¹)^i := by
        rw [mul_pow, mul_comm (M^i)]
        exact mul_le_mul_of_nonneg_right hpow hMi
  have he : F ∘ H = f ∘ γ := funext fun u => by
    change f (L (J (γ u))) = f (γ u)
    rw [hLJ]
  rw [← he]
  exact norm_iteratedFDeriv_comp_le hF hH (horder n) x hout hin'


private theorem jet_eq_of_eventuallyEq {f g : E → W} {x : E}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have hu : f =ᶠ[𝓝[univ] x] g := by simpa only [nhdsWithin_univ] using h
  simpa only [iteratedFDerivWithin_univ] using
    (hu.iteratedFDerivWithin (𝕜 := ℝ) n).self_of_nhdsWithin (mem_univ x)

open Metric MeasureTheory

/-- Sharp angular cutoff estimates after a smooth change of coordinates,
given an unscaled chart jet budget. The chart need only land in the covered
part of the sphere at the point being differentiated. -/
theorem normalizedAngularCap_comp_jet_bound {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (M : ℝ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset (sphere (0 : V) 1)) (δ : ℝ) (hδ : 0 < δ),
      δ ≤ 1 → (∀ c ∈ S, ∀ d ∈ S, c ≠ d → δ/2 < dist c d) →
      ∀ (c : sphere (0 : V) 1) (γ : E → V) (x : E),
        ContDiff ℝ ∞ γ →
        (∃ d ∈ S, dist (γ x) (d : V) ≤ δ/2) →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i γ x‖ ≤ M^i) →
        ‖iteratedFDeriv ℝ n
          (fun y => halfCapBump (c : V) hδ (γ y) / angularCapDenominator S hδ (γ y)) x‖ ≤
          (n.factorial : ℝ) * C * (M * δ⁻¹)^n := by
  choose A hA hAb using (fun j => normalizedAngularCap_iteratedFDeriv_bound μ j)
  obtain ⟨B,_,hB⟩ := angularCapDenominator_derivative_bound μ 0
  let C := ∑ j ∈ Finset.range (n+1), A j
  obtain ⟨g,hg,_,hge⟩ := exists_smooth_reciprocal_cutoff (M := max 1 B) (le_max_left _ _)
  refine ⟨C, Finset.sum_nonneg (fun j _ => hA j), fun S δ hδ hδ₁ hsep c γ x hγ hx hjet => ?_⟩
  let D := angularCapDenominator S hδ
  let b : V → ℝ := halfCapBump (c : V) hδ
  let f : V → ℝ := fun y => b y * g (D y)
  let q : V → ℝ := fun y => b y / D y
  have hD : ContDiff ℝ ∞ D := angularCapDenominator_contDiff S hδ
  have hl := angularCapDenominator_one_le S hδ hx
  have hu := hB S δ hδ hsep (γ x)
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_of_nonneg (zero_le_one.trans hl)] at hu
  have hmem : D (γ x) ∈ Icc 1 (max 1 B) := ⟨hl,hu.trans (le_max_right _ _)⟩
  have hf : ContDiff ℝ ∞ f := (halfCapBump (c : V) hδ).contDiff.mul (hg.comp hD)
  have he : q =ᶠ[𝓝 (γ x)] f := by
    filter_upwards [(hge _ hmem).comp_tendsto hD.continuous.continuousAt] with y hy
    change g (D y) = (D y)⁻¹ at hy
    change b y / D y = b y * g (D y)
    rw [div_eq_mul_inv, hy]
  have ho (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i f (γ x)‖ ≤ C * (δ⁻¹)^i := by
    rw [← jet_eq_of_eventuallyEq he i]
    have ha : A i ≤ C := Finset.single_le_sum (f := A) (fun j _ => hA j)
      (Finset.mem_range.mpr (by omega))
    exact (hAb i S δ hδ hsep c (γ x) hx).trans
      (mul_le_mul_of_nonneg_right ha (pow_nonneg (inv_nonneg.mpr hδ.le) _))
  have ht : q ∘ γ =ᶠ[𝓝 x] f ∘ γ := he.comp_tendsto hγ.continuous.continuousAt
  change ‖iteratedFDeriv ℝ n (q ∘ γ) x‖ ≤ _
  rw [jet_eq_of_eventuallyEq ht n]
  exact norm_iteratedFDeriv_scaled_comp_le hf hγ hδ hδ₁ x ho hjet


/-- Uniform scale-sharp cap derivatives on rotated gnomonic charts.
The constant does not depend on the rotation or angular scale. -/
theorem normalizedAngularCap_gnomonic_jet_bound {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ y, ⟪e,T y⟫_ℝ = 0)
    (R : ℝ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset (sphere (0 : V) 1)) (δ : ℝ) (hδ : 0 < δ),
      δ ≤ 1 →
      (∀ c ∈ S, ∀ d ∈ S, c ≠ d → δ/2 < dist c d) →
      (∀ x : sphere (0 : V) 1, ∃ d ∈ S, dist x d ≤ δ/2) →
      ∀ (c : sphere (0 : V) 1) (Q : V →ₗᵢ[ℝ] V) (y : E), ‖y‖ ≤ R →
        ‖iteratedFDeriv ℝ n
          (fun w => halfCapBump (c : V) hδ (Q (gnomonicChart e T w)) /
            angularCapDenominator S hδ (Q (gnomonicChart e T w))) y‖ ≤ C * (δ⁻¹)^n := by
  choose B hB hBb using (fun i => gnomonicChart_rotated_jet_bound e T R i)
  let M : ℝ := 1 + ∑ i ∈ Finset.range (n+1), B i
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ => hB i)]
  obtain ⟨C,hC,hCb⟩ := normalizedAngularCap_comp_jet_bound (E := E) μ M n
  refine ⟨(n.factorial : ℝ) * C * M^n, by positivity, ?_⟩
  intro S δ hδ hδ₁ hsep hcover c Q y hy
  let γ := Q ∘ gnomonicChart e T
  have hγ : ContDiff ℝ ∞ γ := Q.toContinuousLinearMap.contDiff.comp (gnomonicChart_contDiff e T)
  have hs : γ y ∈ sphere (0 : V) 1 := by
    simpa [mem_sphere, dist_zero_right,γ,Q.norm_map] using norm_gnomonicChart e T he horth y
  obtain ⟨d,hd,hd'⟩ := hcover ⟨γ y,hs⟩
  have hj (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i γ y‖ ≤ M^i := by
    have hbi : B i ≤ ∑ j ∈ Finset.range (n+1), B j :=
      Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_range.mpr (by omega))
    exact (hBb i Q y hy).trans ((show B i ≤ M by dsimp [M]; linarith).trans
      (le_self_pow₀ hM (by omega)))
  simpa only [γ, Function.comp_apply, mul_pow, mul_assoc] using
    hCb S δ hδ hδ₁ hsep c γ y hγ ⟨d,hd,hd'⟩ hj


/-- Restricting a smooth jet to an affine line with speed at most one
cannot increase its norm. -/
theorem iteratedFDeriv_affine_line_le {f : E → W} (hf : ContDiff ℝ ∞ f)
    (y v : E) (hv : ‖v‖ ≤ 1) (u : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z : ℝ => f (y + z • v)) u‖ ≤
      ‖iteratedFDeriv ℝ n f (y + u • v)‖ := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : E → W := fun w => f (y + w)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro z
    change ‖z • v‖ ≤ 1 * ‖z‖
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hv)
  change ‖iteratedFDeriv ℝ n (g ∘ L) u‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg u (WithTop.coe_le_coe.mpr le_top)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n g (L u)‖ * ‖L‖ ^ n := by
      simpa using (iteratedFDeriv ℝ n g (L u)).norm_compContinuousLinearMap_le (fun _ => L)
    _ ≤ ‖iteratedFDeriv ℝ n g (L u)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)
    _ = _ := by
      change ‖iteratedFDeriv ℝ n (fun z => f (y + z)) (L u)‖ = _
      rw [iteratedFDeriv_comp_add_left]
      rfl


/-- The complex scalar derivative estimate for integration along a single
angular coordinate with the transverse coordinate held fixed. -/
theorem normalizedAngularCap_gnomonic_line_iteratedDeriv_bound {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (horth : ∀ y, ⟪e,T y⟫_ℝ = 0)
    (R : ℝ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset (sphere (0 : V) 1)) (δ : ℝ) (hδ : 0 < δ),
      δ ≤ 1 → (∀ c ∈ S, ∀ d ∈ S, c ≠ d → δ/2 < dist c d) →
      (∀ x : sphere (0 : V) 1, ∃ d ∈ S, dist x d ≤ δ/2) →
      ∀ (c : sphere (0 : V) 1) (Q : V →ₗᵢ[ℝ] V) (z v : E) (u : ℝ),
        ‖v‖ ≤ 1 → ‖z + u • v‖ ≤ R →
        ‖iteratedDeriv n (fun w : ℝ => ((halfCapBump (c : V) hδ
          (Q (gnomonicChart e T (z + w • v))) /
          angularCapDenominator S hδ (Q (gnomonicChart e T (z + w • v))) : ℝ) : ℂ)) u‖ ≤
          C * (δ⁻¹)^n := by
  choose B hB hBb using (fun i => gnomonicChart_rotated_jet_bound e T R i)
  let M := 1 + ∑ i ∈ Finset.range (n+1), B i
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ => hB i)]
  obtain ⟨C,hC,hCb⟩ := normalizedAngularCap_comp_jet_bound (E := ℝ) μ M n
  refine ⟨(n.factorial : ℝ) * C * M^n, by positivity, ?_⟩
  intro S δ hδ hδ₁ hsep hcover c Q z v u hv hu
  let γ₀ := Q ∘ gnomonicChart e T
  let γ (w : ℝ) := γ₀ (z + w • v)
  have hγ₀ : ContDiff ℝ ∞ γ₀ := Q.toContinuousLinearMap.contDiff.comp (gnomonicChart_contDiff e T)
  have hγ : ContDiff ℝ ∞ γ := hγ₀.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hs : γ u ∈ sphere (0 : V) 1 := by
    simpa [mem_sphere, dist_zero_right,γ,γ₀,Q.norm_map] using norm_gnomonicChart e T he horth (z + u • v)
  obtain ⟨d,hd,hd'⟩ := hcover ⟨γ u,hs⟩
  have hj (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i γ u‖ ≤ M^i := by
    have hbi : B i ≤ ∑ j ∈ Finset.range (n+1), B j :=
      Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_range.mpr (by omega))
    exact (iteratedFDeriv_affine_line_le hγ₀ z v hv u i).trans
      ((hBb i Q (z+u•v) hu).trans ((show B i ≤ M by dsimp [M]; linarith).trans
        (le_self_pow₀ hM (by omega))))
  let q (w : ℝ) := halfCapBump (c : V) hδ (γ w) / angularCapDenominator S hδ (γ w)
  have hpos := angularCapDenominator_one_le S hδ (x := γ u) ⟨d,hd,hd'⟩
  have hq : ContDiffAt ℝ ∞ q u :=
    ((halfCapBump (c : V) hδ).contDiff.comp hγ).contDiffAt.div
      ((angularCapDenominator_contDiff S hδ).comp hγ).contDiffAt
      (zero_lt_one.trans_le hpos).ne'
  change ‖iteratedDeriv n (Complex.ofRealLI ∘ q) u‖ ≤ _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hq (WithTop.coe_le_coe.mpr le_top)]
  simpa only [q, mul_pow, mul_assoc] using
    hCb S δ hδ hδ₁ hsep c γ u hγ ⟨d,hd,hd'⟩ hj

end Falconer
