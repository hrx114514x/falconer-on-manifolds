import Falconer.ParametricFourier
import Falconer.MorseFourierBudget

/-! Uniform angular jets of the normalized spatial Fourier coefficient.
Only the smooth spatial coefficient is transformed; the endpoint masks
remain outside the differentiation argument. -/

open Set MeasureTheory
open scoped ContDiff FourierTransform BigOperators SchwartzMap

namespace Falconer

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Partial angular jets of a globally smooth compact spatial family are
actual smooth compactly supported functions of the spatial variable. -/
theorem angularJet_spatial_smooth_compact {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) (n : ℕ) (p : P) (m : Fin n → P) :
    ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ n (fun q => f q x) p m) ∧
    tsupport (fun x => iteratedFDeriv ℝ n (fun q => f q x) p m) ⊆ K := by
  let L := ContinuousLinearMap.inl ℝ P V
  have heq (x : V) : iteratedFDeriv ℝ n (fun q => f q x) p m =
      iteratedFDeriv ℝ n (Function.uncurry f) (p,x) (fun i => L (m i)) := by
    let G (z : P × V) := Function.uncurry f ((0,x) + z)
    have hG : ContDiff ℝ n G := (hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_const.add contDiff_id : ContDiff ℝ n (fun z : P × V => (0,x) + z))
    have h : (fun q => f q x) = G ∘ L := by funext q; simp [G, L, Function.comp_def]
    rw [h, L.iteratedFDeriv_comp_right hG p le_rfl]
    change (iteratedFDeriv ℝ n ((Function.uncurry f) ∘ (fun z : P × V => (0,x) + z))
      (L p)).compContinuousLinearMap (fun _ => L) m = _
    dsimp only [Function.comp_def]
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    have hJ : ContDiff ℝ ∞ (iteratedFDeriv ℝ n (Function.uncurry f)) :=
      hf.iteratedFDeriv_right (by exact_mod_cast (show (⊤ : ℕ∞) + n ≤ ⊤ from le_top))
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => P × V) ℂ
      (fun i => L (m i))).contDiff.comp (hJ.comp (contDiff_const.prodMk contDiff_id))
  · classical
    apply closure_minimal _ hK.isClosed
    intro x hx
    refine Classical.byContradiction fun hxK => ?_
    apply hx
    change iteratedFDeriv ℝ n (fun q => f q x) p m = 0
    have he : (fun q => f q x) = fun _ => 0 := funext fun q => hs q x hxK
    rw [he]
    cases n with
    | zero => exact iteratedFDeriv_zero_apply m
    | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; rfl

/-- The normalized Fourier angular jet is bounded by genuine finite spatial
L¹ jet budgets, with no assumption of Fourier decay and no separately
supplied Schwartz representative. -/
theorem actualSpatialFourier_angularJet_le {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0)
    (n : ℕ) (p : P) (m : Fin n → P) (ξ : V) :
    let l := Module.finrank ℝ V + 1
    let g := fun x => iteratedFDeriv ℝ n (fun q => f q x) p m
    ‖iteratedFDeriv ℝ n (fun q => separatedCoefficient (f q) ξ) p m‖ ≤
      2 ^ l * ((∫ x : V, ‖g x‖) +
        2 ^ l * ∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j g x‖) := by
  dsimp only
  let g := fun x => iteratedFDeriv ℝ n (fun q => f q x) p m
  obtain ⟨hg, hgs⟩ := angularJet_spatial_smooth_compact hK hf hs n p m
  have hgc : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure hgs
  rw [iteratedFDeriv_separatedCoefficient_apply hK n (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hs]
  exact norm_separatedCoefficient_compact_le g hg hgc ξ

/-- A compact local spatial budget gives the explicit normalized angular
jet bound with no frequency dependence and no loss from spatial derivatives
when the geometric coefficient has scale only in the angular variable. -/
theorem actualSpatialFourier_angularJet_scaled_le {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0)
    (n : ℕ) (p : P) (m : Fin n → P) (ξ : V) {A W : ℝ}
    (hJ : ∀ j ≤ Module.finrank ℝ V + 1, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun z => iteratedFDeriv ℝ n (fun q => f q z) p m) x‖ ≤ A * W ^ n) :
    let l := Module.finrank ℝ V + 1
    ‖iteratedFDeriv ℝ n (fun q => separatedCoefficient (f q) ξ) p m‖ ≤
      (2 ^ l * (1 + 2 ^ l * (l + 1 : ℝ)) * volume.real K) * A * W ^ n := by
  dsimp only
  let l := Module.finrank ℝ V + 1
  let g := fun x => iteratedFDeriv ℝ n (fun q => f q x) p m
  have hgs : tsupport g ⊆ K := (angularJet_spatial_smooth_compact hK hf hs n p m).2
  have hi (j : ℕ) (hj : j ≤ l) :
      (∫ x : V, ‖iteratedFDeriv ℝ j g x‖) ≤ A * W ^ n * volume.real K :=
    integral_norm_deriv_le_compact_budget j hK hgs (hJ j hj)
  have hi0 : (∫ x : V, ‖g x‖) ≤ A * W ^ n * volume.real K := by
    simpa only [norm_iteratedFDeriv_zero] using hi 0 (Nat.zero_le _)
  have his : (∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j g x‖) ≤
      (l + 1 : ℝ) * (A * W ^ n * volume.real K) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (l + 1), A * W ^ n * volume.real K :=
        Finset.sum_le_sum fun j hj => hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by simp
  refine (actualSpatialFourier_angularJet_le hK hf hs n p m ξ).trans ?_
  change 2 ^ l * ((∫ x : V, ‖g x‖) + 2 ^ l *
    ∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j g x‖) ≤ _
  calc
    _ ≤ 2 ^ l * (A * W ^ n * volume.real K +
      2 ^ l * ((l + 1 : ℝ) * (A * W ^ n * volume.real K))) :=
      mul_le_mul_of_nonneg_left (add_le_add hi0
        (mul_le_mul_of_nonneg_left his (by positivity))) (by positivity)
    _ = _ := by change _ = (2 ^ l * (1 + 2 ^ l * (l + 1 : ℝ)) * volume.real K) * A * W ^ n; ring

/-- The directional estimates yield the full angular Fréchet derivative
operator norm when the mixed spatial budget has the usual multilinear
dependence on the angular directions. -/
theorem actualSpatialFourier_angularOpNorm_le {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0)
    (n : ℕ) (p : P) (ξ : V) {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hJ : ∀ (m : Fin n → P) j, j ≤ Module.finrank ℝ V + 1 → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun z => iteratedFDeriv ℝ n (fun q => f q z) p m) x‖ ≤
        (A * ∏ i, ‖m i‖) * W ^ n) :
    let l := Module.finrank ℝ V + 1
    ‖iteratedFDeriv ℝ n (fun q => separatedCoefficient (f q) ξ) p‖ ≤
      (2 ^ l * (1 + 2 ^ l * (l + 1 : ℝ)) * volume.real K) * A * W ^ n := by
  dsimp only
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  refine (actualSpatialFourier_angularJet_scaled_le hK hf hs n p m ξ (hJ m)).trans ?_
  dsimp only
  exact le_of_eq (by ring)

/-- The actual normalized multiplier is smooth in its angular parameter;
the exact inversion has only separated characters in the two spatial
arguments. The same positive finite radial measure is used at every order. -/
theorem actualSpatialFourier_normalized_family {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) :
    (∀ ξ, ContDiff ℝ ∞ (fun q => separatedCoefficient (f q) ξ)) ∧
    (∀ (p : P) (x y : V), f p (x+y) =
      ∫ ξ, separatedCoefficient (f p) ξ * (endpointChar ξ x * endpointChar ξ y)
        ∂(separationMeasure : Measure V)) := by
  refine ⟨?_, ?_⟩
  · intro ξ
    apply contDiff_infty.mpr
    intro n
    have h : (fun q => separatedCoefficient (f q) ξ) =
        fun q => (separationWeight ξ : ℂ)⁻¹ • (𝓕 (f q)) ξ := by
      funext q
      simp [separatedCoefficient, div_eq_mul_inv, mul_comm]
    rw [h]
    exact (contDiff_fourier_compact_family hK n (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hs ξ).const_smul _
  · intro p x y
    have hsup : tsupport (f p) ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro z hz
      exact Classical.byContradiction fun hzK => hz (hs p z hzK)
    exact compact_separated_weighted_inversion (f p)
      (hf.comp (contDiff_const.prodMk contDiff_id))
      (hK.of_isClosed_subset isClosed_closure hsup) x y

end Falconer
