import Falconer.ActualAnchoredAngularSymbol
import Falconer.ActualDirectionMaskJets
import Falconer.DirectionMaskProduct

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E I K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq I] [DecidableEq K]

/-- The actual ambient extension of the finite-anchor lookup is
jointly measurable, not just its restriction to sphere points. -/
theorem anchoredAngularSymbol_measurable [Finite K]
    (F : FullAnchorTests (I×K) E) (n : ℕ) (s : Finset I)
    (w₀ : DirectionSphere E) (anchor : I→E→K) (m : E→ℂ) (hm : Measurable m)
    (hanchor : ∀ i∈s, ∀ k, MeasurableSet {x | anchor i x=k}) :
    Measurable (anchoredAngularSymbol F n s w₀ anchor m) := by
  have hlookup (i : I) (hi : i∈s) : Measurable (fun z : E×E => F.mask n (i,anchor i z.1) w₀ z.2) := by
    intro U hU
    have he : (fun z : E×E => F.mask n (i,anchor i z.1) w₀ z.2) ⁻¹' U =
        ⋃ k:K, (fun z:E×E => z.1) ⁻¹' {x | anchor i x=k} ∩
          (fun z:E×E => F.mask n (i,k) w₀ z.2) ⁻¹' U := by
      ext z
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
      constructor
      · intro h
        exact ⟨anchor i z.1,rfl,h⟩
      · rintro ⟨k,hk,h⟩
        simpa [hk] using h
    rw [he]
    exact MeasurableSet.iUnion (fun k =>
      ((hanchor i hi k).preimage measurable_fst).inter
        (((F.mask_smooth n (i,k) w₀).continuous.measurable.comp measurable_snd) hU))
  unfold anchoredAngularSymbol
  exact (hm.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_prod s hlookup))

/-- Actual anchored masks satisfy the original joint ambient
derivative budget. The number of factors affects only positive
derivative orders; the zeroth-order value remains at most one. -/
theorem anchoredAngularSymbol_uniform_jets [Nontrivial E]
    (d N : ℕ) [Fact (Module.finrank ℝ E=d+1)] :
    ∃ C≥(1:ℝ), ∀ (F : FullAnchorTests (I×K) E) (n : ℕ) (s : Finset I)
      (w₀ : DirectionSphere E) (anchor : I→E→K) (m : E→ℂ)
      (hm : ∀ x, ‖m x‖≤1) (W : ℝ), 1≤W →
      (∀ i∈s, ∀ k, F.radius (i,k)≤1/2 ∧ (F.radius (i,k))⁻¹≤W) →
      ∀ x (w : DirectionSphere E) j, j≤N →
      ‖iteratedFDeriv ℝ j (fun q => anchoredAngularSymbol F n s w₀ anchor m (x,q)) (w:E)‖≤
        ((max 1 (s.card:ℝ))*C*W)^j := by
  classical
  choose D hD H using fun j => fixedVolumeDirectionMask_uniform_jets (V:=E) d j
  let C := 1+∑ j∈Finset.range (N+1),D j
  have hC : 1≤C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (s:=Finset.range (N+1)) (fun j _ => hD j)]
  refine ⟨C,hC,?_⟩
  intro F n s w₀ anchor m hm W hW hr x w j hj
  let f := fun i => F.mask n (i,anchor i x) w₀
  let q := fun v:E => ∏ i∈s, f i v
  have hq : ContDiff ℝ ∞ q := contDiff_prod (fun i hi => F.mask_smooth n (i,anchor i x) w₀)
  have hvalue (i) (hi : i∈s) : ‖f i (w:E)‖≤1 := by
    have h := F.mask_bounds n (i,anchor i x) w₀ w
    exact by simpa [Real.norm_eq_abs,abs_of_nonneg h.1,f] using h.2
  have hjet (i) (hi : i∈s) (k) (hk : k≤j) (hkp : 0<k) :
      ‖iteratedFDeriv ℝ k (f i) (w:E)‖≤C*W^k := by
    have hDk : D k≤C := by
      have hs := Finset.single_le_sum (f:=D) (fun j _ => hD j) (Finset.mem_range.mpr (show k<N+1 by omega))
      dsimp [C]
      linarith
    exact (H k _ _ (F.radius_pos (i,anchor i x)) (hr i hi _).1 w₀ w).trans
      (mul_le_mul hDk (pow_le_pow_left₀ (inv_nonneg.mpr (F.radius_pos (i,anchor i x)).le) (hr i hi _).2 _)
        (pow_nonneg (inv_nonneg.mpr (F.radius_pos (i,anchor i x)).le) _) (zero_le_one.trans hC))
  have hqJ := maskProduct_polynomialCount s f (fun i _ => F.mask_smooth n (i,anchor i x) w₀)
    hC (by linarith : 0≤W) (w:E) j hvalue hjet
  have hqC : ContDiff ℝ ∞ (fun v => ((q v:ℝ):ℂ)) := Complex.ofRealCLM.contDiff.comp hq
  change ‖iteratedFDeriv ℝ j (fun v => m x • ((q v:ℝ):ℂ)) (w:E)‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hqC.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine (norm_smul_le (m x) (iteratedFDeriv ℝ j (fun v => ((q v:ℝ):ℂ)) (w:E))).trans ?_
  rw [show ‖iteratedFDeriv ℝ j (fun v => ((q v:ℝ):ℂ)) (w:E)‖ = ‖iteratedFDeriv ℝ j q (w:E)‖ from
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hq.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hm x)).trans (hqJ.trans ?_)
  exact pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_right _ _) _
end
end Falconer
