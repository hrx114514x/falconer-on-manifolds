import Falconer.ActualShellPairWord
import Falconer.ActualNearAmbientJets
import Falconer.AngularFootprintBounds
import Falconer.ActualShellCellKernel

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [HasContDiffBump V]

private theorem shell_iteratedFDeriv_eventuallyEq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : E→W} {x : E} (he : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have hu : f =ᶠ[𝓝[univ] x] g := by simpa only [nhdsWithin_univ] using he
  simpa only [iteratedFDerivWithin_univ] using
    (hu.iteratedFDerivWithin (𝕜 := ℝ) n).self_of_nhdsWithin (mem_univ x)

/-- Every derivative of a gnomonic chart is uniformly bounded on
the whole coordinate space, even though the chart is noncompact.
Normalize the affine numerator by a fixed scale at the evaluation
point; that scale is at most one. -/
theorem gnomonicChart_global_jet_bound (n : ℕ) :
    ∃ C≥(0:ℝ), ∀ (e : V) (T : E→ₗᵢ[ℝ] V),
      ‖e‖=1 → (∀ y, ⟪e,T y⟫_ℝ=0) →
      ∀ y, ‖iteratedFDeriv ℝ n (gnomonicChart e T) y‖≤C := by
  let K : Set V := {x | (1/2:ℝ) ≤ ‖x‖} ∩ closedBall 0 2
  let U : Set V := {0}ᶜ
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hKU : K⊆U := by
    intro x hx
    change x≠0
    intro h
    have hh := hx.1
    norm_num [h] at hh
  obtain ⟨η,hη,hηc,hηs,hη1⟩ := actualShell_compact_plateau hK hU hKU
  let f : V→V := fun x => η x • radialNormalize x
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x∈U
    · have hn : x≠0 := hx
      have hnorm : ContDiffAt ℝ ∞ (fun z : V => ‖z‖) x := contDiffAt_id.norm ℝ hn
      exact hη.contDiffAt.smul ((hnorm.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id)
    · have hxs : x∉tsupport η := fun h => hx (hηs h)
      have he : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxs] with z hz
        have hz' : η z=0 := by
          by_contra hn
          exact hz (subset_closure hn)
        simp [f,hz']
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hc : Continuous (fun x : V => ‖iteratedFDeriv ℝ n f x‖) :=
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:V) 1).bddAbove_image hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro e T he ho y
  have hn : ‖e+T y‖^2=1+‖y‖^2 := by rw [norm_add_sq_real,he,ho,T.norm_map]; ring
  have hq : 1≤‖e+T y‖ := by nlinarith [norm_nonneg (e+T y),sq_nonneg ‖y‖]
  let r := ‖e+T y‖⁻¹
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans_le hq)
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hq
  let L : E→L[ℝ] V := r • T.toContinuousLinearMap
  let z (x : E) := r • e + L x
  have hz (x : E) : z x = r • (e+T x) := by simp [z,L,smul_add]
  have hzy : ‖z y‖=1 := by
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fun h => by norm_num [h] at hq))
  have hzn : ∀ᶠ x in 𝓝 y, z x∈K := by
    have hzc : Continuous (fun x => ‖z x‖) := (continuous_const.add L.continuous).norm
    have hnear : ∀ᶠ x in 𝓝 y, ‖z x‖∈Ioo (1/2:ℝ) 2 :=
      hzc.continuousAt (Ioo_mem_nhds (by rw [hzy]; norm_num) (by rw [hzy]; norm_num))
    filter_upwards [hnear] with x hx
    exact ⟨hx.1.le,by simpa [mem_closedBall,dist_zero_right] using hx.2.le⟩
  have heq : gnomonicChart e T =ᶠ[𝓝 y] fun x => f (z x) := by
    filter_upwards [hzn] with x hx
    rw [show f (z x) = radialNormalize (z x) by simp [f,hη1 _ hx],hz,radialNormalize_pos_smul_eq hr]
    have hh : ‖e+T x‖=Real.sqrt (1+‖x‖^2) := by
      rw [← show ‖e+T x‖^2=1+‖x‖^2 by rw [norm_add_sq_real,he,ho,T.norm_map]; ring,Real.sqrt_sq (norm_nonneg _)]
    simp [gnomonicChart,radialNormalize,hh]
  rw [shell_iteratedFDeriv_eventuallyEq heq n]
  let g := fun w : V => f (r • e+w)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ n (g ∘ L) y‖≤ max C 0
  rw [L.iteratedFDeriv_comp_right hg y (WithTop.coe_le_coe.mpr le_top)]
  have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro x
    rw [show L x=r • T x by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hr,T.norm_map,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hr₁)
  have H : ‖(iteratedFDeriv ℝ n g (L y)).compContinuousLinearMap (fun _ => L)‖ ≤ ‖iteratedFDeriv ℝ n g (L y)‖*‖L‖^n := by
    simpa using (iteratedFDeriv ℝ n g (L y)).norm_compContinuousLinearMap_le (fun _ => L)
  refine H.trans ?_
  have heq' : ‖iteratedFDeriv ℝ n g (L y)‖=‖iteratedFDeriv ℝ n f (z y)‖ := by
    change ‖iteratedFDeriv ℝ n (fun w => f (r • e+w)) (L y)‖=_
    rw [iteratedFDeriv_comp_add_left]
  rw [heq']
  refine (mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ n f (z y))) (pow_le_one₀ (norm_nonneg L) hL)).trans ?_
  exact (hC (mem_image_of_mem _ (by simpa [mem_sphere,dist_zero_right] using hzy))).trans (le_max_left _ _)

/-- The actual angular masks retain the same derivative scale after
pullback to every gnomonic frame, globally and uniformly in its
orientation and its spatial fibre. -/
theorem shellCell_global_ambient_mask_jets (N : ℕ) :
    ∃ C≥(0:ℝ), ∀ (e : V) (T : E→ₗᵢ[ℝ] V), ‖e‖=1 →
      (∀ y, ⟪e,T y⟫_ℝ=0) →
      ∀ (a : V→ℂ), ContDiff ℝ ∞ a →
      ∀ {W B : ℝ}, 1≤W → 0≤B →
      (∀ w : V, ‖w‖=1 → ∀ j≤N, ‖iteratedFDeriv ℝ j a w‖≤B*W^j) →
      ∀ y : E, ∀ j≤N,
        ‖iteratedFDeriv ℝ j (fun v => a (gnomonicChart e T v)) y‖≤C*B*W^j := by
  classical
  choose A hA hAb using (fun i => gnomonicChart_global_jet_bound (E:=E) (V:=V) i)
  let M : ℝ := 1+∑ i∈Finset.range (N+1), A i
  have hM : 1≤M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s:=Finset.range (N+1)) (fun i _ => hA i)]
  let C := ∑ i∈Finset.range (N+1), (i.factorial:ℝ)*M^i
  refine ⟨C,Finset.sum_nonneg (fun i _ => by positivity),?_⟩
  intro e T he ho a ha W B hW hB hj y j hjN
  let γ := gnomonicChart e T
  have hγ := gnomonicChart_contDiff e T
  have hw := norm_gnomonicChart e T he ho y
  have hW' : 0<W := zero_lt_one.trans_le hW
  have hh := norm_iteratedFDeriv_scaled_comp_le ha hγ (δ:=W⁻¹) (inv_pos.mpr hW')
    ((inv_le_one₀ hW').mpr hW) y (n:=j)
    (by simpa only [inv_inv] using fun i hi => hj _ hw i (hi.trans hjN))
    (M:=M) (by
      intro i hi hin
      have hAi : A i≤∑ k∈Finset.range (N+1), A k :=
        Finset.single_le_sum (f:=A) (fun k _ => hA k) (Finset.mem_range.mpr (by omega))
      exact (hAb i e T he ho y).trans ((show A i≤M by dsimp [M]; linarith).trans
        (le_self_pow₀ hM (by omega))))
  rw [inv_inv,mul_pow] at hh
  have hjC : (j.factorial:ℝ)*M^j≤C :=
    Finset.single_le_sum (f:=fun i => (i.factorial:ℝ)*M^i) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  change ‖iteratedFDeriv ℝ j (a ∘ γ) y‖≤_
  calc
    _ ≤ (j.factorial:ℝ)*B*(M^j*W^j) := hh
    _ = ((j.factorial:ℝ)*M^j)*B*W^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjC hB) (by positivity)

end
end Falconer
