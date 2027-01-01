import Falconer.ActualRejectedFrameCompact
import Falconer.ActualGraphCapAmplitude

open Set Metric Filter
open scoped ContDiff InnerProductSpace ComplexConjugate Topology BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform ambient chain rule budget for all actual frame choices. The
true gnomonic chart is a smooth function of the compact unit-pole and
orthogonal-frame parameters, and the t derivative varies only z. -/
theorem actualGraph_uniform_frame_symbol_jets {R : ℝ} (hR : 0  ≤  R) (n : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ q:E, ‖q‖=1 → ∀ T:V→ₗᵢ[ℝ] E, (∀ v, ⟪q,T v⟫_ℝ=0) →
    ∀ (f:E→ℂ), ContDiff ℝ ∞ f →
      ∀ {W C : ℝ}, 1  ≤  W →
      ∀ (y u : V) (t : ℝ), ‖u‖ ≤ 1 → ‖y+t • u‖ ≤ R →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i f (gnomonicChart q T (y+t • u))‖ ≤ C*W^i) →
      ‖iteratedDeriv n (fun v => f (gnomonicChart q T (y+v • u))) t‖ ≤ M*C*W^n := by
  classical
  let K := (actualGraphFrameSet : Set (ActualGraphFrame E V)) ×ˢ closedBall (0:V) R
  have hK : IsCompact K := actualGraphFrameSet_compact.prod (isCompact_closedBall _ _)
  let g := actualGraphFrameChart (E:=E) (V:=V)
  have hg : ContDiff ℝ ∞ g := actualGraphFrameChart_contDiff
  have hbound (i : ℕ) : ∃ D ≥ (0:ℝ), ∀ p∈K, ‖iteratedFDeriv ℝ i g p‖ ≤ D := by
    have hcont : Continuous (fun p : ActualGraphFrame E V × V => iteratedFDeriv ℝ i g p) :=
      hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
    let H (p : ActualGraphFrame E V × V) : ℝ := ‖iteratedFDeriv ℝ i g p‖
    have hH : Continuous H := by
      unfold H
      exact Continuous.norm (f := iteratedFDeriv ℝ i g) hcont
    obtain ⟨D,hD⟩ := hK.bddAbove_image (f:=H) hH.continuousOn
    exact ⟨max 0 D,le_max_left _ _,fun p hp => (hD (mem_image_of_mem H hp)).trans (le_max_right _ _)⟩
  choose D hD HD using hbound
  let m : ℝ := 1+∑ i∈Finset.range (n+1),D i
  have hm : 1 ≤ m := by dsimp [m]; linarith [Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _=>hD i)]
  refine ⟨n.factorial*m^n,by positivity,?_⟩
  intro q hq T hT f hf W C hW y u t hu ht hfj
  let p : ActualGraphFrame E V × V := ((q,T.toContinuousLinearMap),y)
  let v : ActualGraphFrame E V × V := ((0,0),u)
  let G := fun t : ℝ => g (p+t • v)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hG_eq : G = fun t => gnomonicChart q T (y+t • u) := by
    funext t; simp [G,p,v,g,actualGraphFrameChart_eq]
  have hv : ‖v‖ ≤ 1 := by simpa [v,Prod.norm_def,max_eq_right (norm_nonneg _)] using hu
  have hp : p+t • v∈K := by
    exact ⟨by simpa [p,v] using actualGraphFrame_mem q hq T hT,
      by simpa [p,v,mem_closedBall,dist_zero_right] using ht⟩
  have hi (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i G t‖ ≤ m^i := by
    have hDi : D i ≤ ∑ j∈Finset.range (n+1),D j :=
      Finset.single_le_sum (f:=D) (fun j _=>hD j) (Finset.mem_range.mpr (by omega))
    exact (iteratedFDeriv_affine_line_le hg p v hv t i).trans
      ((HD i _ hp).trans ((show D i ≤ m by dsimp [m]; linarith).trans
        (le_self_pow₀ hm (by omega))))
  have h := remote_scaled_comp_jet hG hf hW t n
    (by simpa only [hG_eq] using hfj) hi
  simpa only [hG_eq,Function.comp_apply,mul_right_comm (n.factorial:ℝ) C (m^n)] using h

/-- Uniform derivative budget for the genuine gnomonic density and
actual cap-plus-two-endpoint amplitude, across all frames. -/
theorem actualGraph_uniform_cap_amplitude_jets {R : ℝ} (hR : 0 ≤ R) (d : ℕ) :
    ∃ C : ℕ→ℝ, (∀ i,0 ≤ C i) ∧
      ∀ q:E, ‖q‖=1 → ∀ T:V→ₗᵢ[ℝ] E, (∀ v, ⟪q,T v⟫_ℝ=0) →
      ∀ (β a b : E→ℂ), ContDiff ℝ ∞ β → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ∀ {W : ℝ}, 1 ≤ W → ∀ (y u : V) (t : ℝ), ‖u‖ ≤ 1 → ‖y+t • u‖ ≤ R →
      ∀ j : ℕ,
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i β (gnomonicChart q T (y+t • u))‖ ≤ W^i) →
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i a (gnomonicChart q T (y+t • u))‖ ≤ W^i) →
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i b (gnomonicChart q T (y+t • u))‖ ≤ W^i) →
      ‖iteratedDeriv j (fun t =>
        β (gnomonicChart q T (y+t • u))*a (gnomonicChart q T (y+t • u))*
        conj (b (gnomonicChart q T (y+t • u)))*graphCapDensity d (y+t • u)) t‖ ≤ C j*W^j := by
  choose M hM HM using fun i => actualGraph_uniform_frame_symbol_jets (E:=E) (V:=V) hR i
  obtain ⟨D,hD,HD⟩ := graphCapDensity_uniform_axis_jets (V:=V) d hR
  refine ⟨angularJetMul (angularJetMul (angularJetMul M M) M) D,
    angularJetMul_nonneg (angularJetMul_nonneg (angularJetMul_nonneg hM hM) hM) hD,?_⟩
  intro q hq T hT β a b hβ ha hb W hW y u t hu ht j hβJ haJ hbJ
  let G := fun t : ℝ => gnomonicChart q T (y+t • u)
  have hline : ContDiff ℝ ∞ (fun t : ℝ => y+t • u) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hG := (gnomonicChart_contDiff q T).comp hline
  apply norm_iteratedDeriv_selected_cap_amplitude_le
    (hβ.comp hG) (ha.comp hG) (hb.comp hG) ((contDiff_graphCapDensity d).comp hline)
    hM hM hM (zero_le_one.trans hW) t j
  · intro i hi
    simpa [G] using HM i q hq T hT β hβ (C := 1) hW y u t hu ht
      (fun k hk => by simpa only [one_mul] using hβJ k (hk.trans hi))
  · intro i hi
    simpa [G] using HM i q hq T hT a ha (C := 1) hW y u t hu ht
      (fun k hk => by simpa only [one_mul] using haJ k (hk.trans hi))
  · intro i hi
    simpa [G] using HM i q hq T hT b hb (C := 1) hW y u t hu ht
      (fun k hk => by simpa only [one_mul] using hbJ k (hk.trans hi))
  · intro i hi
    exact (HD y u hu t ht i).trans (le_mul_of_one_le_right (hD i) (one_le_pow₀ hW))

end
end Falconer
