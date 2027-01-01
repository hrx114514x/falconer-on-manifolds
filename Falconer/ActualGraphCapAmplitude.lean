import Falconer.ActualRemoteJetBudget
import Falconer.AngularAmplitudeProduct

/-! The rejected angular slice includes the genuine gnomonic surface
density, actual cap cutoff, and the two complex endpoint symbols.
Only their common angular scale is charged in each derivative. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace ComplexConjugate Topology
namespace Falconer
noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def graphCapDensity (d : ℕ) (z : V) : ℂ :=
  (((Real.sqrt (1+‖z‖^2))⁻¹ ^ d : ℝ):ℂ)

theorem contDiff_graphCapDensity (d : ℕ) :
    ContDiff ℝ ∞ (graphCapDensity d : V → ℂ) := by
  have hq : ContDiff ℝ ∞ (fun z : V => 1+‖z‖^2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hd := ((hq.sqrt (fun z => by positivity)).inv
    (fun z => (Real.sqrt_pos.2 (by positivity)).ne')).pow d
  exact Complex.ofRealCLM.contDiff.comp hd

theorem graphCapDensity_uniform_axis_jets
    (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ D : ℕ → ℝ, (∀ i, 0 ≤ D i) ∧
      ∀ y u : V, ‖u‖ ≤ 1 → ∀ t : ℝ, ‖y+t • u‖ ≤ R → ∀ j : ℕ,
      ‖iteratedDeriv j (fun t => graphCapDensity d (y+t • u)) t‖ ≤ D j := by
  have hd := contDiff_graphCapDensity (V := V) d
  have hmax (j : ℕ) : ∃ D ≥ (0:ℝ), ∀ z ∈ closedBall (0:V) R,
      ‖iteratedFDeriv ℝ j (graphCapDensity d) z‖ ≤ D := by
    obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:V) R).exists_isMaxOn
      ⟨0,mem_closedBall_self hR⟩ ((hd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn)
    exact ⟨_,norm_nonneg _,fun w hw => hm hw⟩
  choose D hD HD using hmax
  refine ⟨D,hD,fun y u hu t hyt j => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (iteratedFDeriv_affine_line_le hd y u hu t j).trans
    (HD j _ (by simpa only [mem_closedBall,dist_zero_right] using hyt))

/-- Uniform derivative bound for the exact weighted pair amplitude
in a failed gnomonic cap, with cap cutoff and both endpoint masks
differentiated only in angle. Separate scales can be embedded into
W = max(1, capScale, symbolScale), with no extra power lost. -/
theorem actualGraphCap_amplitude_jets
    (e : E) (T : V →ₗᵢ[ℝ] E) (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (β a b : E → ℂ), ContDiff ℝ ∞ β → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ∀ {W : ℝ}, 1 ≤ W → ∀ (y u : V) (t : ℝ), ‖u‖ ≤ 1 → ‖y+t • u‖ ≤ R →
      ∀ j : ℕ,
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i β (gnomonicChart e T (y+t • u))‖ ≤ W^i) →
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i a (gnomonicChart e T (y+t • u))‖ ≤ W^i) →
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i b (gnomonicChart e T (y+t • u))‖ ≤ W^i) →
      ‖iteratedDeriv j (fun t =>
        β (gnomonicChart e T (y+t • u))*a (gnomonicChart e T (y+t • u))*
        conj (b (gnomonicChart e T (y+t • u)))*graphCapDensity d (y+t • u)) t‖ ≤ C j*W^j := by
  choose M hM HM using (fun i => actualRemote_scaled_chart_symbol_jets e T R i)
  obtain ⟨D,hD,HD⟩ := graphCapDensity_uniform_axis_jets (V := V) d hR
  refine ⟨angularJetMul (angularJetMul (angularJetMul M M) M) D,
    angularJetMul_nonneg (angularJetMul_nonneg (angularJetMul_nonneg hM hM) hM) hD,?_⟩
  intro β a b hβ ha hb W hW y u t hu hyt j hβJ haJ hbJ
  let G : ℝ → E := fun t => gnomonicChart e T (y+t • u)
  have hline : ContDiff ℝ ∞ (fun t : ℝ => y+t • u) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hG : ContDiff ℝ ∞ G := (gnomonicChart_contDiff e T).comp hline
  apply norm_iteratedDeriv_selected_cap_amplitude_le
    (hβ.comp hG) (ha.comp hG) (hb.comp hG) ((contDiff_graphCapDensity d).comp hline)
    hM hM hM (zero_le_one.trans hW) t j
  · intro i hi
    simpa [G] using HM i β hβ (C := 1) hW y u t hu hyt
      (fun k hk => by simpa only [one_mul] using hβJ k (hk.trans hi))
  · intro i hi
    simpa [G] using HM i a ha (C := 1) hW y u t hu hyt
      (fun k hk => by simpa only [one_mul] using haJ k (hk.trans hi))
  · intro i hi
    simpa [G] using HM i b hb (C := 1) hW y u t hu hyt
      (fun k hk => by simpa only [one_mul] using hbJ k (hk.trans hi))
  · intro i hi
    exact (HD y u hu t hyt i).trans (le_mul_of_one_le_right (hD i) (one_le_pow₀ hW))

/-- A signed unit axis and a transverse vector give a genuine slice
through the gnomonic cap. Compact support strictly inside the slice
endpoints gives zero on neighborhoods, not merely zero values. -/
theorem graphCap_slice_endpoints_zero
    (e : E) (T : V →ₗᵢ[ℝ] E) (β a b : E → ℂ) (d : ℕ)
    (y u : V) (hu : ‖u‖ = 1) (hy : ⟪u,y⟫_ℝ = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ z : V, δ/3 < ‖z‖ → β (gnomonicChart e T z) = 0) :
    let f := fun t : ℝ => β (gnomonicChart e T (y+t • u))*
      a (gnomonicChart e T (y+t • u))*conj (b (gnomonicChart e T (y+t • u)))*
      graphCapDensity d (y+t • u)
    f =ᶠ[𝓝 (-(δ/2))] (0:ℝ→ℂ) ∧ f =ᶠ[𝓝 (δ/2)] (0:ℝ→ℂ) := by
  dsimp only
  have hline : Continuous (fun t : ℝ => ‖y+t • u‖) := continuous_norm.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hsq (t : ℝ) : ‖y+t • u‖^2 = ‖y‖^2+t^2 := by
    have hy' : ⟪y,u⟫_ℝ = 0 := (real_inner_comm y u).symm.trans hy
    rw [norm_add_sq_real,norm_smul,real_inner_smul_right,hy',hu,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have hbound (t : ℝ) : |t| ≤ ‖y+t • u‖ := by
    have h := hsq t
    nlinarith [norm_nonneg (y+t • u),abs_nonneg t,sq_nonneg ‖y‖,sq_abs t]
  have hG (t₀ : ℝ) (ht : δ/3 < |t₀|) :
      (fun t : ℝ => β (gnomonicChart e T (y+t • u))*
      a (gnomonicChart e T (y+t • u))*conj (b (gnomonicChart e T (y+t • u)))*
      graphCapDensity d (y+t • u)) =ᶠ[𝓝 t₀] (0:ℝ→ℂ) := by
    have hn : ∀ᶠ t in 𝓝 t₀, δ/3 < ‖y+t • u‖ :=
      (isOpen_Ioi.preimage hline).mem_nhds (ht.trans_le (hbound t₀))
    filter_upwards [hn] with t ht
    simp [hβ _ ht]
  constructor
  · apply hG
    rw [abs_neg,abs_of_pos (by positivity : 0 < δ/2)]
    linarith
  · apply hG
    rw [abs_of_pos (by positivity : 0 < δ/2)]
    linarith

end
end Falconer
