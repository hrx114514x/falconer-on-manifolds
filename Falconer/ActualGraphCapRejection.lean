import Falconer.ActualGraphRejectionIntegral
import Falconer.ActualGraphCapAmplitude

/-! Actual gnomonic cap amplitude inserted into the signed slope
nonstationary estimate. Endpoint localization and amplitude jets
are consequences of the genuine compact selector, not extra IBP
premises. -/
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Interval Topology ComplexConjugate
namespace Falconer
noncomputable section

variable {X : Type*} [MeasurableSpace X]
  {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem actualGraphCap_rejection_decay
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    (e : E) (T : V →ₗᵢ[ℝ] E) (u : V) (hu : ‖u‖ = 1) (d J : ℕ)
    {c : ℝ} (hc : 0 < c) (Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i) :
    ∃ C ≥ (0:ℝ), ∀ {δ R τ W sign : ℝ},
    0 < δ → δ ≤ 1 → 0 < R → 0 < τ → 1 ≤ W → (sign = 1 ∨ sign = -1) →
    ∀ (r : X → ℝ) (P g : X → ℝ → ℝ) (y : X → V)
      (β a b : X → E → ℂ),
    let f := fun (z : X) (t : ℝ) => β z (gnomonicChart e T (y z+t • u)) *
      a z (gnomonicChart e T (y z+t • u)) *
      conj (b z (gnomonicChart e T (y z+t • u))) * graphCapDensity d (y z+t • u)
    IntegrableOn (fun p : X × ℝ => Complex.exp (((r p.1:ℂ)*Complex.I)*(P p.1 p.2:ℂ))*f p.1 p.2)
        (s ×ˢ Ioc (-(δ/2)) (δ/2)) (μ.prod volume) →
    (∀ᵐ z ∂μ.restrict s,
      R/2 ≤ r z ∧ r z ≤ 2*R ∧
      ‖y z‖ ≤ δ/2 ∧ ⟪u,y z⟫_ℝ = 0 ∧
      ContDiff ℝ ∞ (β z) ∧ ContDiff ℝ ∞ (a z) ∧ ContDiff ℝ ∞ (b z) ∧
      (∀ v : V, δ/3 < ‖v‖ → β z (gnomonicChart e T v) = 0) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i (β z) (gnomonicChart e T (y z+t • u))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (a z) (gnomonicChart e T (y z+t • u))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (b z) (gnomonicChart e T (y z+t • u))‖ ≤ W^i) ∧
      ContinuousOn (P z) (Icc (-(δ/2)) (δ/2)) ∧ ContDiff ℝ ∞ (g z) ∧
      (∀ t ∈ Ioo (-(δ/2)) (δ/2), HasDerivAt (P z) (sign*g z t) t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), c*τ ≤ g z t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i, 0 < i → i ≤ J →
        ‖iteratedFDeriv ℝ i (g z) t‖ ≤ τ*(Q i*W^i))) →
    ‖∫ p in s ×ˢ Ioc (-(δ/2)) (δ/2),
      Complex.exp (((r p.1:ℂ)*Complex.I)*(P p.1 p.2:ℂ))*f p.1 p.2 ∂(μ.prod volume)‖ ≤
      μ.real s*(δ*C*(W/(R*τ))^J) := by
  obtain ⟨D,hD,HD⟩ := actualGraphCap_amplitude_jets e T d (R := 1) zero_le_one
  obtain ⟨C,hC,HC⟩ := rejectedGraph_angular_variable_frequency μ hs hc D Q hD hQ J
  refine ⟨C,hC,?_⟩
  intro δ R τ W sign hδ hδ1 hR hτ hW hsign r P g y β a b
  dsimp only
  intro hI hAll
  let f := fun (z : X) (t : ℝ) => β z (gnomonicChart e T (y z+t • u)) *
      a z (gnomonicChart e T (y z+t • u)) *
      conj (b z (gnomonicChart e T (y z+t • u))) * graphCapDensity d (y z+t • u)
  have hle : -(δ/2) ≤ δ/2 := by linarith
  have H := HC hle hR hτ (zero_le_one.trans hW) hsign r P g f hI ?_
  · have habs : |δ/2 - -(δ/2)| = δ := by
      rw [show δ/2 - -(δ/2)=δ by ring,abs_of_pos hδ]
    rw [habs] at H
    exact H
  · filter_upwards [hAll] with z hz
    rcases hz with ⟨hr₁,hr₂,hy,hyu,hβ,ha,hb,hS,hjets,hP,hg,hPder,hfloor,hQj⟩
    have hline : ContDiff ℝ ∞ (fun t : ℝ => y z+t • u) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hG := (gnomonicChart_contDiff e T).comp hline
    have hf : ContDiff ℝ ∞ (f z) :=
      (((hβ.comp hG).mul (ha.comp hG)).mul
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hb.comp hG))).mul
        ((contDiff_graphCapDensity d).comp hline)
    have he := graphCap_slice_endpoints_zero e T (β z) (a z) (b z) d (y z) u hu hyu hδ hS
    rw [uIcc_of_le hle,min_eq_left hle,max_eq_right hle]
    refine ⟨hr₁,hr₂,hP,hg,hf,hPder,hfloor,he.1,he.2,?_,hQj⟩
    intro t ht i hi
    have ht' : |t| ≤ δ/2 := abs_le.mpr ht
    have hnorm : ‖y z+t • u‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,hu,mul_one]
      linarith
    exact HD (β z) (a z) (b z) hβ ha hb hW (y z) u t hu.le hnorm i
      (fun k hk => (hjets t ht k (hk.trans hi)).1)
      (fun k hk => (hjets t ht k (hk.trans hi)).2.1)
      (fun k hk => (hjets t ht k (hk.trans hi)).2.2)

end
end Falconer
