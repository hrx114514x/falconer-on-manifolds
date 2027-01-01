import Falconer.ActualNearUniformBudget
import Falconer.ActualNearCapExpansion
import Falconer.ScaledChartJets

/-! Transfer ambient symbol jets through the original gnomonic chart and
the actual translated inverse Morse chart without increasing the scale
exponent. Orthogonal rotations, including reflection, use the same bound. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Topology BigOperators Nat
noncomputable section
namespace Falconer
open Classical

variable {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem actualNear_ambient_gnomonic_jets
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ y, ⟪e,T y⟫_ℝ = 0) (R : ℝ) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (Q : V →ₗᵢ[ℝ] V) (a : V → ℂ), ContDiff ℝ ∞ a →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
      (∀ w : V, ‖w‖ = 1 → ∀ j ≤ N, ‖iteratedFDeriv ℝ j a w‖ ≤ B*S^j) →
      ∀ y : E, ‖y‖ ≤ R → ∀ j ≤ N,
        ‖iteratedFDeriv ℝ j (fun v => a (Q (gnomonicChart e T v))) y‖ ≤ (C*B)*S^j := by
  classical
  choose A hA hAb using fun i => gnomonicChart_rotated_jet_bound e T R i
  let M : ℝ := 1 + ∑ i ∈ Finset.range (N+1), A i
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := Finset.range (N+1)) (fun i _ => hA i)]
  let C := ∑ i ∈ Finset.range (N+1), (i.factorial : ℝ)*M^i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨C,hC,fun Q a ha S B hS hB hj y hy j hjN => ?_⟩
  let γ := Q ∘ gnomonicChart e T
  have hγ : ContDiff ℝ ∞ γ := Q.toContinuousLinearMap.contDiff.comp (gnomonicChart_contDiff e T)
  have hunit : ‖γ y‖ = 1 := by simpa [γ,Q.norm_map] using norm_gnomonicChart e T he ho y
  have hSj : 0 < S := by linarith
  have hh := norm_iteratedFDeriv_scaled_comp_le ha hγ (δ := S⁻¹) (inv_pos.mpr hSj)
    ((inv_le_one₀ hSj).mpr hS) y
    (n := j) (by simpa only [inv_inv] using fun i hi => hj _ hunit i (hi.trans hjN))
    (M := M) (by
      intro i hi hin
      have hAi : A i ≤ ∑ k ∈ Finset.range (N+1), A k :=
        Finset.single_le_sum (f := A) (fun k _ => hA k) (Finset.mem_range.mpr (by omega))
      exact (hAb i Q y hy).trans ((show A i ≤ M by dsimp [M]; linarith).trans
        (le_self_pow₀ hM (by omega))))
  rw [inv_inv,mul_pow] at hh
  have hjC : (j.factorial : ℝ)*M^j ≤ C :=
    Finset.single_le_sum (f := fun i => (i.factorial : ℝ)*M^i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  change ‖iteratedFDeriv ℝ j (a ∘ γ) y‖ ≤ _
  calc
    _ ≤ (j.factorial : ℝ)*B*(M^j*S^j) := hh
    _ = ((j.factorial : ℝ)*M^j)*B*S^j := by ring
    _ ≤ C*B*S^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hjC hB) (by positivity)

theorem actualNear_ambient_scaled_fiber_budget
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ y, ⟪e,T y⟫_ℝ = 0)
    (d : ℕ) (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:E) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × E)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:E) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × E → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r)))) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ (Q : V →ₗᵢ[ℝ] V) (a : V → ℂ), ContDiff ℝ ∞ a →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
        (∀ w : V, ‖w‖ = 1 → ∀ j ≤ N, ‖iteratedFDeriv ℝ j a w‖ ≤ B*S^j) →
        let g := fun v : E => b p + (m.symm (p,v)).2
        let F := fun v => if v ∈ ball (0:E) (3*r) then
          (actualMorseChartDensity d (fun z : P × E => b z.1 + (m.symm z).2) (p,v) *
            A (p,g v)) • a (Q (gnomonicChart e T (g v))) else 0
        ContDiff ℝ ∞ F ∧ tsupport F ⊆ closedBall (0:E) (2*r) ∧
          ∀ j ≤ N, ∀ v : E, ‖iteratedFDeriv ℝ j F v‖ ≤ (C*B)*S^j := by
  classical
  let L := K ×ˢ closedBall (0:E) (2*r)
  let D := ball x r ×ˢ ball (0:E) (3*r)
  let q := fun z : P × E => b z.1 + (m.symm z).2
  have hLD : L ⊆ D := Set.prod_mono hKx (closedBall_subset_ball (by linarith))
  have hq : ContDiffOn ℝ ∞ q D := (hb.comp contDiffOn_fst (fun z hz => hz.1)).add hm.snd
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_closedBall (0:E) (2*r))).exists_bound_of_continuousOn
    (hq.continuousOn.mono hLD)
  obtain ⟨C₁,hC₁,H₁⟩ := actualNear_ambient_gnomonic_jets e T he ho M N
  obtain ⟨C₂,hC₂,H₂⟩ := actualNear_scaled_fiber_budget d m b x hr hK hKx hb hD hm hpres hW hmW hforward A hAs hA N
  refine ⟨C₂*C₁,by positivity,fun p hp Q a ha S B hS hB hj => ?_⟩
  let a' := fun v => a (Q (gnomonicChart e T v))
  have ha' : ContDiff ℝ ∞ a' := ha.comp (Q.toContinuousLinearMap.contDiff.comp (gnomonicChart_contDiff e T))
  have hjet (v : E) (hv : v ∈ closedBall (0:E) (2*r)) (j : ℕ) (hjN : j ≤ N) :
      ‖iteratedFDeriv ℝ j a' (b p + (m.symm (p,v)).2)‖ ≤ (C₁*B)*S^j :=
    H₁ Q a ha hS hB hj _ (hM (p,v) ⟨hp,hv⟩) j hjN
  have H := H₂ p hp a' ha' hS (mul_nonneg hC₁ hB) hjet
  dsimp only at H ⊢
  refine ⟨H.1,H.2.1,fun j hj v => (H.2.2 j hj v).trans_eq ?_⟩
  ring


variable [MeasurableSpace V] [BorelSpace V]

noncomputable def actualNearWordApprox {ι : Type*} [Fintype ι]
    (basis : OrthonormalBasis ι ℝ E) (n : ℕ) (F : E → ℂ)
    (freq c lam : ℝ) : ℂ :=
  realPhaseExp freq c * ((((Real.pi : ℂ) / (((lam/2 : ℝ) : ℂ) * Complex.I)) ^
    (Module.finrank ℝ E / 2 : ℂ)) *
      ∑ j ∈ Finset.range (n+1), ((j ! : ℂ)⁻¹ * (-Complex.I / (2 * (lam : ℂ)))^j) *
        ∑ σ : Fin j → ι, gaussianDirectionWord F (j+j) (repeatedBasisDirections basis σ) 0)

theorem actualNear_frame_both_expansion {ι : Type*} [Fintype ι]
    (basis : OrthonormalBasis ι ℝ E) (n : ℕ)
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ y, ⟪e,T y⟫_ℝ = 0)
    (hd : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:E) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × E)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:E) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × E → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r))))
    (plus minus : P × V → ℝ)
    (hplus0 : ∀ p ∈ K, ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hminus0 : ∀ p ∈ K, ∀ w, 0 ≤ ⟪e,w⟫_ℝ → minus (p,w) = 0)
    (hplus : ∀ p ∈ K, ∀ u, plus (p,gnomonicChart e T u) = A (p,u))
    (hminus : ∀ p ∈ K, ∀ u, minus (p,-gnomonicChart e T u) = A (p,u)) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ a : V → ℂ, ContDiff ℝ ∞ a →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
      (∀ w : V, ‖w‖ = 1 → ∀ j ≤ 2*(n+1)+(Module.finrank ℝ E+1),
        ‖iteratedFDeriv ℝ j a w‖ ≤ B*S^j) →
      ∀ (phase : sphere (0:V) 1 → ℝ) (c freq : ℝ), freq ≠ 0 →
      (∀ w, phase (morseAntipode w) = -phase w) →
      (∀ v ∈ ball (0:E) (3*r),
        phase (gnomonicSphereChart e T he ho (b p + (m.symm (p,v)).2)) =
          c - (1/2) * ‖v‖^2) →
      let g := fun v : E => b p + (m.symm (p,v)).2
      let Fp := fun v : E => if v ∈ ball (0:E) (3*r) then
        (gnomonicMorseDensity (Module.finrank ℝ V) g (fderiv ℝ g) v * A (p,g v)) •
          a (gnomonicChart e T (g v)) else 0
      let Fm := fun v : E => if v ∈ ball (0:E) (3*r) then
        (gnomonicMorseDensity (Module.finrank ℝ V) g (fderiv ℝ g) v * A (p,g v)) •
          a (-gnomonicChart e T (g v)) else 0
      let err := (Real.pi / |freq/2|) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        ((Real.pi^2 / |freq/2|) ^ (n+1) / (n ! : ℝ)) *
        (morseFourierConstant E (closedBall (0:E) (2*r)) (2*(n+1)) (C*B) *
          S^(2*(n+1)+(Module.finrank ℝ E+1)))
      ‖(∫ w : sphere (0:V) 1, (plus (p,w) • a w) * realPhaseExp freq (phase w)
          ∂(volume : Measure V).toSphere) - actualNearWordApprox basis n Fp freq c freq‖ ≤ err ∧
      ‖(∫ w : sphere (0:V) 1, (minus (p,w) • a w) * realPhaseExp freq (phase w)
          ∂(volume : Measure V).toSphere) - actualNearWordApprox basis n Fm freq (-c) (-freq)‖ ≤ err := by
  obtain ⟨C,hC,H⟩ := actualNear_ambient_scaled_fiber_budget e T he ho (Module.finrank ℝ V)
    m b x hr hK hKx hb hD hm hpres hW hmW hforward A hAs hA (2*(n+1)+(Module.finrank ℝ E+1))
  refine ⟨C,hC,fun p hp a ha S B hS hB hj phase c freq hf hodd hphase => ?_⟩
  have Hpos := H p hp (LinearIsometry.id : V →ₗᵢ[ℝ] V) a ha hS hB hj
  have Hneg := H p hp (LinearIsometryEquiv.neg ℝ (E := V)).toLinearIsometry a ha hS hB hj
  let aa : sphere (0:V) 1 → ℂ := fun w => a w
  have I := actualNear_fiber_integrals e T he ho hd m b x p hr (hKx hp)
    hKx hD hm hpres A plus minus hA (hplus0 p hp) (hminus0 p hp)
    (hplus p hp) (hminus p hp) phase hodd aa c freq hphase
  dsimp only at I Hpos Hneg ⊢
  simp only [hplus p hp,hminus p hp,aa,gnomonicSphereChart, morseAntipode,
    ← mul_smul] at I
  -- exact transported amplitude, including the reflected symbol (no conjugation)
  have H₁ := actualNear_gaussian_word_expansion _ _ c freq freq hf I.1 Hpos.1
    (isCompact_closedBall _ _) Hpos.2.1 n basis hS (mul_nonneg hC hB)
    (fun j hj v _ => Hpos.2.2 j hj v)
  have H₂ := actualNear_gaussian_word_expansion _ _ (-c) freq (-freq) (neg_ne_zero.mpr hf)
    I.2 Hneg.1 (isCompact_closedBall _ _) Hneg.2.1 n basis hS (mul_nonneg hC hB)
    (fun j hj v _ => Hneg.2.2 j hj v)
  exact ⟨H₁,by simpa only [actualNearWordApprox,neg_div,abs_neg] using H₂⟩

end Falconer
