import Falconer.ActualRejectedAngularDrift
import Falconer.RejectedRadial

/-! Radial rejection has the same physical center-to-actual drift:
the angular transfer is of the paired scalar phase, not two
independent endpoint phases. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
variable {A E : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rejectedScalarPhase (ψ : ℝ × (E × E) → ℝ) (g : A → E)
    (e : ℝ) (x : E) (a : A) : ℝ := e • ψ (e,(g a,x))

theorem actualRejectedScalarPhase_drift {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} {W : Set A} {S : Set E}
    (hI : IsCompact I) (hW : IsCompact W) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcW : Convex ℝ W) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ C ≥ (0 : ℝ), ∀ e ∈ I, ∀ a ∈ W, ∀ a₀ ∈ W,
      ∀ x ∈ S, ∀ y ∈ S, ∀ x₀ ∈ S, ∀ y₀ ∈ S,
      ‖(rejectedScalarPhase ψ g e x a-rejectedScalarPhase ψ g e y a) -
        (rejectedScalarPhase ψ g e x₀ a₀-rejectedScalarPhase ψ g e y₀ a₀)‖ ≤
        C*(‖e • x-e • x₀‖+‖e • y-e • y₀‖+
          ‖e • x₀-e • y₀‖*‖a-a₀‖) := by
  let M : (ℝ × A) × E → ℝ × (E × E) := fun p => (p.1.1,(g p.1.2,p.2))
  have hM : ContDiff ℝ ∞ M := (contDiff_fst.comp contDiff_fst).prodMk
    ((hg.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
  let G : (ℝ × A) × E → ℝ := fun p => ψ (M p)
  let O := M ⁻¹' U
  have hO : IsOpen O := hU.preimage hM.continuous
  have hG : ContDiffOn ℝ ∞ G O := hψ.comp hM.contDiffOn (fun _ h => h)
  have hsub : (I ×ˢ W) ×ˢ S ⊆ O := fun p hp =>
    hdom p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2
  obtain ⟨C,hC,HC⟩ := compact_spatial_difference_le hO hG (hI.prod hW) hS hcS hsub
  obtain ⟨D,hD,HD⟩ := compact_mixed_difference_le hO hG (hI.prod hW) hS
    (hcI.prod hcW) hcS hsub
  let B := max C D
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro e he a ha a₀ ha₀ x hx y hy x₀ hx₀ y₀ hy₀
  let L := fun p : E => G ((e,a),p)
  let L₀ := fun p : E => G ((e,a₀),p)
  have h1 := HC (e,a) ⟨he,ha⟩ x hx x₀ hx₀
  have h2 := HC (e,a) ⟨he,ha⟩ y hy y₀ hy₀
  have h3 := HD (e,a) ⟨he,ha⟩ (e,a₀) ⟨he,ha₀⟩ x₀ hx₀ y₀ hy₀
  change ‖(L x₀-L y₀)-(L₀ x₀-L₀ y₀)‖ ≤ _ at h3
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h3
  have heq : (L x-L y)-(L₀ x₀-L₀ y₀) =
      ((L x-L x₀)-(L y-L y₀))+((L x₀-L y₀)-(L₀ x₀-L₀ y₀)) := by abel
  have hdist : ‖(L x-L y)-(L₀ x₀-L₀ y₀)‖ ≤
      B*(‖x-x₀‖+‖y-y₀‖+‖x₀-y₀‖*‖a-a₀‖) := by
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add h1 h2) h3).trans (by
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg (x-x₀)),
        mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg (y-y₀)),
        mul_le_mul_of_nonneg_right (le_max_right C D) (mul_nonneg (norm_nonneg (x₀-y₀)) (norm_nonneg (a-a₀)))])
  change ‖(e • L x-e • L y)-(e • L₀ x₀-e • L₀ y₀)‖ ≤ _
  simp only [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans_eq (by ring)


/-- The actual sum of the two paired phase differences has a strict
radial floor whenever the center-sum test fails and the two physical
pair drifts together fit the threshold. -/
theorem actualRejected_radial_pair_floor
    (ψ : ℝ × (E × E) → ℝ) (g₁ g₂ : A → E) (e : ℝ)
    (a₁ a₂ b₁ b₂ : A) (x₁ y₁ u₁ v₁ x₂ y₂ u₂ v₂ : E)
    {L₁ L₂ τ : ℝ}
    (h₁ : |(rejectedScalarPhase ψ g₁ e x₁ a₁-rejectedScalarPhase ψ g₁ e y₁ a₁)-
      (rejectedScalarPhase ψ g₁ e u₁ b₁-rejectedScalarPhase ψ g₁ e v₁ b₁)| ≤ L₁)
    (h₂ : |(rejectedScalarPhase ψ g₂ e x₂ a₂-rejectedScalarPhase ψ g₂ e y₂ a₂)-
      (rejectedScalarPhase ψ g₂ e u₂ b₂-rejectedScalarPhase ψ g₂ e v₂ b₂)| ≤ L₂)
    (hL : L₁+L₂ ≤ τ/2)
    (hfail : τ < |(rejectedScalarPhase ψ g₁ e u₁ b₁-rejectedScalarPhase ψ g₁ e v₁ b₁)+
      (rejectedScalarPhase ψ g₂ e u₂ b₂-rejectedScalarPhase ψ g₂ e v₂ b₂)|) :
    τ/2 < |(rejectedScalarPhase ψ g₁ e x₁ a₁-rejectedScalarPhase ψ g₁ e y₁ a₁)+
      (rejectedScalarPhase ψ g₂ e x₂ a₂-rejectedScalarPhase ψ g₂ e y₂ a₂)| := by
  apply abs_scalar_of_failed_test hfail
  refine le_trans ?_ hL
  rw [show ((rejectedScalarPhase ψ g₁ e x₁ a₁-rejectedScalarPhase ψ g₁ e y₁ a₁)+
      (rejectedScalarPhase ψ g₂ e x₂ a₂-rejectedScalarPhase ψ g₂ e y₂ a₂)) -
    ((rejectedScalarPhase ψ g₁ e u₁ b₁-rejectedScalarPhase ψ g₁ e v₁ b₁)+
      (rejectedScalarPhase ψ g₂ e u₂ b₂-rejectedScalarPhase ψ g₂ e v₂ b₂)) =
    ((rejectedScalarPhase ψ g₁ e x₁ a₁-rejectedScalarPhase ψ g₁ e y₁ a₁)-
      (rejectedScalarPhase ψ g₁ e u₁ b₁-rejectedScalarPhase ψ g₁ e v₁ b₁))+
    ((rejectedScalarPhase ψ g₂ e x₂ a₂-rejectedScalarPhase ψ g₂ e y₂ a₂)-
      (rejectedScalarPhase ψ g₂ e u₂ b₂-rejectedScalarPhase ψ g₂ e v₂ b₂)) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end Falconer
