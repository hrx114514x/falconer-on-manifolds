import Falconer.ActualRejectedAmbientGnomonic
import Falconer.ActualRejectedAngularDrift

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- For the genuine normalized physical phase, the same fixed axis
works at all nearby actual spatial pairs and transverse line coordinates.
The slope jet list is selected before the scale and center test. -/
theorem actualRejected_ambient_axis_and_jets {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (q : E) (hq : ‖q‖ = 1) (T : A →ₗᵢ[ℝ] E)
    (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
    (hTr : ∀ v : E, ⟪v,q⟫_ℝ = 0 → ∃ a : A, T a = v)
    (b : OrthonormalBasis ι ℝ A)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ w : E, ‖w‖=1 → ∀ x ∈ S, (e,(w,x)) ∈ U)
    (hinv : ∀ e p w z, (e,(p,z)) ∈ U → (e,(w,z)) ∈ U →
      radialNormalize p = radialNormalize w → ψ (e,(p,z)) = ψ (e,(w,z))) :
    ∃ C ≥ (0:ℝ), ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧
      ∀ e ∈ I, ∀ x₀ ∈ S, ∀ y₀ ∈ S, ∀ τ > (0:ℝ),
      τ < ‖e • retainedAngular ψ (e,(q,x₀)) - e • retainedAngular ψ (e,(q,y₀))‖ →
      ∀ s R δ W : ℝ, 0 ≤ s → 0 ≤ R → 0 < δ → δ ≤ 1 → 1 ≤ W →
      ‖e • x₀-e • y₀‖ ≤ R → C*(2*s+R*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∃ i sign : _, (sign=(1:ℝ) ∨ sign = -1) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        ‖e • x-e • x₀‖ ≤ s → ‖e • y-e • y₀‖ ≤ s →
        ‖e • x-e • y‖/τ ≤ W →
        ∀ z : A, ‖z‖ ≤ δ/2 → ∀ t ∈ Icc (-(δ/2)) (δ/2),
          τ/(2*((Fintype.card ι:ℝ)+1)) ≤ sign*
            ((rejectedChartSlope ψ (gnomonicChart q T) e x (z+t • b i) -
             rejectedChartSlope ψ (gnomonicChart q T) e y (z+t • b i)) (b i)) ∧
          (∀ j > 0, ‖iteratedFDeriv ℝ j (deriv (fun t =>
            e*(ψ (e,(gnomonicChart q T (z+t • b i),x))-
               ψ (e,(gnomonicChart q T (z+t • b i),y))))) t‖ ≤ τ*(Q j*W^j)) := by
  let g := gnomonicChart q T
  have hg := gnomonicChart_contDiff q T
  have hG (e : ℝ) (he : e ∈ I) (a : A) (x : E) (hx : x ∈ S) :
      (e,(g a,x)) ∈ U := hdom e he _ (norm_gnomonicChart q T hq hT a) x hx
  obtain ⟨C,hC,HC⟩ := actualRejected_chart_axis_floor hU hψ g hg b hI
    (isCompact_closedBall (0:A) 1) hS hcI (convex_closedBall (0:A) 1) hcS
    (fun e he a _ x hx => hG e he a x hx)
  let K : Set ((ℝ × A × A) × ℝ) :=
    (I ×ˢ (closedBall (0:A) 1 ×ˢ sphere (0:A) 1)) ×ˢ Icc (-1) 1
  have hK : IsCompact K := (hI.prod ((isCompact_closedBall _ _).prod
    (isCompact_sphere _ _))).prod isCompact_Icc
  obtain ⟨Q,hQ,HQ⟩ := actualRejected_scalar_IBP_jet_budget hU hψ g hg hK hS hcS
    (fun p hp x hx => hG p.1.1 hp.1.1 _ x hx)
  refine ⟨C,hC,Q,hQ,?_⟩
  intro e he x₀ hx₀ y₀ hy₀ τ hτ hfail s R δ W hs hR hδ hδ1 hW hdiam hbudget
  have hxM := hdom e he q hq x₀ hx₀
  have hyM := hdom e he q hq y₀ hy₀
  have hxD := (hψ.contDiffAt (hU.mem_nhds hxM)).differentiableAt (by simp)
  have hyD := (hψ.contDiffAt (hU.mem_nhds hyM)).differentiableAt (by simp)
  have hf := actualRejected_ambient_to_gnomonic_floor hU e q x₀ y₀ hq T hxM hyM hxD hyD
    (fun p z h₁ h₂ heq => hinv e p q z h₁ h₂ heq) hTr hfail
  obtain ⟨i,sign,hsign,H⟩ := HC e he 0 (mem_closedBall_self zero_le_one)
    x₀ hx₀ y₀ hy₀ τ hτ hf s R δ hs hR hδ.le hdiam hbudget
  refine ⟨i,sign,hsign,?_⟩
  intro x hx y hy hxs hys hxy z hz t ht
  have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hta := abs_le.mpr ht
  have hnorm : ‖z+t • b i‖ ≤ δ := (norm_add_le _ _).trans (by
    rw [norm_smul,Real.norm_eq_abs,hb,mul_one]; linarith)
  have hmem : ((e,z,b i),t) ∈ K := by
    exact ⟨⟨he,by simpa [mem_closedBall,dist_zero_right] using hz.trans (by linarith : δ/2 ≤ 1),
      by simpa [mem_sphere,dist_zero_right] using hb⟩,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  constructor
  · exact H (z+t • b i) (by simpa [mem_closedBall,dist_zero_right] using hnorm.trans hδ1)
      (by simpa using hnorm) x hx y hy hxs hys
  · intro j hj
    exact HQ j hj ((e,z,b i),t) hmem x hx y hy τ hτ W hW hxy

end Falconer
