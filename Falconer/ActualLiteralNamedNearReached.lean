import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualBCanonicalReachedSplit

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

theorem actualNamedActiveDescriptors_drop (A : ℕ→ℝ) (q N a₀ t₀ a b : ℕ)
    (hab : a≤b) :
    actualNamedActiveDescriptors A q N a₀ t₀ a \
      (actualNamedActiveDescriptors A q N a₀ t₀ a).filter (fun D=>D.1≤b) =
      actualNamedActiveDescriptors A q N a₀ t₀ b := by
  ext D
  simp only [actualNamedActiveDescriptors,Finset.mem_sdiff,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hL,ha⟩,hn⟩
    exact ⟨hL,by by_contra h; exact hn ⟨⟨hL,ha⟩,by omega⟩⟩
  · rintro ⟨hL,hb⟩
    exact ⟨⟨hL,by omega⟩,by rintro ⟨_,hc⟩; omega⟩

theorem ActualLiteralNamedContext.angularSymbol_reached
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a b i : ℕ)
    (hab : a≤b) (hb : b≤N) (P : List (Fin d→Bool)) (hP : P.length=b) (m : E→ℂ) :
    ∃ c : E→ℂ, (∀ w : DirectionSphere E,‖c w‖≤1) ∧
      ∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P, ∀ w,
      ctx.angularSymbol a₀ t₀ a i m (x,w)=c w*ctx.angularSymbol a₀ t₀ b i m (x,w) := by
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let r := s.filter (fun D=>D.1≤b)
  let z₀ := suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P)
  let c := bCanonicalReachedCoeff ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube z₀
  refine ⟨c,?_,?_⟩
  · intro w
    unfold c bCanonicalReachedCoeff
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    · calc
        _ ≤ ∏ D∈r,(1:ℝ) := Finset.prod_le_prod
          (fun D _=>( (ctx.tests.toBAnchor N).mask_bounds i
            (D,bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z₀) ctx.pole w).1)
          (fun D _=>( (ctx.tests.toBAnchor N).mask_bounds i
            (D,bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z₀) ctx.pole w).2)
        _ = 1 := by simp
    · exact Finset.prod_nonneg (fun D _=>((ctx.tests.toBAnchor N).mask_bounds i
        (D,bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z₀) ctx.pole w).1)
  · intro x hx w
    have H := anchoredAngularSymbol_reached_factor (ctx.tests.toBAnchor N) i s r
      (Finset.filter_subset _ _) ctx.pole
      (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) m
      (SuffixParent ctx.basis ctx.origin ctx.cube P)
      (fun D=>bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z₀)
      (fun D hD u hu=>bCanonicalAmbientAnchor_child_const ctx.basis ctx.origin ctx.cube N b hb P hP D
        (Finset.mem_filter.mp hD).2 hu (suffixPhysicalCentre_mem ctx.basis ctx.origin _))
      x hx w
    rw [show s\r=actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ b from
      actualNamedActiveDescriptors_drop _ _ _ _ _ _ _ hab] at H
    exact H

theorem nearShellTransform_norm_reached {Z : Type} [MeasurableSpace Z]
    (μ : Measure E) (X : Set E) (hX : MeasurableSet X) (M : ℝ)
    (Φ : Z×E→ℝ) (m₁ m₂ : Z×E→ℂ) (z : Z) (c : ℂ)
    (hc : ‖c‖≤1) (hfactor : ∀ x∈X,m₁ (z,x)=c*m₂ (z,x)) :
    ‖nearShellTransform μ X M Φ m₁ z‖ ≤ ‖nearShellTransform μ X M Φ m₂ z‖ := by
  have H : nearShellTransform μ X M Φ m₁ z=c*nearShellTransform μ X M Φ m₂ z := by
    unfold nearShellTransform
    rw [setIntegral_congr_fun hX (g:=fun x=>c*nearShellIntegrand Φ m₂ (z,x))]
    · rw [integral_const_mul]
      ring
    · intro x hx
      unfold nearShellIntegrand
      dsimp only
      rw [hfactor x hx]
      ring
  rw [H,norm_mul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _)

theorem ActualLiteralNamedContext.angularEnergy_reached
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a b v i : ℕ) (hab : a≤b) (hb : b≤N)
    (P Q : List (Fin d→Bool)) (hP : P.length=b) (hQ : Q.length=b) (m₁ m₂ : E→ℂ) :
    shellNamedH ctx.measure ctx.measure
      (SuffixParent ctx.basis ctx.origin ctx.cube P) (SuffixParent ctx.basis ctx.origin ctx.cube Q)
      (ctx.mass b) (ctx.mass b) ctx.phase ctx.phase
      (ctx.angularSymbol a₀ t₀ a i m₁) (ctx.angularSymbol a₀ t₀ a i m₂) d ((2:ℝ)^b) ((2:ℝ)^v) ≤
      ctx.angularEnergy a₀ t₀ b v i P Q m₁ m₂ := by
  obtain ⟨c₁,hc₁,hf₁⟩ := ctx.angularSymbol_reached a₀ t₀ a b i hab hb P hP m₁
  obtain ⟨c₂,hc₂,hf₂⟩ := ctx.angularSymbol_reached a₀ t₀ a b i hab hb Q hQ m₂
  unfold ActualLiteralNamedContext.angularEnergy shellNamedH
  apply mul_le_mul_left'
  apply lintegral_mono
  intro r
  apply mul_le_mul'
  · apply lintegral_mono
    intro w
    apply pow_le_pow_left'
    simp only [←ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    exact nearShellTransform_norm_reached ctx.measure _ (suffixPhysicalCube_measurable ctx.basis ctx.origin _)
      _ _ _ _ (r,w) (c₁ w) (hc₁ w) (fun x hx=>hf₁ x hx w)
  · apply lintegral_mono
    intro w
    apply pow_le_pow_left'
    simp only [←ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    exact nearShellTransform_norm_reached ctx.measure _ (suffixPhysicalCube_measurable ctx.basis ctx.origin _)
      _ _ _ _ (r,w) (c₂ w) (hc₂ w) (fun x hx=>hf₂ x hx w)

end
end Falconer
