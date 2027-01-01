import Falconer.ActualLiteralNamedFarEvidence
import Falconer.ActualAnchoredAngularJets

open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

theorem ActualLiteralNamedContext.angularSymbol_measurable
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i : ℕ) (m : E→ℂ)
    (hm : Measurable m) : Measurable (ctx.angularSymbol a₀ t₀ a i m) := by
  unfold ActualLiteralNamedContext.angularSymbol
  apply anchoredAngularSymbol_measurable _ _ _ _ _ _ hm
  intro desc hd z
  have hlisted := (Finset.mem_filter.mp hd).1
  obtain ⟨b,u,hb,hu,hor,hproj⟩ := (mem_listedMaskDescriptors_iff ctx.profile ctx.q N a₀ t₀ desc).mp hlisted
  have hN : desc.1≤N := hor.1.2.2.1.1
  exact bCanonicalAmbientAnchor_fibre_measurable ctx.basis ctx.origin ctx.cube N desc hN z

theorem ActualLiteralNamedContext.angularSymbol_sphere_bound
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i : ℕ) (m : E→ℂ)
    (hm : ∀ x, ‖m x‖≤1) (x : E) (w : DirectionSphere E) :
    ‖ctx.angularSymbol a₀ t₀ a i m (x,w)‖≤1 := by
  unfold ActualLiteralNamedContext.angularSymbol
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let anchor := bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N
  have H := congrFun (anchoredAngularSymbol_eq_product (ctx.tests.toBAnchor N) i s ctx.pole anchor m x) (w:E)
  rw [H,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h := (ctx.tests.toBAnchor N).product_bounds i (anchoredTestList s anchor x) ctx.pole w
  rw [abs_of_nonneg h.1]
  exact (mul_le_mul (hm x) h.2 h.1 zero_le_one).trans_eq (one_mul 1)

/-- One genuine retained close-distance far band of a literal
angular state pays the energy of one selected original D child.
The phase, original measure, active actual masks, dyadic width,
model mass and fixed tests are those of the same concrete context.
No independently assigned positive child bound is used. -/
theorem actualLiteralNamedFar_retained_transfer
    (n : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀
      (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      (a₀ t₀ a v i b : ℕ) (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀)
      (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hab : a<b) (hbv : b<v)
      (hM : 0<ctx.mass b) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
      (hmb₁ : ∀ x, ‖m₁ x‖≤1) (hmb₂ : ∀ x, ‖m₂ x‖≤1)
      (c S B₁ B₂ : ℝ) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (o₁ o₂ : E) (L : ℝ) (Kdeg : ℕ) (hL : 0≤L) (hKdeg : L+2*(d:ℝ)≤Kdeg)
      (c₁ c₂ : Finset (Fin d→ℤ))
      (hc₁ : ∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P,
        nearShellAddress ctx.basis o₁ ((2:ℝ)^(-(b:ℝ))) x∈c₁)
      (hc₂ : ∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,
        nearShellAddress ctx.basis o₂ ((2:ℝ)^(-(b:ℝ))) y∈c₂)
      (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂],
      let h := (2:ℝ)^(-(b:ℝ))
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let V := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let Kq := actualNamedFarCoarseQuads ctx.basis o₁ o₂ h L X Y c₁ c₂
      ∀ (hn : Kq.Nonempty)
      (data : ∀ z∈Kq, ActualLiteralFarCoarseEvidence ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂
        (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h X z)
        (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h Y z))
      (W : Set ((E×E)×(E×E))) (hW : MeasurableSet W)
      (hsub : W⊆((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h)
      (E₁ E₂ : ℝ) (hE₁ : 0≤E₁)
      (hDpos : ∀ p∈W,0<ctx.distance p.1 ∧ 0<ctx.distance p.2)
      (ha₁ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (ctx.angularSymbol a₀ t₀ a i m₁) V t α₁ p.1 -
          ∑ j, farStationaryTerm n (ord₁ j) V (ctx.distance p.1) (s₁ j) t (a₁ p.1 j)‖≤E₁)
      (ha₂ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (ctx.angularSymbol a₀ t₀ a i m₂) V t α₂ p.2 -
          ∑ j, farStationaryTerm n (ord₂ j) V (ctx.distance p.2) (s₂ j) t (a₂ p.2 j)‖≤E₂),
      ∃ P' Q' : List (Fin d→Bool),
        ActualLiteralNamedState.valid (.positive b v (i+1) P' Q' : ActualLiteralNamedState E d) ∧
        ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
        ActualNamedStep ctx.profile ctx.q ctx.s N
          (ActualLiteralNamedState.frame (.angular a₀ t₀ a v i P Q m₁ m₂ : ActualLiteralNamedState E d))
          (ActualLiteralNamedState.frame (.positive b v (i+1) P' Q' : ActualLiteralNamedState E d)) .far ∧
        (∫⁻ p in W, ‖shellOriginalInternalKernel ctx.phase ctx.phase
          (ctx.angularSymbol a₀ t₀ a i m₁) (ctx.angularSymbol a₀ t₀ a i m₂)
          V α₁ α₂ p‖ₑ ∂(ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) ≤
          (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
          (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P₀)^(-(n:ℝ)))*
            ((ctx.mass b)^4*((2:ℝ)^(v-b))⁻¹))*
              ENNReal.ofReal (ctx.energy (.positive b v (i+1) P' Q'))) +
          ENNReal.ofReal ((15/4)*(E₁*α₂.real univ+(α₁.real univ+E₁)*E₂))*
            ((ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) W := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_retained_band_bound (E:=E) (d:=d) (N:=N) n ord₁ ord₂
  refine ⟨K,hK,?_⟩
  intro ctx _ a₀ t₀ a v i b P Q m₁ m₂ hwidth hv ha₀ hvt hslack hsplit hab hbv hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂
    c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ L Kdeg hL hKdeg c₁ c₂ hc₁ hc₂ α₁ α₂ _ _
  dsimp only
  intro hn data W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂
  let h := (2:ℝ)^(-(b:ℝ))
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let V := (2:ℝ)^v
  let P₀ := (2:ℝ)^b
  have hwide : V⁻¹≤ctx.cutoff*(2:ℝ)^(-(v:ℝ)) := by
    dsimp [V]
    rw [← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    exact le_mul_of_one_le_left (by positivity) hCf
  obtain ⟨P',Q',hvalid,hpre,hframe,hdata⟩ :=
    actualLiteralNamedFar_select_evidence ctx P Q m₁ m₂ hwidth hv ha₀ hvt hslack hsplit hab hbv
      o₁ o₂ h _ hn V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂ data
  refine ⟨P',Q',hvalid,hpre,hframe,?_⟩
  exact HK ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube ctx.tests ctx.distance hD ctx.measure
    ctx.cutoff (ctx.mass b) V P₀ c S B₁ B₂ (ctx.energy (.positive b v (i+1) P' Q'))
    hM (by dsimp [V]; positivity) (by dsimp [P₀]; positivity) hc hS hB₁ hB₂ hwide
    s₁ s₂ a₁ a₂ hs₁ hs₂ ctx.phase ctx.phase (ctx.angularSymbol a₀ t₀ a i m₁) (ctx.angularSymbol a₀ t₀ a i m₂)
    hΦ hΦ (ctx.angularSymbol_measurable a₀ t₀ a i m₁ hm₁) (ctx.angularSymbol_measurable a₀ t₀ a i m₂ hm₂)
    (ctx.angularSymbol_sphere_bound a₀ t₀ a i m₁ hmb₁) (ctx.angularSymbol_sphere_bound a₀ t₀ a i m₂ hmb₂)
    α₁ α₂ o₁ o₂ h L (by dsimp [h]; positivity) Kdeg hL hKdeg X Y
    (suffixPhysicalCube_measurable ctx.basis ctx.origin _) (suffixPhysicalCube_measurable ctx.basis ctx.origin _)
    c₁ c₂ hc₁ hc₂ (fun z hz=>Classical.choice (hdata z hz)) W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂

end
end Falconer
