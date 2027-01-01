import Falconer.ActualLiteralFarUnionOption
import Falconer.ActualLiteralFarActiveSelect
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {E V' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {d N : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem actualLiteralLiftedFar_retained_transfer_active
    (n : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀
      (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      (a₀ t₀ a v i b : ℕ) (P Q : List (Fin d→Bool)) (u₁ u₂ : ActualLiteralLiftedEndpoint E V')
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀)
      (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hab : a<b) (hbv : b<v)
      (hM : 0<ctx.mass b) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (c S B₁ B₂ : ℝ) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (o₁ o₂ : E) (h L : ℝ) (hh : 0<h) (Kdeg : ℕ) (hL : 0≤L) (hKdeg : L+2*(d:ℝ)≤Kdeg)
      (c₁ c₂ : Finset (Fin d→ℤ))
      (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂],
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let V := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let Kq := actualNamedFarCoarseQuads ctx.basis o₁ o₂ h L X Y c₁ c₂
      ∀ (data : ∀ z∈Kq, ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂
        (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h X z)
        (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h Y z))
      (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ z (hz:z∈Kq), let D := data z hz
        ((actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h X z).restrict D.Z₁).prod
        ((actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h Y z).restrict D.Z₂)≠0→
        good D.P₁ D.Q₁ ∧ good D.P₂ D.Q₂)
      (W : Set ((E×E)×(E×E))) (hW : MeasurableSet W)
      (hsub : W⊆⋃ z∈Kq,actualNamedFarFineRect ctx.basis o₁ o₂ h X Y z)
      (E₁ E₂ : ℝ) (hE₁ : 0≤E₁)
      (hDpos : ∀ p∈W,0<ctx.distance p.1 ∧ 0<ctx.distance p.2)
      (ha₁ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₁.symbol ctx a₀ t₀ a i) V t α₁ p.1 -
          ∑ j, farStationaryTerm n (ord₁ j) V (ctx.distance p.1) (s₁ j) t (a₁ p.1 j)‖≤E₁)
      (ha₂ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₂.symbol ctx a₀ t₀ a i) V t α₂ p.2 -
          ∑ j, farStationaryTerm n (ord₂ j) V (ctx.distance p.2) (s₂ j) t (a₂ p.2 j)‖≤E₂),
      ∃ Z≥(0:ℝ),
        (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool),
          P'.length=b ∧ Q'.length=b ∧
          ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
          good P' Q' ∧
          Z=ctx.positiveEnergy b v (i+1) P' Q') ∧
        (∫⁻ p in W, ‖shellOriginalInternalKernel ctx.phase ctx.phase
          (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
          V α₁ α₂ p‖ₑ ∂(ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) ≤
          (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
          (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P₀)^(-(n:ℝ)))*
            ((ctx.mass b)^4*((2:ℝ)^(v-b))⁻¹))*
              ENNReal.ofReal Z) +
          ENNReal.ofReal ((15/4)*(E₁*α₂.real univ+(α₁.real univ+E₁)*E₂))*
            ((ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) W := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_retained_band_bound_option (E:=E) (d:=d) (N:=N) n ord₁ ord₂
  refine ⟨K,hK,?_⟩
  intro ctx _ a₀ t₀ a v i b P Q u₁ u₂ hwidth hv ha₀ hvt hslack hsplit hab hbv hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂
    c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg c₁ c₂ α₁ α₂ _ _
  dsimp only
  intro data good hgood W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let V := (2:ℝ)^v
  let P₀ := (2:ℝ)^b
  have hwide : V⁻¹≤ctx.cutoff*(2:ℝ)^(-(v:ℝ)) := by
    dsimp [V]
    rw [← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    exact le_mul_of_one_le_left (by positivity) hCf
  obtain ⟨Z,hZ0,hZ,hdata⟩ :=
    actualLiteralNamedFar_select_active (E:=E) (d:=d) (N:=N) (I:=I) (J:=J) ctx a b v i n P Q o₁ o₂ h
      (actualNamedFarCoarseQuads ctx.basis o₁ o₂ h L X Y c₁ c₂) V P₀ c S B₁ B₂ ord₁ ord₂ s₁ s₂ a₁ a₂
      (fun z hz => data z hz) good (fun z hz => hgood z hz)
  refine ⟨Z,hZ0,hZ,?_⟩
  exact HK ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube ctx.tests ctx.distance hD ctx.measure
      ctx.cutoff (ctx.mass b) V P₀ c S B₁ B₂ Z
      hM (by dsimp [V]; positivity) (by dsimp [P₀]; positivity) hc hS hB₁ hB₂ hwide
      s₁ s₂ a₁ a₂ hs₁ hs₂ ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
      hΦ hΦ hm₁ hm₂
      hmb₁ hmb₂
      α₁ α₂ o₁ o₂ h L hh Kdeg hL hKdeg X Y
      (suffixPhysicalCube_measurable ctx.basis ctx.origin _) (suffixPhysicalCube_measurable ctx.basis ctx.origin _)
      c₁ c₂ hdata W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂

end
end Falconer
