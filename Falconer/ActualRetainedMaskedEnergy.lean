import Falconer.ActualRetainedSphereMask
import Falconer.ActualGraphEnergyAssembly


/-! Actual two-sided retained graph degree is now the degree input to
the normalized parent-energy model. The rejected whole-edge integrals
and their polynomial loss remain explicit, as they are a separate
oscillatory cancellation problem, not a consequence of graph counting. -/
open Set MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal ComplexConjugate BigOperators
namespace Falconer
open Metric
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actualRetained_masked_energy_power_assembly
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p)∈U → ψ (0,p)=⟪p.2,radialNormalize p.1⟫_ℝ)
    {I : Set ℝ} {S T : Set E} (hI : IsCompact I)
    (hS : IsCompact S) (hT : IsCompact T) (hcS : Convex ℝ S) (hcT : Convex ℝ T)
    (hdomS : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (hdomT : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈T, (e,(a,x))∈U)
    {r : ℝ} (hr : 0 < r)
    (hcollarS : Icc (-r) r ×ˢ (sphere (0:E) 1 ×ˢ S) ⊆ U)
    (hcollarT : Icc (-r) r ×ˢ (sphere (0:E) 1 ×ˢ T) ⊆ U) :
    ∃ M ≥ (0:ℝ), ∃ ε > (0:ℝ), ∀ e∈I, 0 < e → |e| < ε →
      ∀ {L D X Y Z κ : Type*} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
        [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {d₁ d₂ : ℕ}
        (μ : Measure Z) (s : Finset (L×D)) (caps : Finset κ)
        (A : κ→ActualRetainedMaskedGrid ψ e S L X d₁)
        (B : κ→ActualRetainedMaskedGrid ψ e T D Y d₂)
        (τ : ℝ) (k₁ k₂ : κ→ℕ),
      (∀ c∈caps, τ+τ+M*(A c).spatialRadius*(A c).capRadius≤(A c).width) →
      (∀ c∈caps, τ+τ+M*(B c).spatialRadius*(B c).capRadius≤(B c).width) →
      (∀ c∈caps, (A c).spacing⁻¹*(4*(2*τ))≤(k₁ c:ℝ)) →
      (∀ c∈caps, (B c).spacing⁻¹*(4*(2*τ))≤(k₂ c:ℝ)) →
      ∀ (child : L×D→Z→ℂ) (w : κ→Z→ℝ) (F : Z→ℂ)
        (loss : κ→L×D→L×D→ℝ)
        {R I₁ I₂ dstep A₁ A₂ b₁ b₂ lossC lossD H childScale : ℝ},
      1≤R → 0≤H → 0<childScale →
      (s.card:ℝ)≤R^(I₁+I₂+lossC) →
      (∀ c∈caps, (((A c).parents.card*(A c).threshold)*(2*k₂ c+1)^d₂:ℝ)≤R^(b₁+lossD)) →
      (∀ c∈caps, (((B c).parents.card*(B c).threshold)*(2*k₁ c+1)^d₁:ℝ)≤R^(b₂+lossD)) →
      A₁=I₁-dstep/2 → A₂=I₂-dstep/2 →
      (∀ x, F x = ((R^(-I₁)*R^(-I₂):ℝ):ℂ)*∑ i∈s, child i x) →
      (∀ i∈s, childScale*(∫ x, ‖child i x‖^2 ∂μ) ≤ H) →
      (∀ x c, c∈caps → 0≤w c x) →
      (∀ x, ∑ c∈caps, w c x = 1) →
      (∀ i∈s, Integrable (fun x => ‖child i x‖^2) μ) →
      (∀ c∈caps, ∀ i∈s, ∀ j∈s,
        Integrable (fun x => (w c x:ℂ)*(child i x*conj (child j x))) μ) →
      ∀ {q C K Tloss σ : ℝ}, 0≤q → 0<C → q≤C*R^(-26*σ) → ∀ J : ℕ,
      K+Tloss≤(26*σ)*(J:ℝ) →
      let Adj := fun c => RetainedAdj (A c).active (B c).active (A c).scalar (B c).scalar
        (A c).angular (B c).angular τ
      (∀ c∈caps, ∀ i∈s, ∀ j∈@Finset.filter _ (fun j=>¬Adj c i j) (Classical.decPred _) s,
        ‖∫ x, (w c x:ℂ)*(child i x*conj (child j x)) ∂μ‖≤loss c i j*q^J) →
      ((R^(-I₁)*R^(-I₂))^2*R^dstep*childScale)*
         ∑ c∈caps, ∑ i∈s, ∑ j∈@Finset.filter _ (fun j=>¬Adj c i j) (Classical.decPred _) s,
          loss c i j ≤R^K →
      (R^dstep*childScale)*(∫ x, ‖F x‖^2 ∂μ) ≤
        R^(-(A₁+A₂)+min b₁ b₂+lossC+lossD)*H+C^J*R^(-Tloss) := by
  classical
  obtain ⟨M,hM,ε,hε,HD⟩ := actualRetained_twoMaskedGrid_degree_min hU hψ hflat
    hI hS hT hcS hcT hdomS hdomT hr hcollarS hcollarT
  refine ⟨M,hM,ε,hε,?_⟩
  intro e he hep heε L D X Y Z κ iL iLEq iD iDEq iX iY iZ d₁ d₂ μ s caps A B τ k₁ k₂
    hwidthA hwidthB hsizeA hsizeB child w F loss R I₁ I₂ dstep A₁ A₂ b₁ b₂ lossC lossD H childScale
    hR hH hcs hc hdegA hdegB h₁ h₂ hsplit hMax hw hpart hchild hedge q C K Tloss σ hq hC hqC J hbudget
  let Adj := fun c => RetainedAdj (A c).active (B c).active (A c).scalar (B c).scalar
    (A c).angular (B c).angular τ
  dsimp only
  intro herror hLoss
  let deg : ℕ := ⌊R^(min b₁ b₂+lossD)⌋₊
  have hdegree : (deg:ℝ) ≤ R^(min b₁ b₂+lossD) :=
    Nat.floor_le (by positivity)
  have hdeg (c : κ) (hc' : c∈caps) (i : L×D) (_hi : i∈s) :
      (@Finset.filter _ (Adj c i) (Classical.decPred _) s).card ≤ deg := by
    have h := HD e he hep heε (A c) (B c) s i τ (k₁ c) (k₂ c)
      (hwidthA c hc') (hwidthB c hc') (hsizeA c hc') (hsizeB c hc')
    apply Nat.le_floor
    have h' : ((@Finset.filter _ (Adj c i) (Classical.decPred _) s).card:ℝ) ≤
        min ((((A c).parents.card*(A c).threshold)*(2*k₂ c+1)^d₂):ℝ)
          ((((B c).parents.card*(B c).threshold)*(2*k₁ c+1)^d₁):ℝ) := by
      exact_mod_cast h
    by_cases hb : b₁≤b₂
    · rw [min_eq_left hb]
      exact h'.trans ((min_le_left _ _).trans (hdegA c hc'))
    · rw [min_eq_right (le_of_not_ge hb)]
      exact h'.trans ((min_le_right _ _).trans (hdegB c hc'))
  have herror' : ∀ c∈caps, ∀ i∈s, ∀ j∈s.filter (fun j=>¬Adj c i j),
      ‖∫ x, (w c x:ℂ)*(child i x*conj (child j x)) ∂μ‖≤loss c i j*q^J := by
    intro c hc' i hi j hj
    exact herror c hc' i hi j ((@Finset.mem_filter _ _ (Classical.decPred _) s j).mpr (Finset.mem_filter.mp hj))
  have hLoss' : ((R^(-I₁)*R^(-I₂))^2*R^dstep*childScale)*
      ∑ c∈caps, ∑ i∈s, ∑ j∈s.filter (fun j=>¬Adj c i j), loss c i j≤R^K := by
    convert hLoss using 1
    congr 1
    apply Finset.sum_congr rfl
    intro c hc'
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr _ (fun _ _=>rfl)
    ext j
    simp only [Finset.mem_filter,Adj]
  exact actual_graph_energy_power_assembly μ s caps Adj
    (fun c => retainedAdj_symm _ _ _ _ _ _ _) deg hdeg child w F hw hpart hchild hedge loss
    hR hH hcs hc hdegree h₁ h₂ hsplit hMax hq hC hqC J hbudget herror' hLoss'

end
end Falconer
