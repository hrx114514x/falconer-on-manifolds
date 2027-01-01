import Falconer.ActualBCanonicalCarrierBudget
import Falconer.ActualBCanonicalReachedBudget
import Falconer.ActualNamedShellReachedDrop
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d : ℕ}

/-- Actual named H at a canonical child with reached masks removed:
the complete original unit symbols, exact reached anchors, normalized
Leibniz split, coefficient bounds and same original child measures
are all constructed. Only the remaining-word H induction bounds
are supplied. -/
theorem bCanonical_named_reached_child_persistent (dim J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ v,⟪e,T v⟫_ℝ=0)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1}) :
    ∃ Cmask≥(1:ℝ), ∃ Camp≥(1:ℝ), ∃ Cword≥(0:ℝ),
      ∀ {S : Set E} (hS : MeasurableSet S)
      (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
      (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
      {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
      (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
      (a M₁ M₂ : ℝ) (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
      (Φ₁ Φ₂ : E×E→ℝ) (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
      (hP₁ : ∀ w : DirectionSphere E,∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
      (hP₂ : ∀ w : DirectionSphere E,∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
      (Tests : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
      (N n p : ℕ) (hp : p≤N) (s₁ s₂ r₁ r₂ : Finset MaskDescriptor)
      (w₀₁ w₀₂ : DirectionSphere E)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (path₁ path₂ : List (Fin d→Bool)) (hlen₁ : path₁.length=p) (hlen₂ : path₂.length=p)
      (z₀₁ z₀₂ : E) (hz₀₁ : z₀₁∈suffixPhysicalCube b o (C.descend path₁))
      (hz₀₂ : z₀₂∈suffixPhysicalCube b o (C.descend path₂))
      (m₁ m₂ : E→ℂ) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
      (hmB₁ : ∀ x,‖m₁ x‖≤1) (hmB₂ : ∀ x,‖m₂ x‖≤1)
      (word₁ word₂ : List (Fin (Module.finrank ℝ V)))
      (ex ey : E→H) (hex : Measurable ex) (hey : Measurable ey) (ξ₁ ξ₂ : H)
      (amp₁ amp₂ W₁ W₂ Dscale : ℝ), Camp≤amp₁ → Camp≤amp₂ → 1≤Dscale → 1≤W₁ → 1≤W₂ →
      r₁⊆s₁ → r₂⊆s₂ → (∀ D∈r₁,D.1≤p) → (∀ D∈r₂,D.1≤p) →
      (∀ D∈s₁,D.1≤N) → (∀ D∈s₂,D.1≤N) →
      (∀ D∈s₁,∀ k : List (Fin d→Bool), Tests.radius (D,k)≤1/2 ∧ (Tests.radius (D,k))⁻¹≤Dscale) →
      (∀ D∈s₂,∀ k : List (Fin d→Bool), Tests.radius (D,k)≤1/2 ∧ (Tests.radius (D,k))⁻¹≤Dscale) →
      (max 1 (s₁.card:ℝ))*Cmask*Dscale≤W₁ → (max 1 (s₂.card:ℝ))*Cmask*Dscale≤W₂ →
      word₁.length≤ mOrder → word₂.length≤ mOrder →
      (∀ x∈X,a • F x∈suffixPhysicalCube b o (C.descend path₁)) →
      (∀ y∈Y,a • G y∈suffixPhysicalCube b o (C.descend path₂)) →
      ∀ {R P : ℝ}, 0<R → 0<P → ∀ Hchild : ℝ≥0∞,
      let f₁ := fun word s => bCanonicalCarrier Tests N n s w₀₁ b o C a F m₁ η L e T word W₁ ex ξ₁ amp₁
      let f₂ := fun word s => bCanonicalCarrier Tests N n s w₀₂ b o C a G m₂ η L e T word W₂ ey ξ₂ amp₂
      (∀ i : Fin (endpointWordSplits word₁).length, ∀ j : Fin (endpointWordSplits word₂).length,
        shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂
          (f₁ ((endpointWordSplits word₁)[i]).2 (s₁\r₁))
          (f₂ ((endpointWordSplits word₂)[j]).2 (s₂\r₂)) (dim+1) P R≤Hchild) →
      shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ (f₁ word₁ s₁) (f₂ word₂ s₂) (dim+1) P R≤
        ((2:ℝ≥0∞)^word₁.length*(2:ℝ≥0∞)^word₂.length)^2*
        (ENNReal.ofReal Cword*ENNReal.ofReal Cword)^2*Hchild := by
  classical
  obtain ⟨Cm,hCm,Camp,hCamp,HC⟩ := bCanonicalCarrier_budget (E:=E) (H:=H) (d:=d)
    dim J mOrder η hη hηc L e T he ho hsupp
  obtain ⟨Cr,hCr,Cword,hCword,HR⟩ := bCanonicalReachedCoeff_word_budget (E:=E) (V:=V) (d:=d) dim mOrder
  let Cmask := max Cm Cr
  refine ⟨Cmask,hCm.trans (le_max_left _ _),Camp,hCamp,Cword,hCword,?_⟩
  intro S hS F G μ ν instμ instν X Y hX hY hXS hYS Ψ U hU hΨ a M₁ M₂ hdom Φ₁ Φ₂ hΦ₁ hΦ₂ hP₁ hP₂
    Tests N n p hp s₁ s₂ r₁ r₂ w₀₁ w₀₂ b o C path₁ path₂ hlen₁ hlen₂ z₀₁ z₀₂ hz₀₁ hz₀₂
    m₁ m₂ hm₁ hm₂ hmB₁ hmB₂ word₁ word₂ ex ey hex hey ξ₁ ξ₂ amp₁ amp₂ W₁ W₂ Dscale hamp₁ hamp₂ hDscale hW₁ hW₂
    hr₁ hr₂ hreach₁ hreach₂ hdesc₁ hdesc₂ hradius₁ hradius₂ hbudget₁ hbudget₂ hword₁ hword₂ hXchild hYchild R P hR hP Hchild
  dsimp only
  intro hChild
  let f₁ := fun word s => bCanonicalCarrier Tests N n s w₀₁ b o C a F m₁ η L e T word W₁ ex ξ₁ amp₁
  let f₂ := fun word s => bCanonicalCarrier Tests N n s w₀₂ b o C a G m₂ η L e T word W₂ ey ξ₂ amp₂
  have hbudget (s t : Finset MaskDescriptor) (hst : s⊆t) (K W : ℝ) (hK : 0≤K) (hKm : K≤Cmask)
      (ht : max 1 (t.card:ℝ)*Cmask*Dscale≤W) : max 1 (s.card:ℝ)*K*Dscale≤W := by
    refine le_trans ?_ ht
    have hs : (s.card:ℝ)≤t.card := by exact_mod_cast Finset.card_le_card hst
    gcongr
  have hs₁ (s : Finset MaskDescriptor) (hs:s⊆s₁) (w : List (Fin (Module.finrank ℝ V))) (hw:w.length≤ mOrder) :=
    HC Tests N n s w₀₁ b o C a F m₁ hm₁ hmB₁ (fun D hD=>hdesc₁ D (hs hD)) w hw W₁ Dscale hDscale
      (hbudget s s₁ hs Cm W₁ (zero_le_one.trans hCm) (le_max_left _ _) hbudget₁) hW₁
      (fun D hD k=>hradius₁ D (hs hD) k.val) ex hex ξ₁ amp₁ hamp₁
  have hs₂ (s : Finset MaskDescriptor) (hs:s⊆s₂) (w : List (Fin (Module.finrank ℝ V))) (hw:w.length≤ mOrder) :=
    HC Tests N n s w₀₂ b o C a G m₂ hm₂ hmB₂ (fun D hD=>hdesc₂ D (hs hD)) w hw W₂ Dscale hDscale
      (hbudget s s₂ hs Cm W₂ (zero_le_one.trans hCm) (le_max_left _ _) hbudget₂) hW₂
      (fun D hD k=>hradius₂ D (hs hD) k.val) ey hey ξ₂ amp₂ hamp₂
  let rem₁ := fun i : Fin (endpointWordSplits word₁).length => f₁ ((endpointWordSplits word₁)[i]).2 (s₁\r₁)
  let rem₂ := fun i : Fin (endpointWordSplits word₂).length => f₂ ((endpointWordSplits word₂)[i]).2 (s₂\r₂)
  have hlen (word : List (Fin (Module.finrank ℝ V))) (hw:word.length≤ mOrder)
      (i:Fin (endpointWordSplits word).length) : ((endpointWordSplits word)[i]).2.length≤ mOrder := by
    have hh := endpointWordSplits_order word ((endpointWordSplits word)[i]) (List.getElem_mem _)
    omega
  have hf₁ (i : Fin (endpointWordSplits word₁).length) :=
    hs₁ (s₁\r₁) Finset.sdiff_subset _ (hlen word₁ hword₁ i)
  have hf₂ (i : Fin (endpointWordSplits word₂).length) :=
    hs₂ (s₂\r₂) Finset.sdiff_subset _ (hlen word₂ hword₂ i)
  let coeff₁ := fun (i : Fin (endpointWordSplits word₁).length) (q:DirectionSphere E) =>
    star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits word₁)[i]).1
      (fun z=>bCanonicalReachedCoeff Tests N n r₁ w₀₁ b o C z₀₁ (gnomonicChart e T z)) W₁ (shellAxialInverse L q))
  let coeff₂ := fun (i : Fin (endpointWordSplits word₂).length) (q:DirectionSphere E) =>
    star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits word₂)[i]).1
      (fun z=>bCanonicalReachedCoeff Tests N n r₂ w₀₂ b o C z₀₂ (gnomonicChart e T z)) W₂ (shellAxialInverse L q))
  have hc₁ (i : Fin (endpointWordSplits word₁).length) (q:DirectionSphere E) : ‖coeff₁ i q‖ₑ≤ENNReal.ofReal Cword := by
    rw [←ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (HR Tests N n r₁ w₀₁ b o C z₀₁ e T he ho hDscale hW₁
      (fun D hD=>hradius₁ D (hr₁ hD))
      (hbudget r₁ s₁ hr₁ Cr W₁ (zero_le_one.trans hCr) (le_max_right _ _) hbudget₁) word₁ hword₁ i _)
  have hc₂ (i : Fin (endpointWordSplits word₂).length) (q:DirectionSphere E) : ‖coeff₂ i q‖ₑ≤ENNReal.ofReal Cword := by
    rw [←ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (HR Tests N n r₂ w₀₂ b o C z₀₂ e T he ho hDscale hW₂
      (fun D hD=>hradius₂ D (hr₂ hD))
      (hbudget r₂ s₂ hr₂ Cr W₂ (zero_le_one.trans hCr) (le_max_right _ _) hbudget₂) word₂ hword₂ i _)
  have hsplit₁ (x:E) (hx:x∈X) (q:DirectionSphere E) : f₁ word₁ s₁ (x,q)=∑ i,coeff₁ i q*rem₁ i (x,q) :=
    bCanonicalCarrier_reached_split Tests N n p hp s₁ r₁ hr₁ hreach₁ w₀₁ b o C a F m₁
      η L e T word₁ (zero_lt_one.trans_le hW₁) ex ξ₁ amp₁ path₁ hlen₁ z₀₁ hz₀₁ x (hXchild x hx) q
  have hsplit₂ (x:E) (hx:x∈Y) (q:DirectionSphere E) : f₂ word₂ s₂ (x,q)=∑ i,coeff₂ i q*rem₂ i (x,q) :=
    bCanonicalCarrier_reached_split Tests N n p hp s₂ r₂ hr₂ hreach₂ w₀₂ b o C a G m₂
      η L e T word₂ (zero_lt_one.trans_le hW₂) ey ξ₂ amp₂ path₂ hlen₂ z₀₂ hz₀₂ x (hYchild x hx) q
  have HH := shellNamedH_reached_blocks_drop Finset.univ Finset.univ hS F G μ ν X Y hX hY hXS hYS
    hU hΨ a M₁ M₂ hdom Φ₁ Φ₂ (f₁ word₁ s₁) (f₂ word₂ s₂) rem₁ rem₂ coeff₁ coeff₂
    hΦ₁ hΦ₂ (hs₁ s₁ Subset.rfl _ hword₁).1 (hs₂ s₂ Subset.rfl _ hword₂).1
    (fun i _=>(hf₁ i).1) (fun i _=>(hf₂ i).1)
    (fun i _=>(hf₁ i).2.2.1) (fun i _=>(hf₂ i).2.2.1)
    hP₁ hP₂ hsplit₁ hsplit₂ (dim+1) hR hP (ENNReal.ofReal Cword) (ENNReal.ofReal Cword) Hchild
    (fun i _=>hc₁ i) (fun i _=>hc₂ i) (fun i _ j _=>hChild i j)
  simpa only [Finset.card_univ,Fintype.card_fin,endpointWordSplits_length,Nat.cast_pow,Nat.cast_ofNat] using HH

end
end Falconer
