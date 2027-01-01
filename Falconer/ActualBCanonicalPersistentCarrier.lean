import Falconer.ActualBCanonicalCarrierBudget
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d : ℕ}

theorem normalizedEndpointWord_rescale_persistent {I : Type} (axis : I→V) (word : List I) (f : V→ℂ)
    {U W : ℝ} (hU : 0<U) (hW : 0<W) (x:V) :
    normalizedEndpointWord axis word f U x =
      ((W/U)^word.length) • normalizedEndpointWord axis word f W x := by
  unfold normalizedEndpointWord
  rw [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hU.ne',Complex.ofReal_ne_zero.mpr hW.ne']
  ring

/-- Rescale only a persistent derivative denominator, retaining the
original physical anchor, actual lift, spatial carrier and amplitude. -/
theorem bCanonicalCarrier_rescale_persistent
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) {U W : ℝ} (hU : 0<U) (hW : 0<W)
    (ex : E→H) (ξ : H) (amp : ℝ) :
    bCanonicalCarrier F N n s w₀ b o C a Fcoord m η L e T word U ex ξ amp =
      fun z=>((W/U)^word.length) • bCanonicalCarrier F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp z := by
  funext z
  unfold bCanonicalCarrier shellGraphCarrier shellActualSphereLift
  rw [normalizedEndpointWord_rescale_persistent _ _ _ hU hW]
  simp only [Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

/-- The persistent original normalization and the current B jet
scale can be different. Both only need to dominate the actual
remaining descriptor scale. The proof uses the smaller scale and
an exact real amplitude factor at most one. -/
theorem bCanonicalCarrier_budget_persistent [Nontrivial E]
    (d' J mOrder : ℕ) [Fact (Module.finrank ℝ E=d'+1)]
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1}) :
    ∃ Cmask≥(1:ℝ), ∃ Camp≥(1:ℝ),
      ∀ (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
      (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
      (hm : Measurable m) (hmB : ∀ x, ‖m x‖≤1)
      (hdesc : ∀ D∈s,D.1≤N)
      (word : List (Fin (Module.finrank ℝ V))) (hword : word.length ≤ mOrder)
      (Wnorm Wjet Dscale : ℝ) (hDscale : 1≤Dscale)
      (hWn : (max 1 (s.card:ℝ))*Cmask*Dscale≤Wnorm) (hWn₁ : 1≤Wnorm)
      (hWj : (max 1 (s.card:ℝ))*Cmask*Dscale≤Wjet) (hWj₁ : 1≤Wjet)
      (hr : ∀ D∈s, ∀ k : BCanonicalAnchor d N,
        F.radius (D,k.val)≤1/2 ∧ (F.radius (D,k.val))⁻¹≤Dscale)
      (ex : E→H) (hex : Measurable ex) (ξ : H) (amp : ℝ) (hamp : Camp≤amp),
        let f := bCanonicalCarrier F N n s w₀ b o C a Fcoord m η L e T word Wnorm ex ξ amp
        Measurable f ∧ (∀ x, ContDiff ℝ ∞ (fun q => f (x,q))) ∧
        (∀ x (q : DirectionSphere E), ‖f (x,q)‖≤1) ∧
        (∀ x (w:E), ‖w‖=1 → ∀ j≤J, ‖iteratedFDeriv ℝ j (fun q => f (x,q)) w‖≤Wjet^j) := by
  obtain ⟨Cmask,hCmask,Camp,hCamp,HC⟩ := bCanonicalCarrier_budget (E:=E) (H:=H) (d:=d)
    d' J mOrder η hη hηc L e T he ho hsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,?_⟩
  intro F N n s w₀ b o C a Fcoord m hm hmB hdesc word hword Wnorm Wjet Dscale hDscale hWn hWn₁ hWj hWj₁ hr ex hex ξ amp hamp
  let W := min Wnorm Wjet
  have hW : 1≤W := le_min hWn₁ hWj₁
  have hWb : max 1 (s.card:ℝ)*Cmask*Dscale≤W := le_min hWn hWj
  let r := (W/Wnorm)^word.length
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hr1 : r≤1 := by
    dsimp [r]
    exact pow_le_one₀ (by positivity) ((div_le_one₀ (zero_lt_one.trans_le hWn₁)).mpr (min_le_left _ _))
  let f := bCanonicalCarrier F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp
  obtain ⟨hM,hS,hB,hJ⟩ := HC F N n s w₀ b o C a Fcoord m hm hmB hdesc word hword W Dscale hDscale hWb hW hr ex hex ξ amp hamp
  rw [bCanonicalCarrier_rescale_persistent F N n s w₀ b o C a Fcoord m η L e T word
    (zero_lt_one.trans_le hWn₁) (zero_lt_one.trans_le hW) ex ξ amp]
  change Measurable (fun z=>r • f z) ∧ (∀ x,ContDiff ℝ ∞ (fun q=>r • f (x,q))) ∧
    (∀ x (q:DirectionSphere E),‖r • f (x,q)‖≤1) ∧
    (∀ x (w:E),‖w‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun q=>r • f (x,q)) w‖≤Wjet^j)
  refine ⟨measurable_const.smul hM,fun x=>(hS x).const_smul _,?_,?_⟩
  · intro x q
    refine (norm_smul_le r (f (x,q))).trans ?_
    rw [Real.norm_eq_abs,abs_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans (hB x q)
  · intro x w hw j hj
    rw [iteratedFDeriv_const_smul_apply' ((hS x).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    refine (norm_smul_le r (iteratedFDeriv ℝ j (fun q=>f (x,q)) w)).trans ?_
    rw [Real.norm_eq_abs,abs_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans
      ((hJ x w hw j hj).trans (pow_le_pow_left₀ (zero_le_one.trans hW) (min_le_right _ _) _))
end
end Falconer
