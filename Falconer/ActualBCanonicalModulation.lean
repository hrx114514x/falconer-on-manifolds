import Falconer.ActualBCanonicalCarrierBudget
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

/-- Complex spatial multiplication passes through an actual
normalized angular derivative word, including arbitrary word order. -/
theorem normalizedEndpointWord_const_complex {I : Type} (axis : I→V) (word : List I)
    (f : V→ℂ) (hf : ContDiff ℝ ∞ f) (c : ℂ) (W : ℝ) (x:V) :
    normalizedEndpointWord axis word (fun v=>c*f v) W x =
      c*normalizedEndpointWord axis word f W x := by
  have hword : ∀ (word : List I),
      directionalWord (fun i _=>axis i) word (fun v=>c*f v) =
        fun v=>c*directionalWord (fun i _=>axis i) word f v := by
    intro w
    induction w with
    | nil => rfl
    | cons i w ih =>
      funext v
      change fderiv ℝ (directionalWord (fun i _=>axis i) w (fun v=>c*f v)) v (axis i)=
        c*fderiv ℝ (directionalWord (fun i _=>axis i) w f) v (axis i)
      rw [ih]
      change fderiv ℝ (fun v=>c • directionalWord (fun i _=>axis i) w f v) v (axis i)=_
      rw [fderiv_const_smul ((contDiff_directionalWord _ (fun _=>contDiff_const) w f hf).differentiable (by simp) v)]
      rfl
  unfold normalizedEndpointWord
  rw [congrFun (hword word) x,mul_div_assoc]

/-- The exact spatial modulation of a lifted symbol can be absorbed
into the ordinary original spatial multiplier without changing
any mask, reached anchor, word or persistent normalizer. -/
theorem bCanonicalLift_spatial_multiplier
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m c : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ) (z:E×E) :
    shellActualSphereLift η L e T word
      (anchoredAngularSymbol (F.toBAnchor N) n s w₀
        (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) (fun x=>c x*m x)) W z =
      c z.1*shellActualSphereLift η L e T word
      (anchoredAngularSymbol (F.toBAnchor N) n s w₀
        (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) m) W z := by
  let f := fun q=>anchoredAngularSymbol (F.toBAnchor N) n s w₀
    (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) m (z.1,gnomonicChart e T q)
  have hf : ContDiff ℝ ∞ f := (anchoredAngularSymbol_smooth (F.toBAnchor N) n s w₀
    (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) m z.1).comp (gnomonicChart_contDiff e T)
  have heq : (fun q=>anchoredAngularSymbol (F.toBAnchor N) n s w₀
    (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) (fun x=>c x*m x) (z.1,gnomonicChart e T q)) =
      fun q=>c z.1*f q := by funext q; simp [f,anchoredAngularSymbol,mul_assoc]
  unfold shellActualSphereLift
  rw [heq,normalizedEndpointWord_const_complex _ _ _ hf]
  simp only [Complex.real_smul]
  ring

/-- Original persistent endpoint form modulation*star(lift active
mask product) is exactly a concrete B carrier with zero Fourier
character and the modulation absorbed into the bounded spatial
factor. This is the literal generalized state used by descent. -/
theorem bCanonicalCarrier_of_modulation
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m c : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ) {amp : ℝ} (hamp : 0<amp) :
    bCanonicalCarrier F N n s w₀ b o C a Fcoord (fun x=>(amp:ℂ)*star (c x)*m x)
      η L e T word W (fun _=>(0:E)) 0 amp =
      fun z=>c z.1*star (shellActualSphereLift η L e T word
        (anchoredAngularSymbol (F.toBAnchor N) n s w₀
          (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) m) W z) := by
  funext z
  unfold bCanonicalCarrier shellGraphCarrier
  rw [bCanonicalLift_spatial_multiplier F N n s w₀ b o C a Fcoord m (fun x=>(amp:ℂ)*star (c x))]
  simp [endpointChar,Complex.real_smul,star_mul,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hamp.ne']
  ring

theorem bCanonicalCarrier_modulation_mul_bound (m c : E→ℂ) {amp:ℝ} (hamp : 0<amp)
    (hm : ∀ x,‖m x‖≤1) (hc : ∀ x,‖c x‖≤amp⁻¹) :
    ∀ x, ‖(amp:ℂ)*star (c x)*m x‖≤1 := by
  intro x
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hamp]
  calc
    _ ≤ amp*amp⁻¹*1 := mul_le_mul (mul_le_mul_of_nonneg_left (hc x) hamp.le) (hm x) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp
end
end Falconer
