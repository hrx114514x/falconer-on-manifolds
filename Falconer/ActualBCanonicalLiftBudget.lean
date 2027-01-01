import Falconer.ActualBCanonicalLiftCert
import Falconer.ActualShellLiftCompositionJets
import Falconer.ActualShellGraphCarrierJets
import Falconer.ActualAnchoredAngularJets

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {d : ℕ}

/-- Smooth compact angular cutoff and the actual axial chart give a
globally smooth and jointly measurable normalized sphere lift. -/
theorem shellActualSphereLift_measurable_smooth
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1})
    (word : List (Fin (Module.finrank ℝ V))) (a : E×E→ℂ)
    (ha : Measurable a) (hs : ∀ x, ContDiff ℝ ∞ (fun q => a (x,q))) (W : ℝ) :
    Measurable (shellActualSphereLift η L e T word a W) ∧
      ∀ x, ContDiff ℝ ∞ (fun q => shellActualSphereLift η L e T word a W (x,q)) := by
  let f : E×V→ℂ := fun z => a (z.1,gnomonicChart e T z.2)
  have hf : Measurable f := ha.comp
    (measurable_fst.prodMk ((gnomonicChart_contDiff e T).continuous.measurable.comp measurable_snd))
  have hfs (x : E) : ContDiff ℝ ∞ (fun θ => f (x,θ)) := (hs x).comp (gnomonicChart_contDiff e T)
  constructor
  · exact (hη.continuous.measurable.comp measurable_snd).smul
      ((measurable_fiber_normalizedWord (fun k => stdOrthonormalBasis ℝ V k) f hf hfs word W).comp
        (measurable_fst.prodMk ((shellAxialInverse_measurable L).comp measurable_snd)))
  · intro x
    obtain ⟨γ,hγ,hge⟩ := shellAxialInverse_compact_extension η hηc L hsupp
    let g := normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) word (fun θ => f (x,θ)) W
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_directionalWord _ (fun _ => contDiff_const) word _ (hfs x)).div_const _
    have heq : (fun w => shellActualSphereLift η L e T word a W (x,w)) =
        fun w => η w • g (γ w) := by
      funext w
      change η w • g (shellAxialInverse L w) = _
      by_cases hw : w∈tsupport η
      · rw [hge hw]
      · have hz : η w=0 := by by_contra h; exact hw (subset_closure h)
        simp [hz]
    rw [heq]
    exact hη.smul (hg.comp hγ)

theorem bCanonicalAnchoredSymbol_uniform_jets [Nontrivial E]
    (d' N : ℕ) [Fact (Module.finrank ℝ E=d'+1)] :
    ∃ C≥(1:ℝ), ∀ (Nleaf:ℕ) (F : FullAnchorTests (MaskDescriptor×BCanonicalAnchor d Nleaf) E) (n : ℕ) (s : Finset MaskDescriptor)
      (w₀ : DirectionSphere E) (anchor : MaskDescriptor→E→BCanonicalAnchor d Nleaf) (m : E→ℂ)
      (hm : ∀ x, ‖m x‖≤1) (W : ℝ), 1≤W →
      (∀ i∈s, ∀ k, F.radius (i,k)≤1/2 ∧ (F.radius (i,k))⁻¹≤W) →
      ∀ x (w : DirectionSphere E) j, j≤N →
      ‖iteratedFDeriv ℝ j (fun q => anchoredAngularSymbol F n s w₀ anchor m (x,q)) (w:E)‖≤
        ((max 1 (s.card:ℝ))*C*W)^j := by
  classical
  choose D hD H using fun j => fixedVolumeDirectionMask_uniform_jets (V:=E) d' j
  let C := 1+∑ j∈Finset.range (N+1),D j
  have hC : 1≤C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (s:=Finset.range (N+1)) (fun j _ => hD j)]
  refine ⟨C,hC,?_⟩
  intro Nleaf F n s w₀ anchor m hm W hW hr x w j hj
  let f := fun i => F.mask n (i,anchor i x) w₀
  let q := fun v:E => ∏ i∈s, f i v
  have hq : ContDiff ℝ ∞ q := contDiff_prod (fun i hi => F.mask_smooth n (i,anchor i x) w₀)
  have hvalue (i) (hi : i∈s) : ‖f i (w:E)‖≤1 := by
    have h := F.mask_bounds n (i,anchor i x) w₀ w
    exact by simpa [Real.norm_eq_abs,abs_of_nonneg h.1,f] using h.2
  have hjet (i) (hi : i∈s) (k) (hk : k≤j) (hkp : 0<k) :
      ‖iteratedFDeriv ℝ k (f i) (w:E)‖≤C*W^k := by
    have hDk : D k≤C := by
      have hs := Finset.single_le_sum (f:=D) (fun j _ => hD j) (Finset.mem_range.mpr (show k<N+1 by omega))
      dsimp [C]
      linarith
    exact (H k _ _ (F.radius_pos (i,anchor i x)) (hr i hi _).1 w₀ w).trans
      (mul_le_mul hDk (pow_le_pow_left₀ (inv_nonneg.mpr (F.radius_pos (i,anchor i x)).le) (hr i hi _).2 _)
        (pow_nonneg (inv_nonneg.mpr (F.radius_pos (i,anchor i x)).le) _) (zero_le_one.trans hC))
  have hqJ := maskProduct_polynomialCount s f (fun i _ => F.mask_smooth n (i,anchor i x) w₀)
    hC (by linarith : 0≤W) (w:E) j hvalue hjet
  have hqC : ContDiff ℝ ∞ (fun v => ((q v:ℝ):ℂ)) := Complex.ofRealCLM.contDiff.comp hq
  change ‖iteratedFDeriv ℝ j (fun v => m x • ((q v:ℝ):ℂ)) (w:E)‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hqC.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine (norm_smul_le (m x) (iteratedFDeriv ℝ j (fun v => ((q v:ℝ):ℂ)) (w:E))).trans ?_
  rw [show ‖iteratedFDeriv ℝ j (fun v => ((q v:ℝ):ℂ)) (w:E)‖ = ‖iteratedFDeriv ℝ j q (w:E)‖ from
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hq.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hm x)).trans (hqJ.trans ?_)
  exact pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_right _ _) _

/-- Complete actual B symbol budget for the A-carried word on the
same finite original descriptor list and true physical anchors.
The finite chart amplitude constant is normalized away, and the
angular scale W does not change under transport or conjugation. -/
theorem bCanonicalLiftProfile_budget [Nontrivial E]
    (d' J mOrder : ℕ) [Fact (Module.finrank ℝ E=d'+1)]
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1}) :
    ∃ Cmask≥(1:ℝ), ∃ Camp≥(1:ℝ),
      ∀ {S : Set E} (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
      (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
      (hm : Measurable m) (hmB : ∀ x, ‖m x‖≤1)
      (hdesc : ∀ D∈s,D.1≤N)
      (word : List (Fin (Module.finrank ℝ V))) (hword : word.length ≤ mOrder)
      (W Dscale : ℝ) (hDscale : 1≤Dscale)
      (hW : (max 1 (s.card:ℝ))*Cmask*Dscale≤W) (hW₁ : 1≤W)
      (hr : ∀ D∈s, ∀ k : BCanonicalAnchor d N,
        F.radius (D,k.val)≤1/2 ∧ (F.radius (D,k.val))⁻¹≤Dscale)
      (ex : E→H) (hex : Measurable ex) (ξ : H) (amp : ℝ) (hamp : Camp≤amp),
        let f := bCanonicalLiftProfile (S:=S) F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp
        Measurable (fun z : E×S => f z.1 z.2) ∧
        (∀ x, ContDiff ℝ ∞ (fun q => f q x)) ∧
        (∀ q : DirectionSphere E,∀ x, ‖f q x‖≤1) ∧
        (∀ (x:S) (w:E), ‖w‖=1 → ∀ j≤J, ‖iteratedFDeriv ℝ j (fun q => f q x) w‖≤W^j) := by
  classical
  obtain ⟨Cmask,hCmask,Hmask⟩ := bCanonicalAnchoredSymbol_uniform_jets (E:=E) (d:=d) d' (J+mOrder)
  obtain ⟨Clift,hClift,Hlift⟩ := shellActualSphereLift_jet_budget η hη hηc L e T he ho hsupp J mOrder
  let Camp := max 1 Clift
  refine ⟨Cmask,hCmask,Camp,le_max_left _ _,?_⟩
  intro S F N n s w₀ b o C a Fcoord m hm hmB hdesc word hword W Dscale hDscale hW hW₁ hr ex hex ξ amp hamp
  dsimp only
  let anc := fun D z => bCanonicalAmbientAnchor b o C N D (a • Fcoord z)
  let sym := anchoredAngularSymbol (F.toBAnchor N) n s w₀ anc m
  let lift := shellActualSphereLift η L e T word sym W
  have hA (D : MaskDescriptor) (hD : D∈s) (k : BCanonicalAnchor d N) :
      MeasurableSet {x | anc D x=k} :=
    (bCanonicalAmbientAnchor_fibre_measurable b o C N D (hdesc D hD) k).preimage
      (measurable_const.smul Fcoord.measurable)
  have hSym : Measurable sym := anchoredAngularSymbol_measurable (F.toBAnchor N) n s w₀ anc m hm hA
  have hSymS (x : E) : ContDiff ℝ ∞ (fun q => sym (x,q)) :=
    anchoredAngularSymbol_smooth (F.toBAnchor N) n s w₀ anc m x
  have hSymJ (x w : E) (hw : ‖w‖=1) (j : ℕ) (hj : j≤J+mOrder) :
      ‖iteratedFDeriv ℝ j (fun q => sym (x,q)) w‖≤1*W^j := by
    rw [one_mul]
    let w' : DirectionSphere E := ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩
    have HH := Hmask N (F.toBAnchor N) n s w₀ anc m hmB Dscale hDscale hr x w' j hj
    exact HH.trans (pow_le_pow_left₀ (by positivity) hW _)
  obtain ⟨hLiftM,hLiftS⟩ := shellActualSphereLift_measurable_smooth η hη hηc L e T hsupp word sym hSym hSymS W
  have hLiftJ (x w : E) (j : ℕ) (hj : j≤J) :
      ‖iteratedFDeriv ℝ j (fun q => lift (x,q)) w‖≤amp*W^j := by
    have HH := Hlift word hword sym hSymS hW₁ zero_le_one hSymJ x w j hj
    rw [mul_one] at HH
    exact HH.trans (mul_le_mul_of_nonneg_right ((le_max_right 1 Clift).trans hamp) (by positivity))
  have hAmp : 0<amp := zero_lt_one.trans_le ((le_max_left 1 Clift).trans hamp)
  have hfJ (x : S) (w : E) (j : ℕ) (hj : j≤J) :
      ‖iteratedFDeriv ℝ j (fun q => bCanonicalLiftProfile F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp q x) w‖≤W^j :=
    shellGraphCarrier_normalized_jet ex ξ lift (Fcoord.symm x) (hLiftS _) hAmp j w (hLiftJ _ _ _ hj)
  refine ⟨?_,?_,?_,fun x w hw j hj => hfJ x w j hj⟩
  · change Measurable (fun z : E×S => amp⁻¹ • shellGraphCarrier ex ξ lift (Fcoord.symm z.2,z.1))
    exact measurable_const.smul ((shellGraphCarrier_measurable ex hex ξ lift hLiftM).comp
      ((Fcoord.symm.measurable.comp (measurable_subtype_coe.comp measurable_snd)).prodMk measurable_fst))
  · intro x
    change ContDiff ℝ ∞ (fun q => amp⁻¹ • shellGraphCarrier ex ξ lift (Fcoord.symm x,q))
    exact (shellGraphCarrier_angular_smooth ex ξ lift (Fcoord.symm x) (hLiftS _)).const_smul _
  · intro q x
    simpa only [norm_iteratedFDeriv_zero,pow_zero] using hfJ x q 0 (Nat.zero_le J)
end
end Falconer
