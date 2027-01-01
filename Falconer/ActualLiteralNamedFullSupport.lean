import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualBCanonicalLiftBudget
import Falconer.ActualNamedFarSupport
import Falconer.ActualLiteralNamedFarRetained

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d N : ℕ}

theorem ActualLiteralLiftedEndpoint.measurable_smooth
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i : ℕ)
    (L : ActualLiteralLiftedEndpoint E V)
    (hη : ContDiff ℝ ∞ L.cap) (hηc : HasCompactSupport L.cap)
    (hsupp : tsupport L.cap⊆{q | 0<(L.axial.symm q).1})
    (hm : Measurable L.spatial) (hmod : Measurable L.modulation) :
    Measurable (L.symbol ctx a₀ t₀ a i) ∧
      ∀ x, ContDiff ℝ ∞ (fun q=>L.symbol ctx a₀ t₀ a i (x,q)) := by
  have H := shellActualSphereLift_measurable_smooth L.cap hη hηc L.axial L.pole L.tangent hsupp
    L.word (ctx.angularSymbol a₀ t₀ a i L.spatial)
    (ctx.angularSymbol_measurable a₀ t₀ a i L.spatial hm)
    (anchoredAngularSymbol_smooth (ctx.tests.toBAnchor N) i
      (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a) ctx.pole
      (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) L.spatial) L.scale
  unfold ActualLiteralLiftedEndpoint.symbol
  exact ⟨(hmod.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp H.1),
    fun x=>by
      change ContDiff ℝ ∞ (fun q=>L.modulation x * Complex.conjCLE (shellActualSphereLift L.cap L.axial L.pole L.tangent L.word (ctx.angularSymbol a₀ t₀ a i L.spatial) L.scale (x,q)))
      exact contDiff_const.mul (Complex.conjCLE.contDiff.comp (H.2 x))⟩

/-- A true lifted support point of the angular word lies in the
topological support of its original base symbol. The argument uses
a smooth axial extension on the cutoff support and the fact that
every derivative of a zero-neighborhood is zero, so no assumption
that original buffered good sets are closed is necessary. -/
theorem shellActualSphereLift_tsupport_subset_base
    (η : E→ℝ) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hL : ∀ t z, L (t,z)=t • e+T z)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1})
    (word : List (Fin (Module.finrank ℝ V))) (a : E×E→ℂ) (W : ℝ)
    (x w : E) (hw : ‖w‖=1) (ha : ContDiff ℝ ∞ (fun q=>a (x,q)))
    (h : w∈tsupport (fun q=>shellActualSphereLift η L e T word a W (x,q))) :
    w∈tsupport (fun q=>a (x,q)) := by
  obtain ⟨γ,hγ,hge⟩ := shellAxialInverse_compact_extension η hηc L hsupp
  let f := fun v : V=>a (x,gnomonicChart e T v)
  let K := tsupport η ∩ (gnomonicChart e T ∘ γ) ⁻¹' tsupport (fun q=>a (x,q))
  have hK : IsClosed K := isClosed_closure.inter
    (isClosed_closure.preimage ((gnomonicChart_contDiff e T).continuous.comp hγ.continuous))
  have hf : ContDiff ℝ ∞ f := ha.comp (gnomonicChart_contDiff e T)
  have hpre : tsupport f ⊆ (gnomonicChart e T) ⁻¹' tsupport (fun q=>a (x,q)) := by
    apply closure_minimal
    · intro v hv
      exact subset_closure hv
    · exact isClosed_closure.preimage (gnomonicChart_contDiff e T).continuous
  have hLift : tsupport (fun q=>shellActualSphereLift η L e T word a W (x,q))⊆K := by
    apply closure_minimal _ hK
    intro q hq
    have hηq : η q≠0 := fun hz=>hq (by simp [shellActualSphereLift,hz])
    have hηt : q∈tsupport η := subset_closure hηq
    refine ⟨hηt,?_⟩
    have hn : normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) word f W (γ q) ≠ 0 := by
      intro hz
      apply hq
      change η q • normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) word f W (shellAxialInverse L q)=0
      rw [←hge hηt,hz,smul_zero]
    have hF : γ q∈tsupport f := by
      apply Classical.byContradiction
      intro hnF
      have Hzero : iteratedFDeriv ℝ word.length f (γ q)=0 := by
        by_contra! hnJ
        exact hnF (support_iteratedFDeriv_subset (𝕜:=ℝ) word.length hnJ)
      have Hword := directionalWord_const_jet_le
        (fun k=>stdOrthonormalBasis ℝ V k) hf word 0 (γ q)
      rw [zero_add,Hzero,norm_zero,mul_zero,norm_iteratedFDeriv_zero] at Hword
      have hzword := norm_eq_zero.mp (le_antisymm Hword (norm_nonneg _))
      apply hn
      unfold normalizedEndpointWord
      rw [hzword,zero_div]
    exact hpre hF
  have hh := hLift h
  have heq : gnomonicChart e T (γ w)=w := by
    rw [hge hh.1]
    exact shellAxialInverse_right e T he ho L hL w hw (hsupp hh.1)
  have hh' := hh.2
  change gnomonicChart e T (γ w)∈tsupport (fun q=>a (x,q)) at hh'
  rwa [heq] at hh'

theorem ActualLiteralLiftedEndpoint.tsupport_tests
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i : ℕ)
    (L : ActualLiteralLiftedEndpoint E V)
    (hηc : HasCompactSupport L.cap)
    (he : ‖L.pole‖=1) (ho : ∀ z, ⟪L.pole,L.tangent z⟫_ℝ=0)
    (hL : ∀ t z,L.axial (t,z)=t • L.pole+L.tangent z)
    (hsupp : tsupport L.cap⊆{q | 0<(L.axial.symm q).1})
    (x : E) (w : DirectionSphere E)
    (h : (w:E)∈tsupport (fun q=>L.symbol ctx a₀ t₀ a i (x,q))) :
    ∀ j∈actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a,
      w∈(ctx.tests.toBAnchor N).good (i+1) (j,bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N j x) ∧
      -w∈(ctx.tests.toBAnchor N).good (i+1) (j,bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N j x) := by
  unfold ActualLiteralLiftedEndpoint.symbol at h
  have h' : (w:E)∈tsupport (fun q=>shellActualSphereLift L.cap L.axial L.pole L.tangent L.word
      (ctx.angularSymbol a₀ t₀ a i L.spatial) L.scale (x,q)) := by
    apply (show tsupport (fun q=>L.modulation x * star (shellActualSphereLift L.cap L.axial L.pole L.tangent
        L.word (ctx.angularSymbol a₀ t₀ a i L.spatial) L.scale (x,q))) ⊆ _ from ?_) h
    apply closure_minimal _ isClosed_closure
    intro q hq
    apply subset_closure
    intro hz
    exact hq (by simp [hz])
  have hbase := shellActualSphereLift_tsupport_subset_base L.cap hηc L.axial L.pole L.tangent he ho hL hsupp
    L.word (ctx.angularSymbol a₀ t₀ a i L.spatial) L.scale x w (mem_sphere_zero_iff_norm.mp w.property)
    (anchoredAngularSymbol_smooth (ctx.tests.toBAnchor N) i
      (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a) ctx.pole
      (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) L.spatial x) h'
  exact anchoredAngularSymbol_tsupport_tests (ctx.tests.toBAnchor N) i
    (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a) ctx.pole w
    (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) L.spatial x hbase


/-- The signed stationary support for lifted angular states still
certifies the genuine child original D relation, with the same
buffer index and original anchors. -/
theorem actualLiteralLiftedFar_support_relation_signed
    (ctx : ActualLiteralNamedContext E d N) (P Q : List (Fin d→Bool))
    (a₀ t₀ a b v i : ℕ) (hq : 0<ctx.q) (ha₀ : a₀≤a) (hab : a<b) (hvt : v≤t₀)
    (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
    (hc₁ : HasCompactSupport u₁.cap) (hc₂ : HasCompactSupport u₂.cap)
    (he₁ : ‖u₁.pole‖=1) (he₂ : ‖u₂.pole‖=1)
    (ho₁ : ∀ z, ⟪u₁.pole,u₁.tangent z⟫_ℝ=0) (ho₂ : ∀ z, ⟪u₂.pole,u₂.tangent z⟫_ℝ=0)
    (hL₁ : ∀ t z,u₁.axial (t,z)=t • u₁.pole+u₁.tangent z)
    (hL₂ : ∀ t z,u₂.axial (t,z)=t • u₂.pole+u₂.tangent z)
    (hs₁ : tsupport u₁.cap⊆{q | 0<(u₁.axial.symm q).1})
    (hs₂ : tsupport u₂.cap⊆{q | 0<(u₂.axial.symm q).1})
    (xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q) :
    let amp := fun w : E=>u₁.symbol ctx a₀ t₀ a i (xy.1,w)*conj (u₂.symbol ctx a₀ t₀ a i (xy.2,w))
    (ctx.directionOn P Q xy:E)∈tsupport amp ∨ (-ctx.directionOn P Q xy:E)∈tsupport amp →
      xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N)
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q) := by
  dsimp only
  let F := ctx.tests
  let anchor := bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N
  let amp := fun w : E=>u₁.symbol ctx a₀ t₀ a i (xy.1,w)*conj (u₂.symbol ctx a₀ t₀ a i (xy.2,w))
  have H (θ : DirectionSphere E) (h : (θ:E)∈tsupport amp) :
      ∀ desc∈listedMaskDescriptors ctx.profile ctx.q N b v,
      (θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube P N xy.1).val.take desc.1) ∧
        -θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube P N xy.1).val.take desc.1)) ∧
      (θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N xy.2).val.take desc.1) ∧
        -θ∈F.good (i+1) (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N xy.2).val.take desc.1)) := by
    have hx : (θ:E)∈tsupport (fun w=>u₁.symbol ctx a₀ t₀ a i (xy.1,w)) := tsupport_mul_subset_left h
    have hy : (θ:E)∈tsupport (fun w=>u₂.symbol ctx a₀ t₀ a i (xy.2,w)) := by
      rw [←far_tsupport_conj]
      exact tsupport_mul_subset_right h
    intro desc hd
    have hs := actualNamedFar_child_descriptors_active ctx.profile hq ha₀ hab hvt hd
    have hx' := u₁.tsupport_tests ctx a₀ t₀ a i hc₁ he₁ ho₁ hL₁ hs₁ xy.1 θ hx desc hs
    have hy' := u₂.tsupport_tests ctx a₀ t₀ a i hc₂ he₂ ho₂ hL₂ hs₂ xy.2 θ hy desc hs
    have hAx : (anchor desc (xy.1:E)).val=(suffixParentLeaf ctx.basis ctx.origin ctx.cube P N xy.1).val.take desc.1 := by
      dsimp [anchor,bCanonicalAmbientAnchor]
      rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
    have hAy : (anchor desc (xy.2:E)).val=(suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N xy.2).val.take desc.1 := by
      dsimp [anchor,bCanonicalAmbientAnchor]
      rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
    change θ∈F.good (i+1) (desc,(anchor desc (xy.1:E)).val) ∧
      -θ∈F.good (i+1) (desc,(anchor desc (xy.1:E)).val) at hx'
    change θ∈F.good (i+1) (desc,(anchor desc (xy.2:E)).val) ∧
      -θ∈F.good (i+1) (desc,(anchor desc (xy.2:E)).val) at hy'
    exact ⟨hAx ▸ hx',hAy ▸ hy'⟩
  intro h desc hd
  rcases h with h|h
  · have J := H (ctx.directionOn P Q xy) h desc hd
    exact ⟨J.1.1,J.2.1⟩
  · have J := H (-ctx.directionOn P Q xy) h desc hd
    simpa only [neg_neg] using And.intro J.1.2 J.2.2


end
end Falconer
