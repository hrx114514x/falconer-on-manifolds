import Falconer.ActualChargedClassRemoval
import Falconer.ActualOuterPhysicalEndpointMask
import Falconer.ActualBCanonicalAnchor

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Borel good event for the actual original ambient grid anchor at a
pin and actual common angular parameter. -/
def outerActualAnchorGood {d : ℕ} (N : ℕ) (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (C : FrostmanCube d) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (i : ℕ) (desc : MaskDescriptor) (w : E×E→DirectionSphere E) : Set (E×E) :=
  {p | w p∈F.good i (desc,(bCanonicalAmbientLeaf b o C N p.1).val.take desc.1)}

theorem outerActualAnchorGood_measurable {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (i : ℕ) (desc : MaskDescriptor)
    (hdesc : desc.1≤N) (w : E×E→DirectionSphere E) (hw : Measurable w)
    (hgood : ∀ z,MeasurableSet (F.good i (desc,z))) :
    MeasurableSet (outerActualAnchorGood N b o C F i desc w) := by
  have H : outerActualAnchorGood N b o C F i desc w=
      ⋃ k : BCanonicalAnchor d N,
        {p:E×E | bCanonicalAmbientAnchor b o C N desc p.1=k}∩w⁻¹' (F.good i (desc,k.val)) := by
    ext p
    constructor
    · intro hp
      refine mem_iUnion.mpr ⟨bCanonicalAmbientAnchor b o C N desc p.1,rfl,?_⟩
      change w p∈F.good i (desc,(bCanonicalAmbientAnchor b o C N desc p.1).val)
      simpa only [bCanonicalAmbientAnchor,bCanonicalAnchor_val] using hp
    · intro hp
      obtain ⟨k,hk,hpk⟩ := mem_iUnion.mp hp
      change bCanonicalAmbientAnchor b o C N desc p.1=k at hk
      change w p∈F.good i (desc,k.val) at hpk
      change w p∈F.good i (desc,(bCanonicalAmbientLeaf b o C N p.1).val.take desc.1)
      rw [←bCanonicalAnchor_val desc.1 (bCanonicalAmbientLeaf b o C N p.1)]
      change w p∈F.good i (desc,(bCanonicalAmbientAnchor b o C N desc p.1).val)
      rwa [hk]
  rw [H]
  exact MeasurableSet.iUnion (fun k=>
    ((bCanonicalAmbientAnchor_fibre_measurable b o C N desc hdesc k).preimage measurable_fst).inter
      ((hgood k.val).preimage hw))

/-- Exact actual outer mask value on a pin that passes all the actual
original anchored tests of the indicated endpoint class. -/
theorem actualOuterPhysicalEndpointMask_ambient_plateau {d N : ℕ} [Nontrivial E]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (x : E) (hx : x∈suffixPhysicalCube b o C)
    (z : DirectionSphere E)
    (h : ∀ desc∈outerMaskDescriptors A q N c,z∈F.good i
      (desc,(bCanonicalAmbientLeaf b o C N x).val.take desc.1)) :
    actualOuterPhysicalEndpointMask N b o C A q c i F pole (x,z)=1 := by
  rw [actualOuterPhysicalEndpointMask_leaf N b o C A q c i F pole x z
    (bCanonicalAmbientLeaf b o C N x) (bCanonicalAmbientLeaf_mem b o C N x hx)]
  exact Finset.prod_eq_one (fun desc hd=>F.mask_plateau i _ pole z (h desc hd))

/-- Product of the two actual outer symbols; each profile and cutoff
belongs to the original pair of classes. The same stationary parameter
is used at both endpoints. -/
def actualOuterClassPairMask {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c i : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (p:E×E) : ℝ≥0∞ :=
  ENNReal.ofReal (actualOuterPhysicalEndpointMask N b o C A q c i F pole (p.1,w p))*
    ENNReal.ofReal (actualOuterPhysicalEndpointMask N b o C A' q c i F' pole (p.2,w p))

theorem actualOuterClassPairMask_measurable {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c i : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (hw : Measurable w) :
    Measurable (actualOuterClassPairMask N b o C A A' q c i F F' pole w) := by
  unfold actualOuterClassPairMask
  exact ((actualOuterPhysicalEndpointMask_measurable N b o C A q c i F pole).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp hw))).ennreal_ofReal.mul
    (((actualOuterPhysicalEndpointMask_measurable N b o C A' q c i F' pole).comp
      (measurable_snd.prodMk (measurable_subtype_coe.comp hw))).ennreal_ofReal)

theorem actualOuterClassPairMask_le_one {d : ℕ} (N : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (A A' : ℕ→ℝ) (q c i : ℕ) (F F' : FullAnchorTests (SuffixAnchorIndex d) E)
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (p:E×E) :
    actualOuterClassPairMask N b o C A A' q c i F F' pole w p≤1 := by
  unfold actualOuterClassPairMask
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (actualOuterPhysicalEndpointMask_bounds
    N b o C A q c i F pole p.1 (w p)).2)
    (ENNReal.ofReal_le_ofReal (actualOuterPhysicalEndpointMask_bounds
    N b o C A' q c i F' pole p.2 (w p)).2)).trans_eq (by norm_num)

/-- Original two-sided classwise plateau of the actual outer mask.
The prepared filter S is used only for the bad-fibre estimates; the
resulting exact class masks remain defined on all original endpoints.
No original class measure is conditioned on its good fibre. -/
theorem actual_outer_charged_good_set {d N : ℕ} [Nontrivial E]
    {I J : Type*} (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (I₀ : Finset I) (J₀ : Finset J) (C : I→Set E) (D : J→Set E)
    (hC : ∀ i∈I₀,MeasurableSet (C i)) (hD : ∀ j∈J₀,MeasurableSet (D j))
    (hCsub : ∀ i∈I₀,C i⊆suffixPhysicalCube b o C₀)
    (hDsub : ∀ j∈J₀,D j⊆suffixPhysicalCube b o C₀)
    (hCdis : ∀ i∈I₀,∀ j∈I₀,i≠j→Disjoint (C i) (C j))
    (hDdis : ∀ i∈J₀,∀ j∈J₀,i≠j→Disjoint (D i) (D j))
    (A : I→ℕ→ℝ) (A' : J→ℕ→ℝ) (q : ℕ) (hq : 0<q)
    (c : I→J→ℕ) (hc : ∀ i∈I₀,∀ j∈J₀,4*c i j≤N)
    (F : I→FullAnchorTests (SuffixAnchorIndex d) E)
    (F' : J→FullAnchorTests (SuffixAnchorIndex d) E)
    (hgood : ∀ i∈I₀,∀ idx,MeasurableSet ((F i).good 0 idx))
    (hgood' : ∀ j∈J₀,∀ idx,MeasurableSet ((F' j).good 0 idx))
    (pole : DirectionSphere E) (w : E×E→DirectionSphere E) (hw : Measurable w)
    (S : Set (E×E)) (hS : MeasurableSet S)
    (η η' : ℝ≥0∞)
    (hfib : ∀ i∈I₀,∀ j∈J₀,∀ desc∈outerMaskDescriptors (A i) q N (c i j),∀ x∈C i,
      ν {y | (x,y)∈S ∧ (x,y)∉outerActualAnchorGood N b o C₀ (F i) 0 desc w}≤η)
    (hfib' : ∀ j∈J₀,∀ i∈I₀,∀ desc∈outerMaskDescriptors (A' j) q N (c i j),∀ y∈D j,
      μ {x | (x,y)∈S ∧ (y,x)∉outerActualAnchorGood N b o C₀ (F' j) 0 desc
        (fun p=>w p.swap)}≤η') :
    ∃ G : Set (E×E), MeasurableSet G ∧ G⊆S ∧
      (∀ p∈G,∃ ij∈I₀.product J₀,p∈C ij.1×ˢD ij.2 ∧
        actualOuterClassPairMask N b o C₀ (A ij.1) (A' ij.2) q (c ij.1 ij.2) 0
          (F ij.1) (F' ij.2) pole w p=1) ∧
      (μ.prod ν) (S\G)≤ μ (⋃ i∈I₀,C i)ᶜ+ν (⋃ j∈J₀,D j)ᶜ+
        (J₀.card:ℝ≥0∞)*((N+1)*((N+1)*2)+1:ℕ)*η+
        (I₀.card:ℝ≥0∞)*((N+1)*((N+1)*2)+1:ℕ)*η' := by
  let tests (i:I) (j:J) := outerMaskDescriptors (A i) q N (c i j)
  let tests' (j:J) (i:I) := outerMaskDescriptors (A' j) q N (c i j)
  let bad (i:I) (j:J) (l:MaskDescriptor) := S\outerActualAnchorGood N b o C₀ (F i) 0 l w
  let bad' (j:J) (i:I) (l:MaskDescriptor) := Prod.swap ⁻¹' S\outerActualAnchorGood N b o C₀ (F' j) 0 l
    (fun p=>w p.swap)
  have htest (i:I) (hi:i∈I₀) (j:J) (hj:j∈J₀) (l:MaskDescriptor) (hl:l∈tests i j) :
      l.1≤N :=
    (outerMaskDescriptors_length (A i) hq (by have := hc i hi j hj; omega) (hc i hi j hj) l hl).1
  have htest' (j:J) (hj:j∈J₀) (i:I) (hi:i∈I₀) (l:MaskDescriptor) (hl:l∈tests' j i) :
      l.1≤N :=
    (outerMaskDescriptors_length (A' j) hq (by have := hc i hi j hj; omega) (hc i hi j hj) l hl).1
  have hbad : ∀ i∈I₀,∀ j∈J₀,∀ l∈tests i j,MeasurableSet (bad i j l) :=
    fun i hi j hj l hl=>hS.diff (outerActualAnchorGood_measurable N b o C₀ (F i) 0 l
      (htest i hi j hj l hl) w hw (fun z=>hgood i hi _))
  have hbad' : ∀ j∈J₀,∀ i∈I₀,∀ l∈tests' j i,MeasurableSet (bad' j i l) :=
    fun j hj i hi l hl=>(measurable_swap hS).diff (outerActualAnchorGood_measurable N b o C₀ (F' j) 0 l
      (htest' j hj i hi l hl) _ (hw.comp measurable_swap) (fun z=>hgood' j hj _))
  obtain ⟨G,hG,hGS,hpass,hB⟩ := charged_two_sided_good_set μ ν I₀ J₀ C D hC hD hCdis hDdis
    tests tests' ((N+1)*((N+1)*2)+1) ((N+1)*((N+1)*2)+1)
    (fun i hi j hj=>outerMaskDescriptors_card (A i) q N (c i j))
    (fun j hj i hi=>outerMaskDescriptors_card (A' j) q N (c i j))
    bad bad' hbad hbad' η η' hfib hfib' S hS
  refine ⟨G,hG,hGS,?_,hB⟩
  intro p hp
  obtain ⟨i,hi,j,hj,hpC,hpD,hpass₁,hpass₂⟩ := hpass p hp
  refine ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,⟨hpC,hpD⟩,?_⟩
  unfold actualOuterClassPairMask
  have hx := actualOuterPhysicalEndpointMask_ambient_plateau b o C₀ (A i) q (c i j) 0 (F i)
    pole p.1 (hCsub i hi hpC) (w p) (fun l hl=>by
      by_contra hn
      exact hpass₁ l hl ⟨hGS hp,hn⟩)
  have hy := actualOuterPhysicalEndpointMask_ambient_plateau b o C₀ (A' j) q (c i j) 0 (F' j)
    pole p.2 (hDsub j hj hpD) (w p) (fun l hl=>by
      by_contra hn
      exact hpass₂ l hl ⟨hGS hp,hn⟩)
  rw [hx,hy,ENNReal.ofReal_one,mul_one]

end
end Falconer
