import Falconer.ActualOuterPhysicalEndpointMask
import Falconer.ActualLiteralNamedFullHighBase
import Falconer.ActualBCanonicalReachedBudget
import Falconer.ActualLiteralPairAdmissible
open Set MeasureTheory Metric
open scoped ContDiff ENNReal BigOperators InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- The exact outer physical mask is the original outer anchored
product with the original root indicator and given spatial multiplier. -/
theorem actualLiteralOuterMask_eq (ctx : ActualLiteralNamedContext E d N) (c i : ℕ) (m : E→ℂ) :
    (fun z:E×E=>m z.1*(actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube
      ctx.profile ctx.q c i ctx.tests ctx.pole z:ℂ)) =
      anchoredAngularSymbol (ctx.tests.toBAnchor N) i (outerMaskDescriptors ctx.profile ctx.q N c)
        ctx.pole (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N)
        (fun x=>m x*ctx.rootSpatial x) := by
  funext z
  by_cases hx : z.1∈suffixPhysicalCube ctx.basis ctx.origin ctx.cube
  · let x : SuffixParent ctx.basis ctx.origin ctx.cube [] := ⟨z.1,hx⟩
    have H := actualOuterPhysicalEndpointMask_parent ctx.basis ctx.origin ctx.cube [] ctx.profile ctx.q c i ctx.tests ctx.pole x z.2 (N:=N)
    change actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile ctx.q c i ctx.tests ctx.pole z =
      ∏ desc∈outerMaskDescriptors ctx.profile ctx.q N c,ctx.tests.mask i
        (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube [] N x).val.take desc.1) ctx.pole z.2 at H
    rw [H]
    unfold anchoredAngularSymbol ActualLiteralNamedContext.rootSpatial
    dsimp only
    rw [if_pos hx,mul_one]
    congr 1
    apply congrArg Complex.ofReal
    apply Finset.prod_congr rfl
    intro D hD
    have hA : (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z.1).val=
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube [] N x).val.take D.1 := by
      unfold bCanonicalAmbientAnchor
      rw [bCanonicalAnchor_val]
      exact congrArg (fun l:FrostmanCube.GridLeaf d N=>l.val.take D.1)
        (suffixParentLeaf_eq_ambient ctx.basis ctx.origin ctx.cube [] N x)
    change ctx.tests.mask i (D,(suffixParentLeaf ctx.basis ctx.origin ctx.cube [] N x).val.take D.1) ctx.pole z.2 =
      ctx.tests.mask i (D,(bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z.1).val) ctx.pole z.2
    rw [hA]
  · have he : actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile ctx.q c i ctx.tests ctx.pole z=0 := by
      unfold actualOuterPhysicalEndpointMask
      exact Finset.sum_eq_zero fun l _=>if_neg (fun h=>hx (ctx.cube.descend_subset l.val h))
    unfold anchoredAngularSymbol ActualLiteralNamedContext.rootSpatial
    dsimp only
    rw [he,if_neg hx]
    push_cast
    simp

/-- The outer lifted endpoint keeps its actual cap/word/normalizer
and purely spatial carrier, but uses the one extra [0,c] test. -/
def actualLiteralOuterLiftSymbol (ctx : ActualLiteralNamedContext E d N) (c i : ℕ)
    (u : ActualLiteralLiftedEndpoint E V) : E×E→ℂ :=
  fun z=>u.modulation z.1*star (shellActualSphereLift u.cap u.axial u.pole u.tangent u.word
    (anchoredAngularSymbol (ctx.tests.toBAnchor N) i (outerMaskDescriptors ctx.profile ctx.q N c)
      ctx.pole (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) u.spatial) u.scale z)

def actualLiteralOuterReachedCoeff (ctx : ActualLiteralNamedContext E d N) (c i : ℕ)
    (P : List (Fin d→Bool)) (u : ActualLiteralLiftedEndpoint E V)
    (j : Fin (endpointWordSplits u.word).length) (q : E) : ℂ :=
  star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits u.word)[j]).1
    (fun v=>bCanonicalReachedCoeff ctx.tests N i {(c,c,false)} ctx.pole ctx.basis ctx.origin ctx.cube
      (suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P)) (gnomonicChart u.pole u.tangent v))
      u.scale (shellAxialInverse u.axial q))

/-- The outer A+B child is exactly an ordered sum of inherited
literal childWord endpoints on the true base interval [c,N].
The extra test [0,c] is a purely angular reached factor constant
on the genuine original depth-c child. -/
theorem actualLiteralOuterLift_reached (ctx : ActualLiteralNamedContext E d N)
    (c i : ℕ) (hq : 0<ctx.q) (hcN : c≤N) (P : List (Fin d→Bool)) (hP : P.length=c)
    (u : ActualLiteralLiftedEndpoint E V) (hW : 0<u.scale)
    (x : E) (hx : x∈SuffixParent ctx.basis ctx.origin ctx.cube P) (q : E) :
    actualLiteralOuterLiftSymbol ctx c i u (x,q)=
      ∑ j : Fin (endpointWordSplits u.word).length,
        actualLiteralOuterReachedCoeff ctx c i P u j q *
          (u.childWord j).symbol ctx c N c i (x,q) := by
  let s := outerMaskDescriptors ctx.profile ctx.q N c
  let r : Finset MaskDescriptor := {(c,c,false)}
  let z₀ := suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P)
  let f := bCanonicalReachedCoeff ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube z₀
  have hnot : (c,c,false)∉listedMaskDescriptors ctx.profile ctx.q N c N := by
    intro hmem
    obtain ⟨b',u',hb',hu',ho',_⟩ := (mem_listedMaskDescriptors_iff ctx.profile ctx.q N c N (c,c,false)).mp hmem
    have H := descriptor_origin_span hq ho'.1
    have hh := ho'.1.2.2.2.1
    omega
  have hsub : r⊆s := by simp [r,s,outerMaskDescriptors]
  have hRem : s\r=actualNamedActiveDescriptors ctx.profile ctx.q N c N c := by
    rw [actualNamedActiveDescriptors_at_base ctx.profile hq]
    ext D
    simp [s,r,outerMaskDescriptors]
    constructor
    · rintro ⟨hD|hD,hn⟩
      · exact (hn hD).elim
      · exact hD
    · intro hD
      refine ⟨Or.inr hD,?_⟩
      intro hEq
      rw [hEq] at hD
      exact hnot hD
  have hdepth (D:MaskDescriptor) (hD:D∈r) : D.1≤c := by
    have hD' : D=(c,c,false) := Finset.mem_singleton.mp hD
    subst D
    exact le_rfl
  have hfactor (q:E) :
      anchoredAngularSymbol (ctx.tests.toBAnchor N) i s ctx.pole
        (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) u.spatial (x,q)=
        f q*ctx.angularSymbol c N c i u.spatial (x,q) := by
    have H := anchoredAngularSymbol_reached_factor (ctx.tests.toBAnchor N) i s r hsub ctx.pole
      (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) u.spatial
      (SuffixParent ctx.basis ctx.origin ctx.cube P)
      (fun D=>bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z₀)
      (fun D hD y hy=>bCanonicalAmbientAnchor_child_const ctx.basis ctx.origin ctx.cube N c hcN P hP D
        (hdepth D hD) hy (suffixPhysicalCentre_mem ctx.basis ctx.origin _)) x hx q
    rw [hRem] at H
    exact H
  have H := shellActualSphereLift_reached_split u.cap u.axial u.pole u.tangent u.word
    (anchoredAngularSymbol (ctx.tests.toBAnchor N) i s ctx.pole
      (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) u.spatial)
    (ctx.angularSymbol c N c i u.spatial) f x q hfactor
    (bCanonicalReachedCoeff_smooth ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube z₀)
    (anchoredAngularSymbol_smooth (ctx.tests.toBAnchor N) i
      (actualNamedActiveDescriptors ctx.profile ctx.q N c N c) ctx.pole
      (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) u.spatial x) hW
  unfold actualLiteralOuterLiftSymbol ActualLiteralLiftedEndpoint.symbol ActualLiteralLiftedEndpoint.childWord
  rw [H,star_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold actualLiteralOuterReachedCoeff
  simp only [star_mul]
  ring
end
end Falconer
