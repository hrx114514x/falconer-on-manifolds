import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualOuterPhysicalEndpointMask
import Falconer.ActualParallelFibrePayment
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N:ℕ}

/-- Every literal listed descriptor has a valid original interval,
including the extra non-originating parallel descriptor. -/
theorem actualLiteral_outer_descriptor_span (A:ℕ→ℝ) {q c:ℕ} (hq:0<q)
    (hc4:4*c≤N) (D:MaskDescriptor) (hD:D∈outerMaskDescriptors A q N c) :
    D.1≤N ∧ D.2.1≤D.1 ∧ (D.2.2=true→D.1+D.2.1≤N) := by
  rcases Finset.mem_insert.mp hD with h|h
  · subst D
    simp
    omega
  · obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff A q N c N D).mp h
    have H := descriptor_origin_span hq ho.1
    omega

/-- The canonical ambient lookup of every point in the genuine class
is one of its genuine occupied prefixes. -/
theorem actualLiteral_ambient_anchor_occupied
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (leaves:Finset (FrostmanCube.GridLeaf d N)) (p:ℕ) (hp:p≤N)
    (x:E) (hx:x∈literalCanonicalClassSupport b o C leaves) :
    (bCanonicalAmbientLeaf b o C N x).val.take p∈bCanonicalOccupiedPrefixes leaves p := by
  obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hx
  have he : (bCanonicalAmbientLeaf b o C N x).val=l.val :=
    C.descend_eq_of_mem _ _
      (by rw [(bCanonicalAmbientLeaf b o C N x).property,l.property])
      (bCanonicalAmbientLeaf_mem b o C N x (C.descend_subset l.val hxl)) hxl
  rw [he]
  exact Finset.mem_image.mpr ⟨l,hl,rfl⟩

/-- Both actual original ambient angular laws retain the prepared
radial cap bound at every ambient centre, not only on the sphere. -/
theorem actualLiteral_prepared_ambient_caps
    (μ ν:Measure E) (G:Set (E×E)) (hG:MeasurableSet G)
    (w:E×E→DirectionSphere E) (hw:Measurable w) (N:ℕ) (S σ:ℝ)
    (hcap:radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) G S σ N) :
    let R := (2:ℝ)^N
    (∀ x u r, R⁻¹ ≤ r → r ≤ 1 →
      ((originalSphereFibre ν G w x).map ((↑):DirectionSphere E→E)) (closedBall u r)≤ENNReal.ofReal (R^σ*r^S)) ∧
    (∀ y u r, R⁻¹ ≤ r → r ≤ 1 →
      ((originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) y).map ((↑):DirectionSphere E→E))
        (closedBall u r)≤ENNReal.ofReal (R^σ*r^S)) := by
  let R := (2:ℝ)^N
  have hr : radialDepthRadius N = R⁻¹ := by
    unfold radialDepthRadius R
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  have he : (2:ℝ)^(σ*(N:ℝ))=R^σ := by
    unfold R
    rw [←Real.rpow_natCast (2:ℝ) N,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm]
  dsimp only
  constructor
  · intro x u r h₁ h₂
    rw [originalSphereFibre_ambient_cap μ ν G hG w hw x u r,←he]
    exact hcap _ _ (hr.trans_le h₁) h₂
  · intro y u r h₁ h₂
    rw [originalSphereFibre_ambient_cap ν μ (Prod.swap ⁻¹' G) (measurable_swap hG)
      (fun p=>w p.swap) (hw.comp measurable_swap) y u r,←he]
    have hh := hcap (Sum.inr (y,u)) r (hr.trans_le h₁) h₂
    exact hh
end
end Falconer
