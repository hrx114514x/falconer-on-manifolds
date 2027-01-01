import Falconer.RenActualBushGramBridge
import Falconer.RenAffinePlateSum

/-! Apply the original affine-plate incidence count to the same finite
graph-tag edge relation used in the bush and Kakeya arguments. The
occupied-address injection and physical bounded line-parameter witness
are actual, not additional combinatorial hypotheses. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

variable {d : ℕ}

def renBushStdFrame (d : ℕ) : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d) :=
  EuclideanSpace.basisFun (Fin d) ℝ

/-- The center address in the untranslated mesh differs from its
original translated integer label by one fixed additive address. -/
theorem renBushStdCenter_addr (o : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (p : Fin d → ℤ) :
    renBSGAddr δ (fun i => renBushPhysicalCenter (renBushStdFrame d) o δ p i) =
      fun i => ⌊o i/δ⌋+p i := by
  funext i
  have hcoord : renBushPhysicalCenter (renBushStdFrame d) o δ p i =
      RenGraphNetTube.gridPoint o δ p i := by
    have h := renGraphLift_coord (renBushStdFrame d) (RenGraphNetTube.gridPoint o δ p) i
    simpa [renBushPhysicalCenter,renBushStdFrame,EuclideanSpace.basisFun_repr] using h
  rw [show renBSGAddr δ (fun i => renBushPhysicalCenter (renBushStdFrame d) o δ p i) i =
    ⌊renBushPhysicalCenter (renBushStdFrame d) o δ p i/δ⌋ by rfl,hcoord]
  unfold RenGraphNetTube.gridPoint
  rw [show (o i+δ*(p i:ℝ))/δ = o i/δ+(p i:ℝ) by field_simp [hδ.ne'] <;> ring]
  exact Int.floor_add_intCast _ _

theorem renBushStdCenter_addr_injective (o : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (fun p : Fin d → ℤ =>
      renBSGAddr δ (fun i => renBushPhysicalCenter (renBushStdFrame d) o δ p i)) := by
  intro p q hh
  change renBSGAddr δ (fun i => renBushPhysicalCenter (renBushStdFrame d) o δ p i) =
    renBSGAddr δ (fun i => renBushPhysicalCenter (renBushStdFrame d) o δ q i) at hh
  rw [renBushStdCenter_addr o hδ p,renBushStdCenter_addr o hδ q] at hh
  funext i
  have h := congrFun hh i
  exact add_left_cancel h

/-- Translate the line anchor along its actual axis to the canonical
perpendicular point, without changing the physical tube. -/
def RenGraphNetTube.physicalPerpAnchor
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (δ : ℝ) (t : RenGraphNetTube d) : RenKakeyaSpace d :=
    renPerpendicular (t.physicalAxis b δ) (t.physicalAnchor b δ)

theorem renBushGraph_bounded_line_parameter
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d)) (o : Fin d → ℝ)
    (p : Fin d → ℤ) (t : RenGraphNetTube d) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hbound : ‖renBushPhysicalCenter b o δ p‖ ≤ 1)
    (hHit : t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) :
    ∃ s : ℝ, |s| ≤ 1 ∧
      ‖renBushPhysicalCenter b o δ p-(t.physicalPerpAnchor b δ+s • t.physicalAxis b δ)‖ ≤
        (⌈2*(d:ℝ)*C⌉₊:ℝ)*δ := by
  let x := renBushPhysicalCenter b o δ p
  let a := t.physicalAnchor b δ
  let w := t.physicalAxis b δ
  let a' := t.physicalPerpAnchor b δ
  have hw : ‖w‖ = 1 := RenGraphNetTube.physicalAxis_unit b δ t
  have ha' : inner (𝕜:=ℝ) a' w = 0 := renPerpendicular_inner_zero w a hw
  have hh := RenGraphNetTube.physical_hit b δ (C*δ) (by positivity) t _ hHit
  change x ∈ renAnchorTube w a (2*(d:ℝ)*(C*δ)) at hh
  have hh' : x ∈ renAnchorTube w a' (2*(d:ℝ)*(C*δ)) := by
    change x ∈ renAnchorTube w (renPerpendicular w a) _
    rwa [renAnchorTube_canonical_anchor _ _ _ hw]
  refine ⟨inner (𝕜:=ℝ) (x-a') w,?_,?_⟩
  · rw [inner_sub_left,ha',sub_zero]
    exact (abs_real_inner_le_norm x w).trans (by rw [hw,mul_one]; exact hbound)
  · change ‖x-(a'+inner (𝕜:=ℝ) (x-a') w • w)‖ ≤ _
    rw [← sub_sub]
    change ‖renPerpendicular w (x-a')‖ ≤ _
    exact (show ‖renPerpendicular w (x-a')‖ ≤ 2*(d:ℝ)*(C*δ) from hh').trans (by
      have hceil : 2*(d:ℝ)*C ≤ (⌈2*(d:ℝ)*C⌉₊:ℝ) := Nat.le_ceil _
      nlinarith [mul_le_mul_of_nonneg_right hceil hδ.le])

/-- Exact affine-band incidence bound on the original graph relation,
using only the supplied global tube plate law for its actual unit
line segments and bounded original centers. -/
theorem renBushGraph_affine_incidence
    (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (o : Fin d → ℝ)
    {δ C r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hrδ : δ ≤ r) (hC : 0 ≤ C)
    (h : RenKakeyaSpace d) (L : RenKakeyaSpace d →L[ℝ] RenKakeyaSpace d)
    (hL : ‖L‖ ≤ 1) (J : ℕ) (hJ : 1 ≤ r*(2:ℝ)^J)
    (hbound : ∀ p ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ p‖ ≤ 1)
    (hHit : ∀ p ∈ P, ∀ t ∈ T, (p,t) ∈ E →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (K κ : ℝ) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hPlate : ∀ w : ℝ, 0 < w →
      ((renPlateTubeBand T
        (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
        (fun t => t.physicalAxis (renBushStdFrame d) δ)
        ((⌈2*(d:ℝ)*C⌉₊:ℝ)*δ) L h w).card:ℝ) ≤ K*w^κ) :
    let H := ⌈2*(d:ℝ)*C⌉₊
    ((renPlateBandEdges P T E (renBushPhysicalCenter (renBushStdFrame d) o δ) L h r).card:ℝ) ≤
      (renPlateCellConstant d H/δ)*K*((2*(H:ℝ)+3)*r)^κ*(1+(J:ℝ)*(2:ℝ)^κ) := by
  dsimp only
  exact renPlate_affine_incidence hδ hδ1 hrδ P T E
    (renBushPhysicalCenter (renBushStdFrame d) o δ)
    (renBushStdCenter_addr_injective o hδ).injOn
    (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
    (fun t => t.physicalAxis (renBushStdFrame d) δ)
    h L hL (fun t ht => (RenGraphNetTube.physicalAxis_unit _ _ t).le) _ J hJ
    (fun t ht p hp he => renBushGraph_bounded_line_parameter _ o p t hδ hC (hbound p hp) (hHit p hp t ht he))
    K κ hK hκ hκ1 hPlate

end
end Falconer
