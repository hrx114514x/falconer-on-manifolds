import Falconer.ActualSuffixPhysicalDepthState
import Falconer.ActualNearShellCells

open Set Metric
open scoped BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- Physical original coordinate cube in the same orthonormal chart. -/
def suffixPhysicalCube (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) : Set E :=
  nearShellCoordinates b o ⁻¹' C.carrier

/-- Actual midpoint of the original half-open cube, in that chart. -/
def suffixPhysicalCentre (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) : E :=
  o+b.repr.symm ((EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun i => C.origin i+C.side/2))

theorem suffixPhysicalCentre_coord (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (i : Fin d) :
    nearShellCoordinates b o (suffixPhysicalCentre b o C) i=C.origin i+C.side/2 := by
  unfold nearShellCoordinates suffixPhysicalCentre
  rw [add_sub_cancel_left,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem suffixPhysicalCentre_mem (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) :
    suffixPhysicalCentre b o C∈suffixPhysicalCube b o C := by
  intro i
  rw [suffixPhysicalCentre_coord]
  constructor <;> linarith [C.pos]

/-- Original half-open cell diameter in the actual Hilbert norm. -/
theorem suffixPhysicalCube_diam (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) {x y : E} (hx : x∈suffixPhysicalCube b o C)
    (hy : y∈suffixPhysicalCube b o C) :
    dist x y≤Real.sqrt d*C.side := by
  have hcoord (i : Fin d) : ‖b.repr (x-y) i‖≤C.side := by
    have h : b.repr (x-y) i=nearShellCoordinates b o x i-nearShellCoordinates b o y i := by
      simp [nearShellCoordinates,map_sub] <;> ring
    rw [h,Real.norm_eq_abs,abs_le]
    have Hx := hx i
    have Hy := hy i
    constructor <;> linarith [Hx.1,Hx.2,Hy.1,Hy.2]
  rw [dist_eq_norm,← b.repr.norm_map (x-y),EuclideanSpace.norm_eq]
  have HS : (∑ i, ‖b.repr (x-y) i‖^2) ≤ (d:ℝ)*C.side^2 := by
    calc
      _ ≤ ∑ _i : Fin d, C.side^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ Real.sqrt ((d:ℝ)*C.side^2) := Real.sqrt_le_sqrt HS
    _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq C.pos.le]

/-- Every actual depth-p original subcell with a given finest leaf
prefix belongs to its corresponding coordinate half-open cube. -/
theorem suffixPhysicalCube_prefix
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    {N : ℕ} (l : FrostmanCube.GridLeaf d N) (p : ℕ)
    {x:E} (hx : x∈suffixPhysicalCube b o (C.descend l.val)) :
    x∈suffixPhysicalCube b o (C.descend (l.val.take p)) :=
  C.descend_take_subset l.val p hx

/-- Actual physical geometry of two separated parent descendants.
The midpoint is in the actual second descendant cube. A single fixed
constant controls both witness distances and all cell-center bounds. -/
theorem suffixPhysicalCellGeometry_of_cubes
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (Z X Y : Set E)
    (C₁ C₂ : FrostmanCube d) (a p : ℕ) (sep base : ℝ)
    (hbase : 0<base) (hsep : 0<sep)
    (hside₁ : C₁.side=base*(2:ℝ)^(-(p:ℝ))) (hside₂ : C₂.side=base*(2:ℝ)^(-(p:ℝ)))
    (hX : X⊆suffixPhysicalCube b o C₁) (hY : Y⊆suffixPhysicalCube b o C₂)
    (hZ₁ : suffixPhysicalCube b o C₁⊆Z) (hZ₂ : suffixPhysicalCube b o C₂⊆Z)
    (hseparated : ∀ x∈suffixPhysicalCube b o C₁, ∀ y∈suffixPhysicalCube b o C₂,
      sep*(2:ℝ)^(-(a:ℝ))≤dist y x)
    (x₀ y₀ : E) (hx₀ : x₀∈X) (hy₀ : y₀∈Y) :
    SuffixPhysicalCellGeometry Z X Y a p sep (2*(Real.sqrt d+1)*base)
      x₀ y₀ (suffixPhysicalCentre b o C₂) := by
  let z := suffixPhysicalCentre b o C₂
  have hz := suffixPhysicalCentre_mem b o C₂
  have hpos : 0<sep*(2:ℝ)^(-(a:ℝ)) := by positivity
  have Hne : ∀ x∈suffixPhysicalCube b o C₁, ∀ y∈suffixPhysicalCube b o C₂, x≠y := by
    intro x hx y hy he
    have H := hseparated x hx y hy
    rw [he,dist_self] at H
    exact (not_le_of_gt hpos) H
  have bound₁ : ∀ x∈X, dist x x₀≤Real.sqrt d*(base*(2:ℝ)^(-(p:ℝ))) := by
    intro x hx
    simpa only [hside₁] using suffixPhysicalCube_diam b o C₁ (hX hx) (hX hx₀)
  have bound₂ : ∀ y∈Y, dist y y₀≤Real.sqrt d*(base*(2:ℝ)^(-(p:ℝ))) := by
    intro y hy
    simpa only [hside₂] using suffixPhysicalCube_diam b o C₂ (hY hy) (hY hy₀)
  have bound₃ : dist z y₀≤Real.sqrt d*(base*(2:ℝ)^(-(p:ℝ))) := by
    simpa only [hside₂] using suffixPhysicalCube_diam b o C₂ hz (hY hy₀)
  have bound₄ : ∀ y∈Y, dist z y≤Real.sqrt d*(base*(2:ℝ)^(-(p:ℝ))) := by
    intro y hy
    simpa only [hside₂] using suffixPhysicalCube_diam b o C₂ hz (hY hy)
  refine ⟨hX.trans hZ₁,hY.trans hZ₂,hZ₁ (hX hx₀),hZ₂ (hY hy₀),hZ₂ hz,
    hseparated _ (hX hx₀) _ (hY hy₀),fun x hx y hy => Hne _ (hX hx) _ (hY hy),
    fun x hx => Hne _ (hX hx) _ hz,?_,?_,?_⟩
  · intro x hx y hy
    nlinarith [bound₁ x hx,bound₂ y hy,show 0≤base*(2:ℝ)^(-(p:ℝ)) by positivity]
  · intro x hx
    nlinarith [bound₁ x hx,bound₃,show 0≤base*(2:ℝ)^(-(p:ℝ)) by positivity]
  · intro y hy
    have H := bound₄ y hy
    nlinarith [Real.sqrt_nonneg (d:ℝ),show 0≤base*(2:ℝ)^(-(p:ℝ)) by positivity]
end
end Falconer
