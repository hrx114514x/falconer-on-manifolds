import Falconer.NearDescentGrid
import Falconer.RenBSGDiscretized
import Falconer.IntegratedGraph

/-! Actual measurable half-open grid cells in a Hilbert frame. No
boundary-mass condition is imposed on the original measure. -/
open Set MeasureTheory
open scoped BigOperators
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : ℕ}

def nearShellCoordinates (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (x : E) : Fin d → ℝ :=
  fun i => b.repr (x-o) i

def nearShellAddress (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (h : ℝ) (x : E) : Fin d → ℤ :=
  renBSGAddr h (nearShellCoordinates b o x)

def nearShellCell (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (h : ℝ)
    (X : Set E) (z : Fin d → ℤ) : Set E :=
  X ∩ nearShellAddress b o h ⁻¹' {z}

theorem nearShellCell_measurable (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h) {X : Set E} (hX : MeasurableSet X) (z : Fin d → ℤ) :
    MeasurableSet (nearShellCell b o h X z) := by
  have he : nearShellCell b o h X z =
      X ∩ ⋂ i : Fin d, (fun x : E => b.repr (x-o) i) ⁻¹' Ico ((z i:ℝ)*h) (((z i:ℝ)+1)*h) := by
    ext x
    simp only [nearShellCell, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter]
    rw [nearShellAddress,renBSGAddr_cell hh]
    rfl
  rw [he]
  refine hX.inter (MeasurableSet.iInter fun i => measurableSet_Ico.preimage ?_)
  exact (show Continuous (fun x : E => b.repr (x-o) i) from by fun_prop).measurable

theorem nearShellCell_pairwiseDisjoint (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (h : ℝ) (X : Set E) (s : Finset (Fin d → ℤ)) :
    (↑s : Set (Fin d → ℤ)).PairwiseDisjoint (nearShellCell b o h X) := by
  intro i hi j hj hij
  change Disjoint (nearShellCell b o h X i) (nearShellCell b o h X j)
  rw [Set.disjoint_left]
  intro x hx hy
  have he₁ : nearShellAddress b o h x = i := hx.2
  have he₂ : nearShellAddress b o h x = j := hy.2
  exact hij (he₁.symm.trans he₂)

theorem nearShellAddress_finset (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h) (X : Set E) (M : ℝ)
    (hX : ∀ x ∈ X, ‖x-o‖ ≤ M) :
    ∃ s : Finset (Fin d → ℤ), ∀ z, z ∈ s ↔ ∃ x ∈ X, nearShellAddress b o h x = z := by
  have hB (u : Fin d → ℝ) (hu : u ∈ nearShellCoordinates b o '' X) (i : Fin d) : |u i| ≤ M := by
    obtain ⟨x,hx,rfl⟩ := hu
    have hn := abs_real_inner_le_norm (b i) (x-o)
    rw [b.norm_eq_one,one_mul,← b.repr_apply_apply] at hn
    exact hn.trans (hX _ hx)
  obtain ⟨s,hs⟩ := renBSGAddr_finset hh (nearShellCoordinates b o '' X) M hB
  refine ⟨s,fun z => ?_⟩
  rw [hs]
  constructor
  · rintro ⟨u,⟨x,hx,rfl⟩,hu⟩
    exact ⟨x,hx,hu⟩
  · rintro ⟨x,hx,hu⟩
    exact ⟨nearShellCoordinates b o x,mem_image_of_mem _ hx,hu⟩

theorem nearShellCell_cover (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (h : ℝ) (X : Set E) (s : Finset (Fin d → ℤ))
    (hs : ∀ x ∈ X, nearShellAddress b o h x ∈ s) :
    X = ⋃ z ∈ s, nearShellCell b o h X z := by
  ext x
  constructor
  · intro hx
    exact mem_iUnion₂.mpr ⟨nearShellAddress b o h x, hs x hx, ⟨hx,rfl⟩⟩
  · intro hx
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp hx
    exact hz'.1

/-- The genuine original-measure transform is split exactly into its
half-open grid cell transforms. This includes arbitrary complex
spatial multipliers, and charges all boundaries to exactly one cell. -/
theorem nearShellCell_integral_split (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h) (X : Set E) (hX : MeasurableSet X)
    (s : Finset (Fin d → ℤ)) (hs : ∀ x ∈ X, nearShellAddress b o h x ∈ s)
    (μ : Measure E) (g : E → ℂ) (hg : IntegrableOn g X μ) :
    (∫ x in X, g x ∂μ) = ∑ z ∈ s, ∫ x in nearShellCell b o h X z, g x ∂μ := by
  exact integral_transform_eq_sum_disjoint_cells μ s (nearShellCell b o h X) X g
    (nearShellCell_cover b o h X s hs) (fun z _ => nearShellCell_measurable b o hh hX z)
    (nearShellCell_pairwiseDisjoint b o h X s) (fun z _ => hg.mono_set inter_subset_left)

/-- One half-open cell lies within the actual Euclidean lattice radius
sqrt(d)*h of its origin centre. This converts actual far-label
separation into point separation once C₁ is sufficiently large. -/
theorem nearShellCell_center_bound (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h) (X : Set E) (z : Fin d → ℤ)
    (x : E) (hx : x ∈ nearShellCell b o h X z) :
    dist x (retainedGridCenter b o h z) ≤ Real.sqrt d * h := by
  have hz : nearShellCoordinates b o x ∈ renBSGCell h z :=
    (renBSGAddr_cell hh _ _).mp hx.2
  let q := x-retainedGridCenter b o h z
  have hcoord (i : Fin d) : ‖b.repr q i‖ ≤ h := by
    have he : b.repr q i = b.repr (x-o) i-h*(z i:ℝ) := by
      simp [q,retainedGridCenter,map_sub,map_add,map_smul]
      ring
    rw [he,Real.norm_eq_abs,abs_le]
    obtain ⟨ha,hb⟩ := hz i
    change (z i:ℝ)*h ≤ b.repr (x-o) i at ha
    change b.repr (x-o) i < ((z i:ℝ)+1)*h at hb
    constructor <;> linarith
  rw [dist_eq_norm,← b.repr.norm_map q,EuclideanSpace.norm_eq]
  have hsum : (∑ i, ‖b.repr q i‖^2) ≤ (d:ℝ)*h^2 := by
    calc
      _ ≤ ∑ _i : Fin d, h^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ Real.sqrt ((d:ℝ)*h^2) := Real.sqrt_le_sqrt hsum
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]

/-- Physical far-label separation guarantees a quantitative actual
separation of the underlying endpoints, with fixed geometric constants. -/
theorem nearShellCell_actual_far (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h) (X : Set E) (z w : Fin d → ℤ)
    (x y : E) (hx : x ∈ nearShellCell b o h X z) (hy : y ∈ nearShellCell b o h X w)
    {K : ℝ} (hfar : K*h < dist (retainedGridCenter b o h z) (retainedGridCenter b o h w)) :
    (K-2*Real.sqrt d)*h < dist x y := by
  have h₁ := nearShellCell_center_bound b o hh X z x hx
  have h₂ := nearShellCell_center_bound b o hh X w y hy
  have h₃ := dist_triangle (retainedGridCenter b o h z) x (retainedGridCenter b o h w)
  have h₄ := dist_triangle x y (retainedGridCenter b o h w)
  rw [dist_comm _ x] at h₃
  linarith

end
end Falconer
