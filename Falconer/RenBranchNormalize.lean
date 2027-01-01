import Falconer.RenBranchLocalProfileHelpers

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- Exact normalized original point address inside its actual parent. -/
def renBranchNormalize (T a b : ℕ) (q p : Fin d→ℤ) : Fin d→ℤ :=
  fun i=>p i-(2^(T*(b-a)):ℤ)*q i

theorem renBranchNormalize_injective (T a b : ℕ) (q : Fin d→ℤ) :
    Function.Injective (renBranchNormalize T a b q) := by
  intro p z h
  funext i
  have hh := congrFun h i
  simpa [renBranchNormalize] using hh

/-- Exact coarsening commutes with the normalized original parent
translation. This leaves the true occupied labels unchanged up to
one fixed translation. -/
theorem renBranchNormalize_coarse (T a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b)
    (o : Fin d→ℝ) (q p : Fin d→ℤ) :
    RenGraphNetTube.coarsePoint o (renDepthRadius (T*(b-a))) (renDepthRadius (T*(b-c)))
      (renBranchNormalize T a b q p)=
      renBranchNormalize T c b q (renBranchAddr T (c-a) p) := by
  have hbc : T*(b-c) ≤ T*(b-a) := Nat.mul_le_mul_left T (by omega)
  rw [renBranch_coarsePoint_eq hbc]
  have he : T*(b-a)-T*(b-c)=T*(c-a) := by rw [←Nat.mul_sub]; congr 1; omega
  rw [he]
  ext i
  simp only [renBranchAddr,renBranchNormalize,one_mul]
  have hsum : T*(b-a)=T*(c-a)+T*(b-c) := by rw [←Nat.mul_add]; congr 1; omega
  rw [hsum,pow_add]
  rw [show p i-(2^(T*(c-a))*2^(T*(b-c)):ℤ)*q i=
      p i+(2^(T*(c-a)):ℤ)*(-(2^(T*(b-c)):ℤ)*q i) by ring,
    Int.add_mul_ediv_left _ _ (by positivity)]
  ring

/-- Repeated actual point zoom is the same single original
normalization at the deeper contact parent. -/
theorem renBranchNormalize_zoom (T a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b)
    (q z p : Fin d→ℤ) :
    RenGraphNetTube.zoomPoint (T*(b-a)) (T*(b-c))
      (renBranchNormalize T c b q z) (renBranchNormalize T a b q p)=
      renBranchNormalize T a c z p := by
  have he : T*(b-a)-T*(b-c)=T*(c-a) := by rw [←Nat.mul_sub]; congr 1; omega
  have hsum : T*(b-a)=T*(c-a)+T*(b-c) := by rw [←Nat.mul_add]; congr 1; omega
  ext i
  unfold RenGraphNetTube.zoomPoint renBranchNormalize
  rw [he,hsum,pow_add]
  ring

def renBranchNormalizedDescendants (G : Finset (Fin d→ℤ)) (T a b : ℕ) (q : Fin d→ℤ) :
    Finset (Fin d→ℤ) := (renBranchDescendants G T a b q).image (renBranchNormalize T a b q)

/-- The complete original normalized local coarse image is exactly the
same original descendants at the intermediate depth. -/
theorem renBranchNormalizedDescendants_coarse (G : Finset (Fin d→ℤ))
    (T a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (q o : Fin d→ℤ) :
    let π := RenGraphNetTube.coarsePoint (fun i=>(o i:ℝ))
      (renDepthRadius (T*(b-a))) (renDepthRadius (T*(b-c)))
    (renBranchNormalizedDescendants G T a b q).image π =
      renBranchNormalizedDescendants G T c b q := by
  dsimp only
  unfold renBranchNormalizedDescendants
  rw [Finset.image_image,←renBranchDescendants_image G T a c b hac hcb q,Finset.image_image]
  apply Finset.image_congr
  intro p hp
  exact renBranchNormalize_coarse T a c b hac hcb _ q p

/-- Every actual local zoom of one true original parent equals the
normalized original local subtree. This ensures the recursive branch
profile always uses the same source and no surrogate points. -/
theorem renBranchNormalizedDescendants_zoom_fibre (G : Finset (Fin d→ℤ))
    (T a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (q z : Fin d→ℤ) (o : Fin d→ℝ)
    (hz : z∈renBranchDescendants G T c b q) :
    let N := T*(b-a)
    let n := T*(b-c)
    let Q := renBranchNormalize T c b q z
    let π := RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n)
    ((renBranchNormalizedDescendants G T a b q).filter (fun p=>π p=Q)).image
      (RenGraphNetTube.zoomPoint N n Q) =
      renBranchNormalizedDescendants G T a c z := by
  dsimp only
  let S := renBranchDescendants G T a b q
  let N := T*(b-a)
  let n := T*(b-c)
  let Q := renBranchNormalize T c b q z
  let π := RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n)
  have hC (p : Fin d→ℤ) : π (renBranchNormalize T a b q p)=Q ↔ renBranchAddr T (c-a) p=z := by
    unfold π Q N n
    rw [renBranchNormalize_coarse T a c b hac hcb]
    exact (renBranchNormalize_injective T c b q).eq_iff
  have he : (renBranchNormalizedDescendants G T a b q).filter (fun p=>π p=Q)=
      (S.filter (fun p=>renBranchAddr T (c-a) p=z)).image (renBranchNormalize T a b q) := by
    unfold renBranchNormalizedDescendants
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hxz⟩ := Finset.mem_filter.mp hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(hC p).mp hxz⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp,hpz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,(hC p).mpr hpz⟩
  rw [he,show S=renBranchDescendants G T a b q from rfl,
    renBranchDescendants_fibre G T a c b hac hcb q z (by rwa [renBranchDescendants_image G T a c b hac hcb q]),
    Finset.image_image]
  unfold renBranchNormalizedDescendants
  apply Finset.image_congr
  intro p hp
  exact renBranchNormalize_zoom T a c b hac hcb q z p

/-- A genuine coordinate translation of all original fine addresses
with the matching origin shift preserves all physical cube counts. -/
theorem renBranchNormalize_cube_eq (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (δ : ℝ) (hδ : 0<δ) (T a b : ℕ) (q : Fin d→ℤ)
    (S : Finset (Fin d→ℤ)) (c : Fin d→ℝ) (r : ℝ) :
    let o := fun i=> -δ*((2^(T*(b-a)):ℤ)*(q i):ℤ)
    renGraphPointCubeCount basis 0 δ (S.image (renBranchNormalize T a b q)) c r =
      renGraphPointCubeCount basis o δ S c r := by
  dsimp only
  let o := fun i=> -δ*((2^(T*(b-a)):ℤ)*(q i):ℤ)
  have he (p : Fin d→ℤ) :
      renPhysicalCell basis 0 δ (renBranchNormalize T a b q p)=renPhysicalCell basis o δ p := by
    ext x
    rw [renPhysicalCell_iff basis 0 hδ,renPhysicalCell_iff basis o hδ]
    have hcoord (i : Fin d) :
        RenGraphNetTube.gridPoint 0 δ (renBranchNormalize T a b q p) i=
          RenGraphNetTube.gridPoint o δ p i := by
      unfold RenGraphNetTube.gridPoint renBranchNormalize o
      simp only [Pi.zero_apply,zero_add]
      push_cast
      ring
    simp only [hcoord]
  unfold renGraphPointCubeCount
  have hh : ((S.image (renBranchNormalize T a b q)).filter (fun p=>
      (renPhysicalCell basis 0 δ p∩{x | ∀ i,c i ≤ basis.repr x i ∧ basis.repr x i<c i+r}).Nonempty))=
    (S.filter (fun p=>(renPhysicalCell basis o δ p∩
      {x | ∀ i,c i ≤ basis.repr x i ∧ basis.repr x i<c i+r}).Nonempty)).image (renBranchNormalize T a b q) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      rw [he] at hc
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hc⟩,rfl⟩
    · intro hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hz,hc⟩ := Finset.mem_filter.mp hz
      rw [←he] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩,hc⟩
  rw [hh,Finset.card_image_of_injective _ (renBranchNormalize_injective T a b q)]

end
end Falconer
