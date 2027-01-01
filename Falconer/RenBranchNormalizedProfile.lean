import Falconer.RenBranchNormalize
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

theorem renBranchNormalizedDescendants_card (G : Finset (Fin d→ℤ)) (T a b : ℕ) (q : Fin d→ℤ) :
    (renBranchNormalizedDescendants G T a b q).card=(renBranchDescendants G T a b q).card :=
  Finset.card_image_of_injective _ (renBranchNormalize_injective T a b q)

/-- Normalized local raw point profile is exactly the raw profile at
the matching translated origin. -/
theorem renBranchNormalized_point_profile
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T a b : ℕ) (q : Fin d→ℤ) (s K : ℝ)
    (h : renGraphPointProfile basis (renDepthRadius (T*(b-a)))
      (fun i=> -renDepthRadius (T*(b-a))*((2^(T*(b-a)):ℤ)*(q i):ℤ))
      (renBranchDescendants G T a b q) K s) :
    renGraphPointProfile basis (renDepthRadius (T*(b-a))) 0
      (renBranchNormalizedDescendants G T a b q) K s := by
  intro c r hr hr1
  unfold renBranchNormalizedDescendants
  rw [renBranchNormalize_cube_eq basis _ (renDepthRadius_pos _) T a b q,
    Finset.card_image_of_injective _ (renBranchNormalize_injective T a b q)]
  exact h c r hr hr1

/-- Exact midpoint coarse cardinal is unchanged by normalization.
No additional cardinal loss occurs even when the midpoint is not a
branch boundary. -/
theorem renBranchNormalized_midpoint_card
    (G : Finset (Fin d→ℤ)) (T a b n : ℕ) (q : Fin d→ℤ)
    (hn : n ≤ T*(b-a)) :
    ((renBranchNormalizedDescendants G T a b q).image
      (RenGraphNetTube.coarsePoint 0 (renDepthRadius (T*(b-a))) (renDepthRadius n))).card=
      ((renBranchDescendants G T a b q).image
      (RenGraphNetTube.coarsePoint 0 (renDepthRadius (T*(b-a))) (renDepthRadius n))).card := by
  let N := T*(b-a)
  let π := RenGraphNetTube.coarsePoint (d:=d) 0 (renDepthRadius N) (renDepthRadius n)
  let z := fun p : Fin d→ℤ=>fun i=>p i-(2^n:ℤ)*q i
  have hz : Function.Injective z := by
    intro p w he
    funext i
    have hh := congrFun he i
    simpa [z] using hh
  have he (p : Fin d→ℤ) : π (renBranchNormalize T a b q p)=z (π p) := by
    unfold π
    rw [renBranch_coarsePoint_eq hn,renBranch_coarsePoint_eq hn]
    ext i
    simp only [renBranchAddr,renBranchNormalize,z,one_mul]
    have hN : T*(b-a)=(N-n)+n := by unfold N; omega
    rw [hN,pow_add,show N-n+n-n=N-n by omega]
    rw [show p i-(2^(N-n)*2^n:ℤ)*q i=p i+(2^(N-n):ℤ)*(-(2^n:ℤ)*q i) by ring,
      Int.add_mul_ediv_left _ _ (by positivity)]
    ring
  change (((renBranchDescendants G T a b q).image (renBranchNormalize T a b q)).image π).card=
    ((renBranchDescendants G T a b q).image π).card
  have hImage : ((renBranchDescendants G T a b q).image (renBranchNormalize T a b q)).image π=
      ((renBranchDescendants G T a b q).image π).image z := by
    rw [Finset.image_image,Finset.image_image]
    exact Finset.image_congr (fun p hp=>he p)
  rw [hImage,Finset.card_image_of_injective _ hz]

/-- Every normalized original fiber at a branching cut has exactly
the original descendant count at that same parent. -/
theorem renBranchNormalized_fibre_card
    (G : Finset (Fin d→ℤ)) (T a c b : ℕ) (hac : a≤c) (hcb : c≤b)
    (q z : Fin d→ℤ) (hz : z∈renBranchDescendants G T c b q) :
    let N := T*(b-a)
    let n := T*(b-c)
    let Q := renBranchNormalize T c b q z
    let π := RenGraphNetTube.coarsePoint 0 (renDepthRadius N) (renDepthRadius n)
    ((renBranchNormalizedDescendants G T a b q).filter (fun p=>π p=Q)).card=
      (renBranchDescendants G T a c z).card := by
  dsimp only
  have hh := renBranchNormalizedDescendants_zoom_fibre G T a c b hac hcb q z (0:Fin d→ℝ) hz
  have he := congrArg Finset.card hh
  rw [Finset.card_image_of_injective _ (RenGraphNetTube.zoomPoint_injective _ _ _),
    renBranchNormalizedDescendants_card] at he
  exact he

end
end Falconer
