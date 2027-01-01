import Falconer.RenProjectedOccupiedCells
import Falconer.RenActualPointCells

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ} {X : Type*} [DecidableEq X]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual rounded transverse occupied cells, selected by complete
original fibers, retain both projected ball and rank-k plane
profiles with fixed rounding cost and one logarithm, while preserving
a witness in the same original rich point subset. -/
theorem ren_rounded_transverse_profiles
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ) (δ : ℝ) (hδ : 0<δ)
    (P : Finset X) (hP : P.Nonempty) (x : X → E)
    (q κ Kq Kκ : ℝ) (hq : 0 ≤ q) (hκ : 0 ≤ κ) (hKq : 0<Kq) (hKκ : 0 ≤ Kκ) (k : ℕ)
    (hball : ∀ c:E,∀ r ≥ δ,((P.filter fun p=>‖x p-c‖ ≤ r).card:ℝ) ≤ Kq*P.card*r^q)
    (hplane : ∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ δ,
      ((P.filter fun p=>‖Wᗮ.orthogonalProjection (x p-c)‖ ≤ r).card:ℝ) ≤ Kκ*P.card*r^κ) :
    let J : ℝ := (Nat.log 2 P.card+1:ℕ)
    let A := max 1 (d:ℝ)
    let z := fun a=>renSampleCellCorner b o δ a
    let π := fun p=>renSampleCellAddress b o δ (x p)
    ∃ S : Finset X,∃ Z : Finset (Fin d → ℤ),
      S.Nonempty ∧ S⊆P ∧ Z=S.image π ∧
      1 ≤ Kq*A^q*δ^q*J*Z.card ∧
      (∀ a∈Z,∃ p∈S,π p=a) ∧
      (∀ c:E,∀ r ≥ δ,((Z.filter fun a=>‖z a-c‖ ≤ r).card:ℝ) ≤
        2*J*Kq*((d:ℝ)+1)^q*Z.card*r^q) ∧
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ δ,
        ((Z.filter fun a=>‖Wᗮ.orthogonalProjection (z a-c)‖ ≤ r).card:ℝ) ≤
        2*J*Kκ*((d:ℝ)+1)^κ*Z.card*r^κ) := by
  dsimp only
  let J : ℝ := (Nat.log 2 P.card+1:ℕ)
  let A := max 1 (d:ℝ)
  let z := fun a=>renSampleCellCorner b o δ a
  let π := fun p=>renSampleCellAddress b o δ (x p)
  let U := Kq*A^q*δ^q
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0<A := by linarith
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hmax (a : Fin d → ℤ) : ((renParentFibre P π a).card:ℝ) ≤ U*P.card := by
    by_cases hF : (renParentFibre P π a).Nonempty
    · obtain ⟨p,hp⟩ := hF
      have hsub : renParentFibre P π a⊆P.filter (fun p' => ‖x p'-x p‖ ≤ A*δ) := by
        intro p' hp'
        obtain ⟨hp'P,hπ⟩ := Finset.mem_filter.mp hp'
        have hh := renSampleCell_same_near b o hδ (x p') (x p) (hπ.trans (Finset.mem_filter.mp hp).2.symm)
        refine Finset.mem_filter.mpr ⟨hp'P,?_⟩
        rw [dist_eq_norm] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le)
      have hh := hball (x p) (A*δ) (by simpa using mul_le_mul_of_nonneg_right hA hδ.le)
      exact (show ((renParentFibre P π a).card:ℝ) ≤ (P.filter fun p'=>‖x p'-x p‖ ≤ A*δ).card by exact_mod_cast Finset.card_le_card hsub).trans
        (hh.trans_eq (by dsimp [U]; rw [Real.mul_rpow hA0.le hδ.le]; ring))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
      positivity
  obtain ⟨S,Z,hS,hsub,hZS,hsize,hrep,htransfer⟩ := ren_projected_occupied_cells P π hP U hU hmax
  refine ⟨S,Z,hS,hsub,hZS,hsize,hrep,?_,?_⟩
  · intro c r hr
    have hr0 := hδ.trans_le hr
    let V := fun a=>‖z a-c‖ ≤ r
    let H := fun p=>‖x p-c‖ ≤ ((d:ℝ)+1)*r
    have hpull : ∀ p∈S,V (π p)  → H p := by
      intro p hp hv
      have hh := renSampleCell_corner_near b o hδ (x p)
      change ‖x p-z (π p)‖ ≤ (d:ℝ)*δ at hh
      change ‖z (π p)-c‖ ≤ r at hv
      change ‖x p-c‖ ≤ ((d:ℝ)+1)*r
      rw [show x p-c=(x p-z (π p))+(z (π p)-c) by abel]
      exact (norm_add_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d)])
    have hc := hball c (((d:ℝ)+1)*r) (by nlinarith)
    have hc' : ((P.filter H).card:ℝ) ≤ (Kq*((d:ℝ)+1)^q*r^q)*P.card := hc.trans_eq (by rw [Real.mul_rpow (by positivity) hr0.le]; ring)
    exact (htransfer V H _ (by positivity) hpull hc').trans_eq (by ring)
  · intro c W hW r hr
    have hr0 := hδ.trans_le hr
    let V := fun a=>‖Wᗮ.orthogonalProjection (z a-c)‖ ≤ r
    let H := fun p=>‖Wᗮ.orthogonalProjection (x p-c)‖ ≤ ((d:ℝ)+1)*r
    have hpull : ∀ p∈S,V (π p)  → H p := by
      intro p hp hv
      have hh := renSampleCell_corner_near b o hδ (x p)
      change ‖x p-z (π p)‖ ≤ (d:ℝ)*δ at hh
      change ‖Wᗮ.orthogonalProjection (z (π p)-c)‖ ≤ r at hv
      change ‖Wᗮ.orthogonalProjection (x p-c)‖ ≤ ((d:ℝ)+1)*r
      have hnorm (w : E) : ‖Wᗮ.orthogonalProjection w‖ ≤ ‖w‖ :=
        (Wᗮ.orthogonalProjection.le_opNorm w).trans (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg w))
      rw [show x p-c=(x p-z (π p))+(z (π p)-c) by abel,map_add]
      exact (norm_add_le _ _).trans (by nlinarith [hnorm (x p-z (π p)),mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d)])
    have hc := hplane c W hW (((d:ℝ)+1)*r) (by nlinarith)
    have hc' : ((P.filter H).card:ℝ) ≤ (Kκ*((d:ℝ)+1)^κ*r^κ)*P.card := hc.trans_eq (by rw [Real.mul_rpow (by positivity) hr0.le]; ring)
    exact (htransfer V H _ (by positivity) hpull hc').trans_eq (by ring)

end
end Falconer
