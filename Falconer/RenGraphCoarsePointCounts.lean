import Falconer.RenGraphCoarseGeometry
import Falconer.RenWeightedParentBin
import Falconer.RenGraphDualNice

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem renGraph_coarse_cube_pullback
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ) {δ Δ r : ℝ}
    (hδ : 0<δ) (hΔ : δ≤Δ) (hr : Δ≤r) (p : Fin d → ℤ) (c : Fin d → ℝ)
    (hc : (renPhysicalCell b o Δ (RenGraphNetTube.coarsePoint o δ Δ p)∩
      {x | ∀ i, c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty) :
    (renPhysicalCell b o δ p∩
      {x | ∀ i, c i-r≤b.repr x i ∧ b.repr x i<(c i-r)+3*r}).Nonempty := by
  obtain ⟨x,hx,hcube⟩ := hc
  let y := renSampleCellCorner b o δ p
  let Q := RenGraphNetTube.coarsePoint o δ Δ p
  have hD : 0<Δ := hδ.trans_le hΔ
  have hy : ∀ i, b.repr y i=RenGraphNetTube.gridPoint o δ p i := fun i => renGraphLift_coord b _ _
  have hcorner : ∀ i, RenGraphNetTube.gridPoint o Δ Q i≤b.repr y i ∧
      b.repr y i<RenGraphNetTube.gridPoint o Δ Q i+Δ := by
    intro i
    rw [hy]
    exact renBushAddress_coordinate hD o (RenGraphNetTube.gridPoint o δ p) i
  have hx' := (renPhysicalCell_iff b o hD Q x).mp hx
  refine ⟨y,(renPhysicalCell_iff b o hδ p y).mpr ?_,?_⟩
  · intro i
    rw [hy]
    exact ⟨le_rfl,by linarith⟩
  · intro i
    obtain ⟨ha,hb⟩ := hcorner i
    obtain ⟨hx1,hx2⟩ := hx' i
    obtain ⟨hc1,hc2⟩ := hcube i
    constructor <;> linarith

/-- Actual point coarse-cell counts inherit the original t-profile
after weighted parent-fiber selection. Coarse occupied addresses are
exact parent images of retained fine occupied addresses. -/
theorem renGraph_coarse_weighted_point_family
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ) {δ Δ : ℝ}
    (hδ : 0<δ) (hΔ : δ≤Δ) (P : Finset (Fin d → ℤ)) (hP : P.Nonempty) :
    ∃ G ⊆ P, ∃ L : ℕ,
      G.Nonempty ∧ 0<L ∧ P.card≤(Nat.log 2 P.card+1)*G.card ∧
      (∀ u∈G.image (RenGraphNetTube.coarsePoint o δ Δ),
        L≤(renParentFibre G (RenGraphNetTube.coarsePoint o δ Δ) u).card ∧
        (renParentFibre G (RenGraphNetTube.coarsePoint o δ Δ) u).card<2*L) ∧
      (∀ (s K : ℝ), 0≤s → 1≤K →
        (∀ c r, δ≤r → r≤1 → (renGraphPointCubeCount b o δ P c r:ℝ)≤K*P.card*r^s) →
        ∀ c r, Δ≤r →
        (renGraphPointCubeCount b o Δ (G.image (RenGraphNetTube.coarsePoint o δ Δ)) c r:ℝ)≤
        (2*(Nat.log 2 P.card+1:ℕ)*K*3^s)*
        (G.image (RenGraphNetTube.coarsePoint o δ Δ)).card*r^s) := by
  let π := RenGraphNetTube.coarsePoint o δ Δ
  obtain ⟨G,L,hG,hsub,hL,hsize,hbin⟩ := ren_weighted_parent_bin P π hP
  have hbin' : ∀ u∈G.image π, L≤(renParentFibre G π u).card ∧
      (renParentFibre G π u).card<2*L := fun u hu => ⟨(hbin u hu).1,(hbin u hu).2.1⟩
  refine ⟨G,hsub,L,hG,hL,hsize,hbin',?_⟩
  intro s K hs hK hpoint c r hr
  have hpos : 0<r := hδ.trans_le (hΔ.trans hr)
  let U := fun p : Fin d → ℤ =>
    (renPhysicalCell b o Δ p∩ {x | ∀ i,c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty
  let V := fun p : Fin d → ℤ =>
    (renPhysicalCell b o δ p∩ {x | ∀ i,c i-r≤b.repr x i ∧ b.repr x i<(c i-r)+3*r}).Nonempty
  have hpull : ∀ p∈G, U (π p) → V p := fun p _ hp => renGraph_coarse_cube_pullback b o hδ hΔ hr p c hp
  have hcount : ((P.filter V).card:ℝ)≤(K*(3*r)^s)*P.card := by
    by_cases hsmall : 3*r≤1
    · have hh := hpoint (fun i => c i-r) (3*r) (by linarith [hΔ.trans hr]) hsmall
      change ((P.filter V).card:ℝ)≤_ at hh
      exact hh.trans_eq (by ring)
    · have hh : ((P.filter V).card:ℝ)≤P.card := by exact_mod_cast Finset.card_filter_le P V
      have hK' : 1≤K*(3*r)^s := one_le_mul_of_one_le_of_one_le hK
        (Real.one_le_rpow (le_of_not_ge hsmall) hs)
      exact hh.trans (by simpa using mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg P.card))
  have hh := ren_parent_relative_transfer P G π L hsub hL hsize hbin' U V hpull _
    (by positivity) hcount
  change (renGraphPointCubeCount b o Δ (G.image π) c r:ℝ)≤_ at hh
  calc
    _ ≤ _ := hh
    _ = _ := by rw [Real.mul_rpow (by norm_num) hpos.le]; ring

end
end Falconer
