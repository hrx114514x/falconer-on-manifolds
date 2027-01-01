import Falconer.RenGraphCoarsePlate
import Falconer.RenWeightedParentBin
import Falconer.RenGraphDualNice

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A point's actual original fine graph family admits a coarse
weighted-degree block whose physical affine plate tests inherit the
original profile, including the real width inflation. No artificial
coarse directions or replacement witnesses are introduced. -/
theorem renGraph_coarse_weighted_all_plate_family
    (b : OrthonormalBasis (Fin d) ℝ E) {δ Δ B Cf Cc : ℝ}
    (hδ : 0<δ) (hΔ : δ≤Δ) (hB : 0≤B)
    (hCf : 0≤Cf) (hCc : 0≤Cc)
    (F : Finset (RenGraphNetTube d)) (hF : F.Nonempty)
    (hanchor : ∀ t∈F, ‖t.physicalAnchor b δ‖≤B)
    :
    ∃ G ⊆ F, ∃ L : ℕ,
      G.Nonempty ∧ 0<L ∧ F.card≤(Nat.log 2 F.card+1)*G.card ∧
      (∀ u∈G.image (RenGraphNetTube.coarseTag δ Δ),
        L≤(renParentFibre G (RenGraphNetTube.coarseTag δ Δ) u).card ∧
        (renParentFibre G (RenGraphNetTube.coarseTag δ Δ) u).card<2*L) ∧
      (∀ (m : ℕ) (s K : ℝ), 0≤s → 1≤K →
        (∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
          ∀ r, δ≤r → r≤1 →
          ((renGraphLocalPlateTest b δ (Cf*δ) c W r F).card:ℝ)≤K*F.card*r^s) →
        ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
        ∀ r, Δ≤r →
        ((renGraphLocalPlateTest b Δ (Cc*Δ) c W r
          (G.image (RenGraphNetTube.coarseTag δ Δ))).card:ℝ)≤
        (2*(Nat.log 2 F.card+1:ℕ)*K*(1+Cf+4*d+4*B*d)^s)*
        (G.image (RenGraphNetTube.coarseTag δ Δ)).card*r^s) := by
  let π := RenGraphNetTube.coarseTag (d:=d) δ Δ
  let A : ℝ := 1+Cf+4*d+4*B*d
  have hA1 : 1≤A := by dsimp [A]; nlinarith [show 0≤(d:ℝ) by positivity,mul_nonneg hB (show 0≤(d:ℝ) by positivity)]
  have hΔ' : 0<Δ := hδ.trans_le hΔ
  have hA : 0<A := by linarith
  obtain ⟨G,L,hG,hsub,hL,hsize,hbin⟩ := ren_weighted_parent_bin F π hF
  have hbin' : ∀ u∈G.image π, L≤(renParentFibre G π u).card ∧
      (renParentFibre G π u).card<2*L := fun u hu => ⟨(hbin u hu).1,(hbin u hu).2.1⟩
  refine ⟨G,hsub,L,hG,hL,hsize,hbin',?_⟩
  intro m s K hs hK hplate c W hW r hr
  have hpos : 0<r := hΔ'.trans_le hr
  let U := fun t : RenGraphNetTube d =>
    renPlateTubeInside (t.physicalPerpAnchor b Δ) (t.physicalAxis b Δ)
      (Cc*Δ) Wᗮ.orthogonalProjection c r
  let V := fun t : RenGraphNetTube d =>
    renPlateTubeInside (t.physicalPerpAnchor b δ) (t.physicalAxis b δ)
      (Cf*δ) Wᗮ.orthogonalProjection c (A*r)
  have hPull : ∀ t∈G, U (π t) → V t := by
    intro t ht hU
    have hh := RenGraphNetTube.coarseTag_plate_pullback b (ef:=Cf*δ) hΔ'
      (by positivity : 0≤Cc*Δ) t (hanchor t (hsub ht)) c W hU
    apply renPlateTubeInside_mono _ _ _ _ _ ?_ hh
    have h1 := mul_le_mul_of_nonneg_left (hΔ.trans hr) hCf
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : 0≤4*(d:ℝ)+4*B*d)
    dsimp [A]
    linarith
  have hAr : r≤A*r := by simpa using mul_le_mul_of_nonneg_right hA1 hpos.le
  have hcount : ((F.filter V).card:ℝ)≤(K*(A*r)^s)*F.card := by
    by_cases hsmall : A*r≤1
    · have hh := hplate c W hW (A*r) ((hΔ.trans hr).trans hAr) hsmall
      change ((F.filter V).card:ℝ)≤_ at hh
      exact hh.trans_eq (by ring)
    · have hh : ((F.filter V).card:ℝ)≤F.card := by exact_mod_cast Finset.card_filter_le F V
      have hK' : 1≤K*(A*r)^s := one_le_mul_of_one_le_of_one_le hK
        (Real.one_le_rpow (le_of_not_ge hsmall) hs)
      exact hh.trans (by simpa using mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg F.card))
  have hh := ren_parent_relative_transfer F G π L hsub hL hsize hbin' U V hPull _
    (by positivity) hcount
  change ((renGraphLocalPlateTest b Δ (Cc*Δ) c W r (G.image π)).card:ℝ)≤_ at hh
  calc
    _ ≤ _ := hh
    _ = _ := by rw [Real.mul_rpow hA.le hpos.le]; change _ = (2*(Nat.log 2 F.card+1:ℕ)*K*A^s)*(G.image π).card*r^s; ring

end
end Falconer
