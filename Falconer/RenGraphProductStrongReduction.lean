import Falconer.RenGraphProductPlateProfile
import Falconer.RenGraphProductSliceImage
import Falconer.RenSliceOverlapIndexed

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Finite strong affine slicing input (Ren Theorem 3.3).
Unlike the product lower statement, this is a single finite tube family
and a scalar law. No product point set or product incidence is assumed.
This definition is an explicit remaining analytic premise. -/
def renGraphStrongAffineSliceAt
    (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (k : ℕ)
    (τ κ By Bt e Ky Kt M α Lmax β : ℝ) : Prop :=
  ∀ (U : RenGraphNetTube d) (o : Fin d→ℝ) (Y : Finset ℤ) (S : Finset (RenGraphNetTube d)),
    Y.Nonempty →
    (∀ y∈Y,|o U.chart+δ*(y:ℝ)|≤By) →
    (∀ c r,δ≤r → r≤1 →
      ((Y.filter fun y:ℤ=>|o U.chart+δ*(y:ℝ)-c|≤r).card:ℝ)≤Ky*Y.card*r^τ) →
    M≤(S.card:ℝ) →
    (∀ t∈S,t.canonical ∧ t.chart=U.chart ∧ (∀ i,|t.sl δ i|≤1) ∧ ∀ i,|t.it δ i|≤Bt) →
    (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k+1 → ∀ r≥δ,
      ((renPlateTubeBand S (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection c r).card:ℝ)≤Kt*S.card*r^κ) →
    ((Y.filter fun y:ℤ=>∃ V⊆S,α*(S.card:ℝ)≤V.card ∧
      ((V.image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card:ℝ)≤Lmax).card:ℝ)≤β*Y.card

/-- Exact Ren §3.6 product→strong-slicing reduction with fixed constants.
All finite tube subsets and affine images are actual original graph
labels. No projection law is replaced by a set of fictitious directions. -/
theorem renGraph_product_contradiction_from_strong_slice
    (b : OrthonormalBasis (Fin d) ℝ E) (δ C B By Bt e τ κ K Ky : ℝ)
    (hδ : 0<δ) (hC : 0≤C) (hB : 0≤B) (he : 0≤e) (hκ : 0≤κ) (hK : 1≤K)
    (U : RenGraphNetTube d) (o : Fin d→ℝ) (Y : Finset ℤ)
    (X : ℤ→Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D k : ℕ)
    (hD : 0<D) (hk : k≤d)
    (hY : Y.Nonempty) (hT : T.Nonempty)
    (hYbound : ∀ y∈Y,|o U.chart+δ*(y:ℝ)|≤By)
    (hYprof : ∀ c r,δ≤r → r≤1 →
      ((Y.filter fun y:ℤ=>|o U.chart+δ*(y:ℝ)-c|≤r).card:ℝ)≤Ky*Y.card*r^τ)
    (hX : ∀ y∈Y,∀ z∈X y,z U.chart=0)
    (hXbound : ∀ y∈Y,∀ z∈X y,‖renSampleCellCorner b (U.productOrigin o) δ (U.productPoint y z)‖≤B)
    (hF : ∀ y∈Y,∀ z∈X y,(F (U.productPoint y z)).card=D ∧ F (U.productPoint y z)⊆T ∧
      ∀ t∈F (U.productPoint y z),t.hit δ (C*δ) (RenGraphNetTube.gridPoint (U.productOrigin o) δ (U.productPoint y z)))
    (hTgeom : ∀ t∈T,t.canonical ∧ t.chart=U.chart ∧ (∀ i,|t.sl δ i|≤1) ∧ ∀ i,|t.it δ i|≤Bt)
    (hPlate : ∀ y∈Y,∀ c:E,∀ V:Submodule ℝ E,Module.finrank ℝ V=k →
      ∀ r,δ≤r → r≤1 →
      (((X y).filter fun z=>‖Vᗮ.orthogonalProjection (renSampleCellCorner b 0 δ z-c)‖≤r).card:ℝ)≤K*(X y).card*r^κ)
    (Xmin ρ M α Lmax β : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1) (hα : 0≤α)
    (hXmin : ∀ y∈Y,Xmin≤((X y).card:ℝ))
    (hmin : M*((2*⌈2*C⌉₊+1:ℕ):ℝ)^(d-1) ≤ D*Xmin)
    (hDensity : ρ*T.card*((2*⌈2*C⌉₊+1:ℕ):ℝ)^(d-1) ≤ D*Xmin)
    (hImage : ((2*⌈C+1⌉₊+1:ℕ):ℝ)^(d-1)*((2*⌈2*C⌉₊+1:ℕ):ℝ)^(d-1)*T.card ≤ D*Lmax)
    (hAlpha : α≤ρ^2/2) (hBeta : β<ρ^2/2)
    (hStrong : renGraphStrongAffineSliceAt b δ k τ κ By Bt e Ky
      (((2*⌈2*C⌉₊+1:ℕ):ℝ)^(d-1)*K*(renProductPlateConstant d B C)^κ) M α Lmax β) :
    False := by
  let S := fun y=> (X y).biUnion (fun z=>F (U.productPoint y z))
  let L : ℝ := ((2*⌈2*C⌉₊+1:ℕ):ℝ)^(d-1)
  let Ls : ℝ := ((2*⌈C+1⌉₊+1:ℕ):ℝ)^(d-1)
  have hL : 0<L := by dsimp [L]; positivity
  have hLs : 0≤Ls := by dsimp [Ls]; positivity
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hD
  have hSub (y : ℤ) (hy : y∈Y) : S y⊆T := by
    intro t ht
    obtain ⟨z,hz,htF⟩ := Finset.mem_biUnion.mp ht
    exact (hF y hy z hz).2.1 htF
  have hFg (y : ℤ) (hy : y∈Y) (z : Fin d→ℤ) (hz : z∈X y) :
      (F (U.productPoint y z)).card=D ∧∀ t∈F (U.productPoint y z),
        t.chart=U.chart ∧ t.hit δ (C*δ) (RenGraphNetTube.gridPoint (U.productOrigin o) δ (U.productPoint y z)) :=
    ⟨(hF y hy z hz).1,fun t ht=>⟨(hTgeom t ((hF y hy z hz).2.1 ht)).2.1,(hF y hy z hz).2.2 t ht⟩⟩
  have hCount (y : ℤ) (hy : y∈Y) : (D:ℝ)*(X y).card≤L*(S y).card := by
    dsimp [L,S]
    exact_mod_cast RenGraphNetTube.product_slice_tube_count δ C hδ hC U o y (X y) F D (hX y hy) (hFg y hy)
  have hMin (y : ℤ) (hy : y∈Y) : M≤((S y).card:ℝ) := by
    apply (mul_le_mul_right hL).mp
    exact hmin.trans ((mul_le_mul_of_nonneg_left (hXmin y hy) hD0.le).trans ((hCount y hy).trans_eq (mul_comm _ _)))
  have hDensity' (y : ℤ) (hy : y∈Y) : ρ*(T.card:ℝ)≤(S y).card := by
    apply (mul_le_mul_right hL).mp
    exact hDensity.trans ((mul_le_mul_of_nonneg_left (hXmin y hy) hD0.le).trans ((hCount y hy).trans_eq (mul_comm _ _)))
  have hImage' (y : ℤ) (hy : y∈Y) : (( (S y).image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card:ℝ)≤Lmax := by
    have hI : (((S y).image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card:ℝ)≤Ls*(X y).card := by
      dsimp [S,Ls]
      exact_mod_cast RenGraphNetTube.product_slice_image δ C hδ hC U o y (X y) F (hX y hy) (fun z hz=>(hFg y hy z hz).2)
    apply hI.trans
    apply (mul_le_mul_left hD0).mp
    rw [show (D:ℝ)*(Ls*(X y).card)=Ls*(D*(X y).card) by ring]
    calc
      _ ≤ Ls*(L*(S y).card) := mul_le_mul_of_nonneg_left (hCount y hy) hLs
      _ ≤ Ls*(L*T.card) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Finset.card_le_card (hSub y hy)) hL.le) hLs
      _ ≤ (D:ℝ)*Lmax := by simpa only [mul_assoc] using hImage
  obtain ⟨y₀,hy₀,hOverlap⟩ := renOverlap_indexed_uniform_selected T Y S ρ hρ hρ1 hT hY hSub hDensity'
  let A := Y.filter fun y=>(ρ^2/2)*(T.card:ℝ)≤(S y₀∩S y).card
  let Bad := Y.filter fun y:ℤ=>∃ V⊆S y₀,α*((S y₀).card:ℝ)≤V.card ∧
      ((V.image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card:ℝ)≤Lmax
  have hBad : (Bad.card:ℝ)≤β*Y.card := hStrong U o Y (S y₀) hY hYbound hYprof (hMin y₀ hy₀)
    (fun t ht=>hTgeom t (hSub y₀ hy₀ ht)) (fun c W hW r hr=>
      renGraph_product_slice_plate_profile b δ C B e κ K hδ hC hB he hκ hK U o y₀ (X y₀) F D k hk
        (hX y₀ hy₀) (hXbound y₀ hy₀) (hFg y₀ hy₀)
        (fun z hz t ht i=>(hTgeom t ((hF y₀ hy₀ z hz).2.1 ht)).2.2.1 i)
        (hPlate y₀ hy₀) W hW c r hr)
  have hAB : A⊆Bad := by
    intro y hy
    obtain ⟨hyY,hyO⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyY, S y₀∩S y,Finset.inter_subset_left,?_,?_⟩
    · have hc : ((S y₀).card:ℝ)≤T.card := by exact_mod_cast Finset.card_le_card (hSub y₀ hy₀)
      exact ((mul_le_mul_of_nonneg_right hAlpha (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hc (by positivity))).trans hyO
    · exact (show (((S y₀∩S y).image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card:ℝ) ≤
          (((S y).image (U.productSliceAddr δ (o U.chart+δ*(y:ℝ)))).card:ℝ) from by
          exact_mod_cast Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)).trans (hImage' y hyY)
  have hle : (A.card:ℝ)≤Bad.card := by exact_mod_cast Finset.card_le_card hAB
  have hY0 : 0<(Y.card:ℝ) := by exact_mod_cast hY.card_pos
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hBeta hY0)) ((hOverlap.trans hle).trans hBad)

end
end Falconer
