import Falconer.RenGraphProductPlateSlice
import Falconer.RenGraphProductSliceOccupancy
import Falconer.RenAffinePlateSum

namespace Falconer
noncomputable section
open Classical Set Metric Finset
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The fixed geometric enlargement in the transfer from transverse
product point nonconcentration to a vertical slice tube family. -/
def renProductPlateConstant (d : ℕ) (B C : ℝ) : ℝ :=
  max (2*(d:ℝ)) ((1+2*(d:ℝ))*(1+B+2*(d:ℝ)*C))

theorem renGraph_product_slice_plate_profile
    (b : OrthonormalBasis (Fin d) ℝ E) (δ C B e κ K : ℝ)
    (hδ : 0<δ) (hC : 0≤C) (hB : 0≤B) (he : 0≤e) (hκ : 0≤κ) (hK : 1≤K)
    (U : RenGraphNetTube d) (o : Fin d→ℝ) (y : ℤ) (X : Finset (Fin d→ℤ))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D k : ℕ) (hk : k≤d)
    (hX : ∀ z∈X,z U.chart=0)
    (hXbound : ∀ z∈X,‖renSampleCellCorner b (U.productOrigin o) δ (U.productPoint y z)‖≤B)
    (hF : ∀ z∈X, (F (U.productPoint y z)).card=D ∧∀ t∈F (U.productPoint y z),
      t.chart=U.chart ∧t.hit δ (C*δ) (RenGraphNetTube.gridPoint (U.productOrigin o) δ (U.productPoint y z)))
    (hSlope : ∀ z∈X,∀ t∈F (U.productPoint y z),∀ i,|t.sl δ i|≤1)
    (hPlate : ∀ c:E,∀ V:Submodule ℝ E,Module.finrank ℝ V=k →
      ∀ r,δ≤r → r≤1 →
      ((X.filter fun z=>‖Vᗮ.orthogonalProjection (renSampleCellCorner b 0 δ z-c)‖≤r).card:ℝ)≤K*X.card*r^κ)
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k+1) (c : E) (r : ℝ) (hr : δ≤r) :
    let T := X.biUnion fun z=>F (U.productPoint y z)
    ((renPlateTubeBand T (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
      e Wᗮ.orthogonalProjection c r).card:ℝ)≤
      ((2*⌈2*C⌉₊+1:ℕ):ℝ)^(d-1)*K*(renProductPlateConstant d B C)^κ*T.card*r^κ := by
  dsimp only
  let T := X.biUnion fun z=>F (U.productPoint y z)
  let A := renProductPlateConstant d B C
  let L : ℝ := ((2*⌈2*C⌉₊+1:ℕ):ℝ)^(d-1)
  let S := renPlateTubeBand T (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection c r
  change (S.card:ℝ) ≤ L*K*A^κ*T.card*r^κ
  have hD := RenGraphNetTube.product_slice_tube_count δ C hδ hC U o y X F D hX hF
  change D*X.card ≤ (2*⌈2*C⌉₊+1)^(d-1)*T.card at hD
  have hD' : (D:ℝ)*X.card ≤ L*T.card := by dsimp [L]; exact_mod_cast hD
  have hd : 0<(d:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt U.chart.isLt
  have hd1 : (1:ℝ)≤d := by exact_mod_cast Nat.zero_lt_of_lt U.chart.isLt
  have hA1 : 1≤A := (by linarith : (1:ℝ)≤2*d).trans (le_max_left _ _)
  have hL : 1≤L := by dsimp [L]; apply one_le_pow₀; exact_mod_cast (by omega : 1≤2*⌈2*C⌉₊+1)
  have hA0 : 0≤A := by linarith
  have hL0 : 0≤L := by linarith
  have hr0 : 0≤r := hδ.le.trans hr
  have hK0 : 0≤K := by linarith
  have hS : S⊆T := Finset.filter_subset _ _
  have hArpow : A^κ*r^κ=(A*r)^κ := (Real.mul_rpow hA0 hr0).symm
  have htrivial (hAr : 1≤A*r) : (S.card:ℝ) ≤ L*K*A^κ*T.card*r^κ := by
    have hp : 1≤(A*r)^κ := Real.one_le_rpow hAr hκ
    rw [show L*K*A^κ*T.card*r^κ=L*K*T.card*(A*r)^κ by rw [←hArpow]; ring]
    have hkL : 1≤L*K := one_le_mul_of_one_le_of_one_le hL hK
    calc
      _ ≤ (T.card:ℝ) := by exact_mod_cast Finset.card_le_card hS
      _ ≤ L*K*T.card := by simpa using mul_le_mul_of_nonneg_right hkL (Nat.cast_nonneg T.card)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hp (by positivity : 0≤L*K*T.card)
  by_cases hAr : 1≤A*r
  · exact htrivial hAr
  · by_cases hEmpty : S.Nonempty
    · obtain ⟨t₀,ht₀⟩ := hEmpty
      have ht := Finset.mem_filter.mp ht₀
      obtain ⟨z₀,hz₀,hF₀⟩ := Finset.mem_biUnion.mp ht.1
      have hsmall : r≤1/(2*(d:ℝ)) := by
        apply (le_div_iff₀ (by positivity : 0<2*(d:ℝ))).mpr
        have h := mul_le_mul_of_nonneg_right (le_max_left (2*(d:ℝ)) ((1+2*(d:ℝ))*(1+B+2*(d:ℝ)*C))) hr0
        change 2*(d:ℝ)*r≤A*r at h
        nlinarith
      obtain ⟨V,c',hV,hSlice⟩ := renGraph_product_plate_slice b δ C B e r hδ hC hB he hr U o y W k hW hk c
        t₀ ((hF z₀ hz₀).2 t₀ hF₀).1 (hSlope z₀ hz₀ t₀ hF₀) ht.2 hsmall
      let G := X.filter fun z=>‖Vᗮ.orthogonalProjection (renSampleCellCorner b 0 δ z-c')‖≤A*r
      have hsmall' : δ≤A*r := hr.trans (by simpa using mul_le_mul_of_nonneg_right hA1 hr0)
      have hGc : (G.card:ℝ)≤K*X.card*(A*r)^κ := hPlate c' V hV _ hsmall' (le_of_lt (lt_of_not_ge hAr))
      have hsub : S⊆G.biUnion fun z=>F (U.productPoint y z) := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        obtain ⟨z,hz,hzF⟩ := Finset.mem_biUnion.mp ht'.1
        refine Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩,hzF⟩
        exact (hSlice z (hX z hz) (hXbound z hz) t ((hF z hz).2 t hzF).2 ht'.2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0)
      have hc : S.card≤D*G.card := by
        calc
          _ ≤ (G.biUnion fun z=>F (U.productPoint y z)).card := Finset.card_le_card hsub
          _ ≤ ∑ z∈G,(F (U.productPoint y z)).card := Finset.card_biUnion_le
          _ = ∑ _z∈G,D := Finset.sum_congr rfl fun z hz=>(hF z (Finset.mem_filter.mp hz).1).1
          _ = _ := by simp [Nat.mul_comm]
      have hc' : (S.card:ℝ)≤(D:ℝ)*G.card := by exact_mod_cast hc
      calc
        _ ≤ (D:ℝ)*G.card := hc'
        _ ≤ D*(K*X.card*(A*r)^κ) := mul_le_mul_of_nonneg_left hGc (Nat.cast_nonneg D)
        _ = K*(D*X.card)*(A*r)^κ := by ring
        _ ≤ K*(L*T.card)*(A*r)^κ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hK0) (Real.rpow_nonneg (by positivity) _)
        _ = _ := by rw [←hArpow]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty,Finset.card_empty,Nat.cast_zero]
      positivity

end
end Falconer
