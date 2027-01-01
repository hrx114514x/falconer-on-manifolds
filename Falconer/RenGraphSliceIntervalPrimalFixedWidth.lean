import Falconer.RenSliceIntervalGrid
import Falconer.RenGraphAffineSliceGrid
import Falconer.RenGraphRefineScaleIncidence
import Falconer.RenGraphPlateFrameTransfer
import Falconer.RenWeakCVSingleScaleFixedConstants
import Falconer.RenUniformSubpower

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped Topology
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- Actual last step of Ren 3.6: an interval of uniformly small
affine slices would produce a genuine normalized primal Furstenberg
graph, contradicted by the independently verified primal theorem.
The tube labels are only injectively rescaled by one fixed dyadic
factor. This is unconditional; the remaining sum-product issue is
producing such an interval from bad scalar labels. -/
theorem renGraph_affine_slice_interval_impossible_fixed_width
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0<d) (hk : k+2≤d)
    (q κ : ℝ) (hq : 0≤q) (hqk : q<(k:ℝ)+1)
    (hκ : 0<κ) (hκ1 : κ≤1) :
    ∃ σ>0,∀ By Bt : ℝ,0≤By → 0≤Bt → ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      ∀ (U : RenGraphNetTube d) (S : Finset (RenGraphNetTube d)) (a₁ a₂ : ℝ),
      (∀ t∈S,t.canonical ∧ t.chart=U.chart ∧ (∀ i,|t.sl δ i|≤1) ∧∀ i,|t.it δ i|≤Bt) →
      δ^(-2*q+σ)≤(S.card:ℝ) →
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k+1 → ∀ r≥δ,
        ((renPlateTubeBand S (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
          δ Wᗮ.orthogonalProjection c r).card:ℝ)≤δ^(-σ)*S.card*r^κ) →
      |a₁|≤By → |a₂|≤By → δ^σ≤a₂-a₁ →
      (∀ a∈Set.Icc a₁ a₂,((S.image (U.productSliceAddr δ a)).card:ℝ)≤δ^(-q-σ)) → False := by
  obtain ⟨ε,hε,hε4,hPrimalUniform⟩ := renBushGraph_singleScale_weak_fixed_constants (d:=d) (m:=k+2)
    hd (by omega) hk (by simpa using (show k+2-1≤d by omega)) 1 κ q (by norm_num)
    hκ hκ1 hq (by push_cast; linarith)
  let σ := ε/2
  have hσ : 0<σ := by positivity
  refine ⟨σ,hσ,?_⟩
  intro By Bt hBy hBt
  let B₀ := By+Bt+1
  obtain ⟨J,hJ⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop ((d:ℝ)*B₀)).exists
  let D : ℕ := 2^J
  have hD : 0<D := by positivity
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hD1 : (1:ℝ)≤D := by exact_mod_cast hD
  have hScale : (d:ℝ)*B₀≤D := by dsimp [D]; exact_mod_cast hJ
  let cT := (D:ℝ)^(-2*q)
  let CP := 2*By+1
  let A := (D:ℝ)^κ
  have hcT : 0<cT := Real.rpow_pos_of_pos hD' _
  have hCP : 0<CP := by dsimp [CP]; linarith
  have hA : 1≤A := Real.one_le_rpow hD1 hκ.le
  obtain ⟨R₀,hPrimal⟩ := hPrimalUniform cT CP A hcT hCP hA
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop R₀)
  obtain ⟨N₂,hN₂⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero σ hσ).eventually
    (gt_mem_nhds (show 0<1/(D:ℝ)^(1-ε) by positivity)))
  refine ⟨max N₁ N₂,?_⟩
  intro n hn
  dsimp only
  let δ := renDepthRadius n
  let δ' := δ/(D:ℝ)
  let R := (2:ℝ)^(n+J)
  have hδ : 0<δ := renDepthRadius_pos n
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδ' : 0<δ' := div_pos hδ hD'
  have hR : R₀≤R := (hN₁ n ((le_max_left _ _).trans hn)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hRe : R=(D:ℝ)*δ⁻¹ := by
    unfold R D δ renDepthRadius
    rw [pow_add,Nat.cast_pow,Nat.cast_ofNat,inv_pow,inv_inv,mul_comm]
  have hδe : δ'=R⁻¹ := by rw [hRe]; unfold δ'; rw [mul_inv_rev,inv_inv,div_eq_mul_inv]
  have hRp (s : ℝ) : R^s=(D:ℝ)^s*δ^(-s) := by
    rw [hRe,Real.mul_rpow hD'.le (inv_nonneg.mpr hδ.le),Real.inv_rpow hδ.le,Real.rpow_neg hδ.le]
  have hsmall : (D:ℝ)^(1-ε)*δ^σ≤1 := by
    exact (by simpa [mul_comm] using (le_div_iff₀ (Real.rpow_pos_of_pos hD' (1-ε))).mp (hN₂ n ((le_max_right _ _).trans hn)).le)
  intro U S a₁ a₂ hS hSsize hPlate ha₁ ha₂ hlen hImage
  have hSn : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast (Real.rpow_pos_of_pos hδ _).trans_le hSsize)
  obtain ⟨Y,hY,hYlo,hYhi,hYrange⟩ := renSlice_interval_grid δ σ By a₁ a₂ hδ hδ1 hBy ha₁ ha₂ hlen
  let o := fun _ : Fin d=>a₁
  have hYbound (y : ℤ) (hy : y∈Y) : |o U.chart+δ*(y:ℝ)|≤By := (hYrange y hy).2.2
  obtain ⟨P,G,hP,hPsize,hPbound,hHit,hAssigned⟩ := RenGraphNetTube.sliceGrid_graph U δ hδ o Y S hY hSn
    (fun t ht=>(hS t ht).2.1) (δ^(-q-σ)) By Bt hBy hBt hYbound
    (fun t ht=>(hS t ht).2.2.1) (fun t ht=>(hS t ht).2.2.2)
    (fun y hy=>hImage (o U.chart+δ*(y:ℝ)) ⟨(hYrange y hy).1,(hYrange y hy).2.1⟩)
  let o₀ := U.productOrigin o
  let o' := fun i=>o₀ i/(D:ℝ)
  let S' := S.image (RenGraphNetTube.refineScaleTag D)
  let G' := G.image (fun z=>(z.1,z.2.refineScaleTag D))
  obtain ⟨hS'card,hPbound',hCanon',hSlope',hHit',hAssigned'⟩ :=
    RenGraphNetTube.refineScaleTag_graph D hD δ 1 B₀ hδ (by dsimp [B₀]; positivity) hScale
      P S G o₀ (fun p hp i=>(hPbound p hp i).trans (by dsimp [B₀]; linarith))
      (fun t ht=>(hS t ht).1) (fun t ht i=>((hS t ht).2.2.1 i).trans (by norm_num))
      (by simpa [o₀] using hHit)
  have hS'n : S'.Nonempty := hSn.image _
  have hDegree' (t : RenGraphNetTube d) (ht : t∈S') :
      R^(1-ε)≤((RenGraphNetTube.tubeAssigned P G' t).card:ℝ) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    rw [hAssigned' u,hAssigned u hu,hRp]
    calc
      _ = δ^(-1+σ)*((D:ℝ)^(1-ε)*δ^σ) := by
        rw [show δ^(-1+σ)*((D:ℝ)^(1-ε)*δ^σ)=(D:ℝ)^(1-ε)*(δ^(-1+σ)*δ^σ) by ring,←Real.rpow_add hδ]
        congr 1 <;> dsimp [σ] <;> ring
      _ ≤ δ^(-1+σ)*1 := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hδ.le (-1+σ))
      _ ≤ _ := by simpa using hYlo
  have hS'size : cT*R^(2*q-ε)≤(S'.card:ℝ) := by
    rw [hS'card,hRp]
    calc
      _ = (D:ℝ)^(-ε)*δ^(-2*q+ε) := by unfold cT; rw [←mul_assoc,←Real.rpow_add hD']; congr 1 <;> ring
      _ ≤ δ^(-2*q+ε) := by
        have hDpow : (D:ℝ)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
        simpa using mul_le_mul_of_nonneg_right hDpow (Real.rpow_nonneg hδ.le (-2*q+ε))
      _ ≤ δ^(-2*q+σ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [σ]; linarith)
      _ ≤ _ := hSsize
  have hP'size : (P.card:ℝ)≤CP*R^(q+1+ε) := by
    calc
      _ ≤ (Y.card:ℝ)*δ^(-q-σ) := hPsize
      _ ≤ (CP/δ)*δ^(-q-σ) := mul_le_mul_of_nonneg_right hYhi (Real.rpow_nonneg hδ.le _)
      _ = CP*δ^(-q-1-σ) := by
        rw [div_eq_mul_inv,←Real.rpow_neg_one, mul_assoc,←Real.rpow_add hδ]
        congr 1 <;> ring
      _ ≤ CP*δ^(-(q+1+ε)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [σ]; linarith)) hCP.le
      _ ≤ _ := by rw [hRp]; apply mul_le_mul_of_nonneg_left _ hCP.le
                  simpa using mul_le_mul_of_nonneg_right (Real.one_le_rpow hD1 (by linarith : 0≤q+1+ε)) (Real.rpow_nonneg hδ.le _)
  have hPlateStd := renGraph_plate_profile_standard_frame b δ δ κ (δ^(-σ)) S (k+1) hPlate
  have hPlate' (c : E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k+1) (r : ℝ) (hr : δ'≤r) :
      ((renPlateTubeBand S' (fun t=>t.physicalPerpAnchor (renBushStdFrame d) δ')
        (fun t=>t.physicalAxis (renBushStdFrame d) δ') ((⌈2*(d:ℝ)*1⌉₊:ℝ)*δ') Wᗮ.orthogonalProjection c r).card:ℝ)≤
        A*(δ')^(-ε)*S'.card*r^κ := by
    let X := renPlateTubeBand S' (fun t=>t.physicalPerpAnchor (renBushStdFrame d) δ')
        (fun t=>t.physicalAxis (renBushStdFrame d) δ') ((⌈2*(d:ℝ)*1⌉₊:ℝ)*δ') Wᗮ.orthogonalProjection c r
    let Z := renPlateTubeBand S' (fun t=>t.physicalPerpAnchor (renBushStdFrame d) δ')
        (fun t=>t.physicalAxis (renBushStdFrame d) δ') δ' Wᗮ.orthogonalProjection c r
    have hthick : δ'≤((⌈2*(d:ℝ)*1⌉₊:ℝ)*δ') := by
      have h1 : (1:ℝ)≤d := by exact_mod_cast hd
      exact (by norm_num : δ'=1*δ').le.trans (mul_le_mul_of_nonneg_right
        ((by linarith : (1:ℝ)≤2*(d:ℝ)*1).trans (Nat.le_ceil _)) hδ'.le)
    have hsub : X⊆Z := by
      intro t ht
      obtain ⟨htS,htP⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨htS,?_⟩
      intro y hy
      obtain ⟨s,hs,hnear⟩ := hy
      exact htP y ⟨s,hs,hnear.trans hthick⟩
    have hZ := RenGraphNetTube.refineScaleTag_plate_profile D hD δ δ κ (δ^(-σ)) hδ hκ.le
      (renBushStdFrame d) S (k+1) hPlateStd c W hW r hr
    have hp : δ^(-σ)≤(δ')^(-ε) := by
      have hR0 : 0<R := by rw [hRe]; positivity
      have he : δ'^(-ε)=R^ε := by rw [hδe,Real.inv_rpow hR0.le,Real.rpow_neg hR0.le,inv_inv]
      rw [he,hRp]
      exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -ε≤-σ by dsimp [σ]; linarith)).trans
        (by simpa using mul_le_mul_of_nonneg_right (Real.one_le_rpow hD1 hε.le) (Real.rpow_nonneg hδ.le (-ε)))
    change (X.card:ℝ)≤_
    calc
      _ ≤ (Z.card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ δ^(-σ)*A*S'.card*r^κ := hZ
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hD'.le κ))
        (Nat.cast_nonneg _)) (Real.rpow_nonneg (hδ'.le.trans hr) _)
  apply hPrimal (n+J) hR P S' G' o' hP hS'n
  · intro p hp
    change ‖renBushPhysicalCenter (renBushStdFrame d) o' R⁻¹ p‖≤1
    rw [←hδe]
    exact hPbound' p hp
  · exact hCanon'
  · intro t ht i
    change |t.sl R⁻¹ i|≤2
    rw [←hδe]
    exact hSlope' t ht i
  · intro p hp t ht hG
    change t.hit R⁻¹ (1*R⁻¹) (RenGraphNetTube.gridPoint o' R⁻¹ p)
    rw [←hδe]
    exact hHit' p hp t ht hG
  · exact hDegree'
  · exact hS'size
  · exact hP'size
  · intro p hp W hW r hr hr1
    have hr' : δ'≤r := by rw [hδe]; exact hr
    have hW' : Module.finrank ℝ W=k+1 := hW.trans (by omega)
    have h := hPlate' (renBushPhysicalCenter (renBushStdFrame d) o' δ' p) W hW' r hr'
    rw [hδe] at h
    exact h

end
end Falconer
