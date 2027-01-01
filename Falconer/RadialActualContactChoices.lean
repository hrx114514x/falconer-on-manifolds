import Falconer.RadialActualSelectedBad
import Falconer.RadialActualProfileUpper

/-! Select the fixed mesh size and every finite contact only after
choosing the original measure exponents and a common positive
reserved gap. All source trimming and profile bounds are actual. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}

theorem radialFixedMesh_choices_eventual
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hroot : μ C.carrier=1)
    {K s t q err lam β h : ℝ} (hK : 0≤K) (hq : 0≤q) (hqt : q<t) (hts : t<s)
    (hsd : s≤d) (herr : 0<err) (herr' : err≤(s-t)/4)
    (hlam : 0<lam) (hβ : β≤lam/2)
    (hh : 0<h) (hhH : h<radialContactH s t q d)
    (hA : 0<radialContactA s t d)
    (hF : ∀ y r, 0<r → μ (closedBall y r) ≤ ENNReal.ofReal (K*r^s)) :
    ∃ M : ℕ, 0<M ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      0<N ∧ (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam ∧
      1/(N:ℝ) ≤ radialContactH s t q d ∧
      h ≤ radialContactH s t q d-1/(N:ℝ) ∧
      2/(N:ℝ) ≤ radialContactA s t d/2 ∧
      μ (C.radialFixedMeshBad μ lam N M) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-β)) ∧
      let R := (2:ℝ)^N
      let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
      let label := C.radialOriginalLabel μ R lam (radialFixedDepthMesh N M)
      ∃ ref : List ℕ → List (Fin d → Bool), ∃ a b : List ℕ → ℕ,
        (∀ l ∈ P.image label, ref l ∈ P ∧ label (ref l)=l ∧
          C.radialFixedContactValid μ lam N (ref l) s t q err (a l) (b l)) ∧
        (∀ l, a l ≤ b l ∧ b l ≤ N) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (2*(d:ℝ)/lam))
  have hM1 : (1:ℝ) < M := (le_max_left _ _).trans_lt hM
  have hMp : 0<M := by exact_mod_cast (zero_lt_one.trans hM1)
  have hMr : 0<(M:ℝ) := by exact_mod_cast hMp
  have hMd : (d:ℝ)*(1/(M:ℝ)) ≤ lam/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hMr).mpr
    have h := (div_lt_iff₀ hlam).mp ((le_max_right _ _).trans_lt hM)
    nlinarith
  obtain ⟨B,hB⟩ := exists_nat_gt (((d:ℝ)+lam)/lam)
  have hB' : (d:ℝ)+lam≤(B:ℝ)*lam := (div_le_iff₀ hlam).mp hB.le
  obtain ⟨NF,hNF⟩ := C.radialAncestorMass_frostman_eventual μ hK herr hF
  obtain ⟨NT,hNT⟩ := C.radialFixedMeshBad_eventual μ hroot hlam M B hMp hB'
  let X := max (max 1 (2*(d:ℝ)/lam))
    (max (1/(radialContactH s t q d-h)) (4/radialContactA s t d))
  obtain ⟨NN,hNN⟩ := exists_nat_gt X
  refine ⟨M,hMp,max (max NF NT) NN,?_⟩
  intro N hN
  have hNX : X < (N:ℝ) := hNN.trans_le (by exact_mod_cast (le_max_right _ _).trans hN)
  have hN1 : (1:ℝ) < N := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hNX
  have hNp : 0<N := by exact_mod_cast (zero_lt_one.trans hN1)
  have hNr : 0<(N:ℝ) := by exact_mod_cast hNp
  have hNd : (d:ℝ)*(1/(N:ℝ)) ≤ lam/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hNr).mpr
    have h := (div_lt_iff₀ hlam).mp (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hNX)
    nlinarith
  have hgap : (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam := by rw [mul_add]; linarith
  have hHgap : 0<radialContactH s t q d-h := sub_pos.mpr hhH
  have hhN : 1/(N:ℝ) ≤ radialContactH s t q d-h := by
    apply (div_le_iff₀ hNr).mpr
    have h := (div_lt_iff₀ hHgap).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hNX)
    nlinarith
  have hAmesh : 2/(N:ℝ) ≤ radialContactA s t d/2 := by
    apply (div_le_iff₀ hNr).mpr
    have h := (div_lt_iff₀ hA).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hNX)
    nlinarith
  have htrim := (hNT N ((le_max_right NF NT).trans ((le_max_left _ _).trans hN))).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (by linarith : -lam/2≤-β)))
  refine ⟨hNp,hgap,by linarith,by linarith,hAmesh,htrim,?_⟩
  apply C.radialFixedContact_select_all μ hroot lam hlam N M hNp
    s t q err hq hqt hts hsd herr'
  · intro p hp i hi
    exact hNF N ((le_max_left NF NT).trans ((le_max_left _ _).trans hN)) p
      (C.radialRetainedLeaves_length μ _ _ p hp) i hi
  · linarith

end
end FrostmanCube
end Falconer
