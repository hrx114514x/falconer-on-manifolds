import Falconer.RenActualBushMargins

/-! End-to-end single-scale graph theorem. The only remaining analytic
premise is the unit/scaled multilinear Carbery--Valdimarsson theorem
at the specified dimension and number of tube families. -/
open Filter Set MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace BigOperators
namespace Falconer
noncomputable section
open Classical
variable {d m : ℕ}

/-- For sufficiently fine dyadic mesh, the original canonical graph
tube hypotheses are incompatible with the hypothetical too-small
occupied point count. One epsilon is fixed before every finite graph,
and all geometry, plate, bush, tuple and Gram costs are derived. -/
theorem renBushGraph_singleScale_CV
    (hd : 0 < d) (hm : 2 ≤ m) (hdim : m-1 ≤ Module.finrank ℝ (RenKakeyaSpace d))
    (C κ s cT CP A K : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 0 ≤ s) (hs' : s < (m:ℝ)-1)
    (hcT : 0 < cT) (hCP : 0 < CP) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (hCV : renCarberyValdimarssonBound d m (ENNReal.ofReal K)) :
    ∃ ε > (0:ℝ), ε < 1/4 ∧ ∃ R₀ : ℝ,
      ∀ N : ℕ, R₀ ≤ (2:ℝ)^N →
        let R := (2:ℝ)^N
        let δ := R⁻¹
        ∀ (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
          (G : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (o : Fin d → ℝ),
          P.Nonempty → S.Nonempty →
          (∀ p ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ p‖ ≤ 1) →
          (∀ t ∈ S, t.canonical) → (∀ t ∈ S, ∀ j, |t.sl δ j| ≤ 2) →
          (∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
            t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) →
          (∀ t ∈ S, R^(1-ε) ≤ ((RenGraphNetTube.tubeAssigned P G t).card:ℝ)) →
          cT*R^(2*s-ε) ≤ (S.card:ℝ) →
          (P.card:ℝ) ≤ CP*R^(s+1+ε) →
          (∀ p ∈ P, ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
            ∀ w : ℝ, 0 < w → w ≤ 1 →
            ((renPlateTubeBand S (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
              (fun t => t.physicalAxis (renBushStdFrame d) δ)
              ((⌈2*(d:ℝ)*C⌉₊:ℝ)*δ) Vᗮ.orthogonalProjection
              (renBushPhysicalCenter (renBushStdFrame d) o δ p) w).card:ℝ) ≤
                A*δ^(-ε)*(S.card:ℝ)*w^κ) → False := by
  classical
  let Q := 2*(d:ℝ)
  let CM := 2*renBushPairConst d C
  let cB := 1/(32*renBushPairConst d C)
  let cΔ := (1/2:ℝ)^m/2
  let CK := K*(2*(d:ℝ)*(C+1))^d
  have hpair := renBushPairConst_pos d hd C hC
  have hCM : 0<CM := by dsimp [CM]; positivity
  have hcB : 0<cB := by dsimp [cB]; positivity
  have hcΔ : 0<cΔ := by dsimp [cΔ]; positivity
  have hCK : 0≤CK := by dsimp [CK]; positivity
  obtain ⟨ε,hε,hε1,hGramExp,hclose⟩ := renFurst_close_gram (q:=Q) (κ:=κ) (s:=s) (cT:=cT)
    (CP:=CP) (CM:=CM) (cB:=cB) (cΔ:=cΔ) (CK:=CK) m hm
    (by dsimp [Q]; positivity) hκ hκ1 hs hs' hcT hCP hCM hcB hcΔ hCK
  obtain ⟨hChoose,hmarg⟩ := renBushGraph_eventual_margins hd hm hC hε hε1 hκ hcT hCP hA hGramExp
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hmarg.and hclose)
  refine ⟨ε,hε,hε1,R₀,?_⟩
  intro N hN R δ P S G o hP hS hbound hCanon hSlope hHit hTube hTsize hPsize hPlate
  have hh := hR₀ R hN
  obtain ⟨hFar,hNear,hPlateScale,hGram⟩ := hh.1
  obtain ⟨M,B,V,Δ,hM,hB,hV,hRich,hMexp,hbase,hbush,hcount,hwedge,hKakeya⟩ :=
    renBushGraph_scale_data (m:=m) P S G o hP hS hd hm hdim N (R:=R) (δ:=δ) rfl rfl
      hC hε hκ hκ1 hcT hCP hA hK hChoose hbound hCanon hSlope hHit hTube hTsize hPsize hPlate
      hFar hNear hPlateScale hGram hCV
  exact hh.2 (S.card:ℝ) (renBushInc P S (fun p t => (p,t)∈G)) (P.card:ℝ) M
    ((renBushCenters P S (fun p t => (p,t)∈G)).card:ℝ) B V Δ
    (by positivity) (by positivity) hB hV hM hTsize hRich hPsize hMexp hbase hbush hcount hwedge hKakeya

end
end Falconer
