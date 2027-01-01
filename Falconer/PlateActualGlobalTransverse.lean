import Falconer.PlateActualSourceCover
import Falconer.PlateCanonicalTransverse

/-! Actual whole-source transverse covering: the local anchor is
chosen in the incident set, where the genuine derivative gap is known.
The frozen chart is used only on the convex collar intersected with
the small re-centered ball. -/
open Set Metric MeasureTheory
open scoped ContDiff ENNReal
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem plateActualGlobalTransverse_mass
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ (x x' : E) (Y S : Set E) (H H' : Submodule ℝ E)
      (M δ h R r F : ℝ) (k : ℕ) (μ : Measure E),
      Convex ℝ Y → S ⊆ Y → (∀ y ∈ Y, (x,y) ∈ K ∧ (x',y) ∈ K) →
      Y ⊆ closedBall 0 R → Module.finrank ℝ H = k →
      Module.finrank ℝ H' = k → 0 < M → 0 < δ → δ ≤ 1 →
      0 < h → max 1 M * (C*h) ≤ (δ/2/(2*M+2))/2 →
      0 ≤ R → 0 < r → 0 ≤ F →
      (∀ y, μ (closedBall y (4*(max 1 M)*(2*M+2)*r/(δ/2))) ≤ ENNReal.ofReal F) →
      (∀ y ∈ S, ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ r ∧
        ‖H'ᗮ.orthogonalProjection (Log (x',y))‖ ≤ r) →
      (∀ y ∈ S, ∃ T T' : E ≃L[ℝ] E,
        T.toContinuousLinearMap = plateActualSpatialD Log (x,y) ∧
        T'.toContinuousLinearMap = plateActualSpatialD Log (x',y) ∧
        ‖T.symm.toContinuousLinearMap‖ ≤ M ∧ ‖T'.symm.toContinuousLinearMap‖ ≤ M ∧
        δ < ‖plateOrthProj (plateActualTangent H T) - plateOrthProj (plateActualTangent H' T')‖) →
      μ S ≤ ENNReal.ofReal ((4*R/h+1)^Module.finrank ℝ E) *
        (ENNReal.ofReal ((8*R/r+1)^(k-1))*ENNReal.ofReal F) := by
  obtain ⟨C,hC,hlocal⟩ := plateCanonicalTransverse_local_mass Log hU hL hK hcK hsub
  refine ⟨C,hC,?_⟩
  intro x x' Y S H H' M δ h R r F k μ hy hs hdom hY hk hk' hM hδ hδ1 hh hscale hR hr hF hfrost hband hgap
  apply plateActualSourceCover_mass μ S hR hh (hs.trans hY)
  intro y hyS
  obtain ⟨T,T',hT,hT',hi,hi',hg⟩ := hgap y hyS
  let S₀ := Y ∩ closedBall y h
  have hc₀ : Convex ℝ S₀ := hy.inter (convex_closedBall y h)
  have hdom₀ : ∀ z ∈ S₀, (x,z) ∈ K ∧ (x',z) ∈ K := fun z hz => hdom z hz.1
  have hnorm : ∀ z ∈ S₀, ‖z‖ ≤ R := fun z hz => by simpa using mem_closedBall.mp (hY hz.1)
  have hsub₀ : S ∩ closedBall y h ⊆
      {z ∈ S₀ | ‖Hᗮ.orthogonalProjection (Log (x,z))‖ ≤ r ∧
        ‖H'ᗮ.orthogonalProjection (Log (x',z))‖ ≤ r} := by
    intro z hz
    exact ⟨⟨hs hz.1,hz.2⟩,hband z hz.1⟩
  exact (measure_mono hsub₀).trans
    (hlocal x x' y S₀ H H' T T' M δ h R r F k μ hc₀ (hdom y (hs hyS)).1
      (hdom y (hs hyS)).2 hdom₀ inter_subset_right hT hT' hk hk' hM hi hi' hδ hδ1 hg
      hh.le hscale hR hnorm hr hF hfrost)

/-- The constants in the source radius are chosen independently of scale. -/
theorem plateActualGlobalTransverse_small_c {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) :
    ∃ c > 0, max 1 M * (C*c) ≤ 1/(4*(2*M+2)) := by
  let c := (1:ℝ)/(4*(2*M+2)*max 1 M*(C+1))
  have hp : 0 < 4*(2*M+2)*max 1 M*(C+1) := by positivity
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  dsimp [c]
  apply (le_div_iff₀ (by positivity : 0 < 4*(2*M+2))).mpr
  rw [show max 1 M * (C * (1/(4*(2*M+2)*max 1 M*(C+1)))) * (4*(2*M+2)) =
      C/(C+1) by field_simp; ring]
  exact (div_le_one (by positivity)).mpr (by linarith)

/-- The actual global source and free-coordinate nets give the desired
power, with true frozen derivatives at each incident point. -/
theorem plateActualGlobalTransverse_power
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ (x x' : E) (Y S : Set E) (H H' : Submodule ℝ E)
      (M c R r α s L : ℝ) (k : ℕ) (μ : Measure E),
      Convex ℝ Y → S ⊆ Y → (∀ y ∈ Y, (x,y) ∈ K ∧ (x',y) ∈ K) →
      Y ⊆ closedBall 0 R → Module.finrank ℝ H = k →
      Module.finrank ℝ H' = k → 1 ≤ k → 0 < M → 0 < c →
      max 1 M*(C*c) ≤ 1/(4*(2*M+2)) →
      0 ≤ R → 0 < r → r ≤ 1 → 0 ≤ α → 0 ≤ L → s ≤ (Module.finrank ℝ E:ℝ) →
      (∀ y ρ, 0 ≤ ρ → μ (closedBall y ρ) ≤ ENNReal.ofReal (L*ρ^s)) →
      (∀ y ∈ S, ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ r ∧
        ‖H'ᗮ.orthogonalProjection (Log (x',y))‖ ≤ r) →
      (∀ y ∈ S, ∃ T T' : E ≃L[ℝ] E,
        T.toContinuousLinearMap = plateActualSpatialD Log (x,y) ∧
        T'.toContinuousLinearMap = plateActualSpatialD Log (x',y) ∧
        ‖T.symm.toContinuousLinearMap‖ ≤ M ∧ ‖T'.symm.toContinuousLinearMap‖ ≤ M ∧
        r^α < ‖plateOrthProj (plateActualTangent H T) - plateOrthProj (plateActualTangent H' T')‖) →
      μ S ≤ ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
        L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α)) := by
  obtain ⟨C,hC,hbase⟩ := plateActualGlobalTransverse_mass Log hU hL hK hcK hsub
  refine ⟨C,hC,?_⟩
  intro x x' Y S H H' M c R r α s L k μ hy hs hdom hY hk hk' hk1 hM hc hsmall
    hR hr hr1 hα hL0 hsd hfrost hband hgap
  let D := 8*(max 1 M)*(2*M+2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp : 0 < r^α := Real.rpow_pos_of_pos hr _
  have hp1 := Real.rpow_le_one hr.le hr1 hα
  have hscale : max 1 M*(C*(c*r^α)) ≤ (r^α/2/(2*M+2))/2 := by
    calc
      _ = (max 1 M*(C*c))*r^α := by ring
      _ ≤ (1/(4*(2*M+2)))*r^α := mul_le_mul_of_nonneg_right hsmall hp.le
      _ = _ := by field_simp [show 2*M+2 ≠ 0 by positivity, hp.ne'] <;> ring <;> simp
  have hrad : 4*(max 1 M)*(2*M+2)*r/(r^α/2) = D*r^(1-α) := by
    rw [Real.rpow_sub hr,Real.rpow_one]
    dsimp [D]
    field_simp
    <;> ring
  have hF : 0 ≤ L*(D*r^(1-α))^s := by positivity
  have hmass : ∀ y, μ (closedBall y (4*(max 1 M)*(2*M+2)*r/(r^α/2))) ≤
      ENNReal.ofReal (L*(D*r^(1-α))^s) := by
    intro y
    rw [hrad]
    exact hfrost y _ (by positivity)
  have h := hbase x x' Y S H H' M (r^α) (c*r^α) R r (L*(D*r^(1-α))^s) k μ
    hy hs hdom hY hk hk' hM hp hp1 (mul_pos hc hp) hscale hR hr hF hmass hband hgap
  apply h.trans
  have h₁ := plateActualMesh_power (Module.finrank ℝ E) hr hr1 hc hR hα
  have h₂ := plateActualMesh_power (k-1) hr hr1 (show 0 < (1:ℝ) by norm_num)
    (show 0 ≤ 2*R by positivity) (show 0 ≤ (1:ℝ) by norm_num)
  have h₂' : (8*R/r+1)^(k-1) ≤ (8*R+1)^(k-1)*r^(-((k:ℝ)-1)) := by
    simp only [Real.rpow_one,one_mul,div_one,mul_one,Nat.cast_sub hk1,Nat.cast_one] at h₂
    convert h₂ using 1 <;> ring
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (8*R/r+1)^(k-1)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*R/(c*r^α)+1)^Module.finrank ℝ E)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((4*R/c+1)^Module.finrank ℝ E*r^(-(Module.finrank ℝ E:ℝ)*α)) *
      (((8*R+1)^(k-1)*r^(-((k:ℝ)-1)))*(L*(D*r^(1-α))^s)) := by gcongr
    _ = ((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*L*D^s)*
      r^(s-(k:ℝ)+1-(s+(Module.finrank ℝ E:ℝ))*α) := by
        rw [← mul_assoc,plate_transverse_power hr hD]
    _ ≤ _ := mul_le_mul_of_nonneg_left (plate_transverse_exponent_relax hr hr1 hsd hα) (by positivity)


end
end Falconer
