import Falconer.RadialEuclideanTwoCap
import Falconer.RadialOuterContact

/-! Reverse-fibre angular mass in the outer contact estimate, using the
actual Euclidean-normalized Log's two-point geometry. The restriction is
the original pin marginal at the original witness, not a normalized
conditional pin law. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]

theorem radial_reverse_original_cap
    (ν : Measure E) [IsProbabilityMeasure ν]
    (Log : E × E → E) (Γ : Set (E × E)) (z z' : E) (h : ℝ)
    {N : ℕ} {q ε K : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hh : 0 ≤ h) (hzz : z ≠ z')
    (hscale : radialDepthRadius N ≤ K*h/dist z z')
    (hcap : ∀ w r, radialDepthRadius N ≤ r → r ≤ 1 →
      ν ({p | (z,p) ∈ Γ} ∩ radialLogDirection Log z ⁻¹' closedBall w r) ≤
        ENNReal.ofReal ((2:ℝ)^(ε*N)*r^q))
    (hgeo : ∀ p, (z,p) ∈ Γ →
      dist (radialLogDirection Log p z) (radialLogDirection Log p z') ≤ h →
        dist (radialLogDirection Log z p) (radialLogDirection Log z z') ≤ K*h/dist z z' ∨
        dist (radialLogDirection Log z p) (-radialLogDirection Log z z') ≤ K*h/dist z z') :
    ν ({p | (z,p) ∈ Γ} ∩ {p | dist (radialLogDirection Log p z)
      (radialLogDirection Log p z') ≤ h}) ≤
        ENNReal.ofReal (2*(2:ℝ)^(ε*N)*(K*h/dist z z')^q) := by
  let r := K*h/dist z z'
  have hr : 0 < r := (radialDepthRadius_pos N).trans_le hscale
  by_cases hr1 : r ≤ 1
  · let A := {p | (z,p) ∈ Γ} ∩ radialLogDirection Log z ⁻¹' closedBall (radialLogDirection Log z z') r
    let B := {p | (z,p) ∈ Γ} ∩ radialLogDirection Log z ⁻¹' closedBall (-radialLogDirection Log z z') r
    have hsub : {p | (z,p) ∈ Γ} ∩ {p | dist (radialLogDirection Log p z)
      (radialLogDirection Log p z') ≤ h} ⊆ A ∪ B := by
      intro p hp
      rcases hgeo p hp.1 hp.2 with ha | hb
      · exact Or.inl ⟨hp.1,ha⟩
      · exact Or.inr ⟨hp.1,hb⟩
    calc
      _ ≤ ν A+ν B := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((2:ℝ)^(ε*N)*r^q)+ENNReal.ofReal ((2:ℝ)^(ε*N)*r^q) :=
        add_le_add (hcap _ _ hscale hr1) (hcap _ _ hscale hr1)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; unfold r; ring
  · have hpow : 1 ≤ r^q := Real.one_le_rpow (le_of_lt (lt_of_not_ge hr1)) hq
    have hpow' : 1 ≤ (2:ℝ)^(ε*N) := Real.one_le_rpow (by norm_num) (by positivity)
    exact (measure_mono (subset_univ _)).trans (by
      rw [measure_univ,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr hpow') (sub_nonneg.mpr hpow)]))

/-- Explicit uniform annular form. A larger cap may extend beyond radius
one; the argument uses mass at most one there. The upper annulus radius
ensures the tested radius is no finer than the original resolution. -/
theorem radial_reverse_original_annulus
    (ν : Measure E) [IsProbabilityMeasure ν]
    (Log : E × E → E) (Γ : Set (E × E)) (z z' : E)
    {N : ℕ} {q ε K C D : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hK : 0 < K) (hC : 0 < C) (hD : 1 ≤ D)
    {v w : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) (hv : v ≤ N)
    (hzz : z ≠ z')
    (hlo : (2:ℝ)^(-w)/D ≤ dist z z')
    (hhi : dist z z' ≤ D*(2:ℝ)^(-w))
    (hsize : D ≤ K*C)
    (hcap : ∀ a t, radialDepthRadius N ≤ t → t ≤ 1 →
      ν ({p | (z,p) ∈ Γ} ∩ radialLogDirection Log z ⁻¹' closedBall a t) ≤
        ENNReal.ofReal ((2:ℝ)^(ε*N)*t^q))
    (hgeo : ∀ p, (z,p) ∈ Γ →
      dist (radialLogDirection Log p z) (radialLogDirection Log p z') ≤ C*(2:ℝ)^(-v) →
        dist (radialLogDirection Log z p) (radialLogDirection Log z z') ≤ K*(C*(2:ℝ)^(-v))/dist z z' ∨
        dist (radialLogDirection Log z p) (-radialLogDirection Log z z') ≤ K*(C*(2:ℝ)^(-v))/dist z z') :
    ν ({p | (z,p) ∈ Γ} ∩ {p | dist (radialLogDirection Log p z)
      (radialLogDirection Log p z') ≤ C*(2:ℝ)^(-v)}) ≤
        ENNReal.ofReal ((2*(K*C*D)^q)*(2:ℝ)^(ε*N-q*(v-w))) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hd : 0 < dist z z' := dist_pos.mpr hzz
  have hscale : radialDepthRadius N ≤ K*(C*(2:ℝ)^(-v))/dist z z' := by
    apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ radialDepthRadius N * (D*(2:ℝ)^(-w)) :=
        mul_le_mul_of_nonneg_left hhi (radialDepthRadius_pos N).le
      _ ≤ (2:ℝ)^(-v)*D := by
        have hb : radialDepthRadius N * (2:ℝ)^(-w) ≤ (2:ℝ)^(-v) := by
          rw [radialDepthRadius,← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hb hD0.le]
      _ ≤ (2:ℝ)^(-v)*(K*C) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by ring
  have hmass := radial_reverse_original_cap ν Log Γ z z' (C*(2:ℝ)^(-v))
    hq hε hK.le (by positivity) hzz hscale hcap hgeo
  have hradius : K*(C*(2:ℝ)^(-v))/dist z z' ≤ K*C*D*(2:ℝ)^(-(v-w)) := by
    have hp : 0 < (2:ℝ)^(-w)/D := by positivity
    calc
      _ ≤ K*(C*(2:ℝ)^(-v))/((2:ℝ)^(-w)/D) :=
        div_le_div_of_nonneg_left (by positivity) hp hlo
      _ = _ := by
        rw [div_div_eq_mul_div,show K*(C*(2:ℝ)^(-v))*D = (K*C*D)*(2:ℝ)^(-v) by ring,
          mul_div_assoc,← Real.rpow_sub (by norm_num)]
        congr 2 <;> ring
  apply hmass.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2*(2:ℝ)^(ε*N)*(K*C*D*(2:ℝ)^(-(v-w)))^q :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hradius hq) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ K*C*D) (by positivity),
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [show ε*(N:ℝ)-q*(v-w) = ε*(N:ℝ)+(-(v-w))*q by ring,
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring

/-- In the actual compact separated patches, the checked geometric
two-point theorem supplies the previous annulus estimate's entire
directional containment. Here the original relation is source × pin. -/
theorem radial_reverse_actual_collar_annulus
    (ν : Measure E) [IsProbabilityMeasure ν] (Log : E × E → E)
    {K δ : ℝ} (hK : 0 < K)
    (x₀ : E) (P Z : Set E)
    (hP : P ⊆ closedBall x₀ δ) (hZ : Z ⊆ closedBall x₀ δ)
    (hsep : Disjoint P Z)
    (hgeo : ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
      ‖radialLogDirection Log y x-radialLogDirection Log y x'‖ ≤ r →
        ‖radialLogDirection Log x x'-radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
        ‖radialLogDirection Log x x'-(-radialLogDirection Log x y)‖ ≤ K*r/dist x x')
    (Γ : Set (E × E)) (hΓ : Γ ⊆ Z ×ˢ P)
    (z z' : E) (hz : z ∈ Z) (hz' : z' ∈ Z)
    {N : ℕ} {q ε C D : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hC : 0 < C) (hD : 1 ≤ D)
    {v w : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) (hv : v ≤ N)
    (hzz : z ≠ z')
    (hlo : (2:ℝ)^(-w)/D ≤ dist z z')
    (hhi : dist z z' ≤ D*(2:ℝ)^(-w))
    (hsize : D ≤ K*C)
    (hcap : ∀ a t, radialDepthRadius N ≤ t → t ≤ 1 →
      ν ({p | (z,p) ∈ Γ} ∩ radialLogDirection Log z ⁻¹' closedBall a t) ≤
        ENNReal.ofReal ((2:ℝ)^(ε*N)*t^q)) :
    ν ({p | (z,p) ∈ Γ} ∩ {p | dist (radialLogDirection Log p z)
      (radialLogDirection Log p z') ≤ C*(2:ℝ)^(-v)}) ≤
        ENNReal.ofReal ((2*(K*C*D)^q)*(2:ℝ)^(ε*N-q*(v-w))) := by
  apply radial_reverse_original_annulus ν Log Γ z z' hq hε hK hC hD hw hwv hv hzz hlo hhi hsize hcap
  intro p hp hclose
  have hpP := (hΓ hp).2
  have hpz : p ≠ z := fun h => (Set.disjoint_left.mp hsep hpP) (h.symm ▸ hz)
  have hpz' : p ≠ z' := fun h => (Set.disjoint_left.mp hsep hpP) (h.symm ▸ hz')
  have h := hgeo z (hZ hz) z' (hZ hz') p (hP hpP) hzz hpz hpz' (C*(2:ℝ)^(-v))
    (by positivity) (by simpa [dist_eq_norm] using hclose)
  rcases h with h | h
  · left
    rw [dist_comm,dist_eq_norm]
    exact h
  · right
    rw [dist_eq_norm,show radialLogDirection Log z p-(-radialLogDirection Log z z') =
      radialLogDirection Log z z'-(-radialLogDirection Log z p) by abel]
    exact h


end
end Falconer
