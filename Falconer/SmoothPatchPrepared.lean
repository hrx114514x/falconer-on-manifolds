import Falconer.SmoothPatchRetained
import Falconer.SmoothPatchActualEnergy

/-! Prepared retained relations for the actual charged transverse
patch: original Frostman means pay all dyadic bad fibres and both
orientations have the required cap bounds. -/
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem smoothPatch_actual_prepared
    (G : E → E →L[ℝ] E) (Log : E × E → E) (V : Set (E × E))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0)
    (h₁ : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ V)
    (h₂ : ∀ x ∈ A, ∀ y ∈ B, (y,x) ∈ V)
    (hsep : Disjoint A B)
    (hπ : Measurable (smoothPatchBorelDirection G Log V))
    (s t S σ R Kx Ky L C : ℝ) (ht : 0 ≤ t) (hst : t < s)
    (hSt : S < t) (hR : 0 < R) (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky)
    (hL : 0 < L) (hC : 0 < C)
    (hFx : ∀ x : E, ∀ a : ℝ, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (Kx*a^t))
    (hFy : ∀ y : E, ∀ a : ℝ, 0 < a → ν (closedBall y a) ≤ ENNReal.ofReal (Ky*a^s))
    (hInv : ∀ x ∈ A, ∀ y ∈ B, ∀ w ∈ B, dist y w ≤ L *
      dist (smoothPatchMetricDirection G Log (x,y)) (smoothPatchMetricDirection G Log (x,w)))
    (hcap : ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ B, x ≠ z → ∀ r ≥ 0,
      ‖smoothPatchMetricDirection G Log (y,x) - smoothPatchMetricDirection G Log (y,z)‖ ≤ r →
      ‖smoothPatchMetricDirection G Log (x,z) - smoothPatchMetricDirection G Log (x,y)‖ ≤ C*r/dist x z ∨
      ‖smoothPatchMetricDirection G Log (x,z) - (-smoothPatchMetricDirection G Log (x,y))‖ ≤ C*r/dist x z)
    (N : ℕ) :
    let π := smoothPatchBorelDirection G Log V
    let Γ := smoothPatchRetained μ π A B R S σ N
    let D := (max 1 (2*Ky*(2*L*C)^s))*Kx*(2:ℝ)^t/(1-(2:ℝ)^(t-s))
    MeasurableSet Γ ∧ (μ.prod ν) Γᶜ ≤ ENNReal.ofReal (D*R^(-σ/2)/(1-(2:ℝ)^(-(t-S)))) ∧
    (∀ x v : E, ∀ q ≥ 0, ν {y | (x,y) ∈ Γ ∧ dist (π (x,y)) v ≤ q} ≤
      ENNReal.ofReal (Ky*(2*L*q)^s)) ∧
    (∀ y v : E, ∀ n ∈ Finset.range N,
      μ {x | (x,y) ∈ Γ ∧ dist (π (y,x)) v ≤ ((2:ℝ)^(-(n:ℝ)))/2} ≤
        ENNReal.ofReal (R^(σ/2)*((2:ℝ)^(-(n:ℝ)))^S)) := by
  dsimp only
  let π := smoothPatchBorelDirection G Log V
  have hpos : 0 < 1-(2:ℝ)^(t-s) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hst))
  let D := (max 1 (2*Ky*(2*L*C)^s))*Kx*(2:ℝ)^t/(1-(2:ℝ)^(t-s))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmean (r : ℝ) (hr : 0 < r) (x : E) (hx : x ∈ A) :
      (∫⁻ y, μ {z | dist (π (y,x)) (π (y,z)) ≤ r} ∂ν) ≤ ENNReal.ofReal (D*r^t) := by
    refine (smoothPatch_actual_supported_cap_mean G Log V μ ν A B hμ hν h₁ h₂ hsep hπ
      r s t Kx Ky L C hr ht hst hKx hKy hL hC hFx hFy hInv
      (fun x hx z hz y hy hne => hcap x hx z hz y hy hne r hr.le) x hx).trans_eq ?_
    congr 1
    dsimp [D]
    ring
  refine ⟨smoothPatchRetained_measurable μ π hπ A B hA hB R S σ N,
    smoothPatch_retained_loss μ ν A B hμ hν π hπ R S σ D t hR hD hSt N
      (fun n _ x hx => hmean _ (by positivity) x hx),?_,?_⟩
  · intro x v q hq
    by_cases hx : x ∈ A
    · have hsub :
        {y | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧ dist (π (x,y)) v ≤ q} ⊆
          {y | y ∈ B ∧ dist (smoothPatchMetricDirection G Log (x,y)) v ≤ q} := by
        intro y hy
        have hby : y ∈ B := hy.1.1.2
        have hne : x ≠ y := by
          intro he
          subst y
          exact Set.disjoint_left.mp hsep hx hby
        refine ⟨hby,?_⟩
        have hh := hy.2
        change dist (smoothPatchBorelDirection G Log V (x,y)) v ≤ q at hh
        rwa [smoothPatchBorelDirection_eq G Log V x y (h₁ x hx y hby) hne] at hh
      exact (measure_mono hsub).trans
        (smoothPatch_one_cap_mass ν B (fun y => smoothPatchMetricDirection G Log (x,y))
          s Ky L q (ht.trans_lt hst) hKy hL hq hFy (hInv x hx) v)
    · have he : {y | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧ dist (π (x,y)) v ≤ q} = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.2
        exact fun y hy => hx hy.1.1.1
      rw [he,measure_empty]
      exact bot_le
  · exact fun y v n hn => smoothPatch_retained_cap μ π A B R S σ N n hn y v
end Falconer
