import Falconer.SmoothPatchEnergy

/-! Inverse-Lipschitz patch directions convert the two antipodal caps
into a two-ball estimate on the *original* Frostman law. Neither cap
center needs to be in the image of the patch, and no measurable choice
of preimages is required. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer

variable {Y X H G : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
  [PseudoMetricSpace X] [PseudoMetricSpace H] [PseudoMetricSpace G]

theorem smoothPatch_closedBall_zero_mass (ν : Measure Y) (s K : ℝ)
    (hs : 0 < s) (hK : 0 ≤ K)
    (hF : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (K*a^s)) (y : Y) :
    ν (closedBall y 0) = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have he : 0 < (ε : ℝ) := by exact_mod_cast hε
  let a := ((ε : ℝ)/(K+1))^s⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos he (by linarith)) _
  refine (measure_mono (closedBall_subset_closedBall ha.le)).trans ((hF y a ha).trans ?_)
  have hp : a^s = (ε : ℝ)/(K+1) :=
    Real.rpow_inv_rpow (div_nonneg he.le (by linarith)) hs.ne'
  change ENNReal.ofReal (K*a^s) ≤ 0 + (ε : ℝ≥0∞)
  rw [zero_add, hp, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < K+1)).mpr
  nlinarith

/-- Every nonempty inverse image of a radius-q cap fits in a radius
2Lq ball centered at an actual preimage point. -/
theorem smoothPatch_one_cap_mass (ν : Measure Y) (S : Set Y) (f : Y → G)
    (s K L q : ℝ) (hs : 0 < s) (hK : 0 ≤ K) (hL : 0 < L) (hq : 0 ≤ q)
    (hF : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (K*a^s))
    (hInv : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ L * dist (f y) (f z))
    (v : G) :
    ν {y | y ∈ S ∧ dist (f y) v ≤ q} ≤ ENNReal.ofReal (K*(2*L*q)^s) := by
  let A := {y | y ∈ S ∧ dist (f y) v ≤ q}
  by_cases h : A.Nonempty
  · obtain ⟨a, ha⟩ := h
    have hsub : A ⊆ closedBall a (2*L*q) := by
      intro y hy
      change y ∈ S ∧ dist (f y) v ≤ q at hy
      change a ∈ S ∧ dist (f a) v ≤ q at ha
      rw [mem_closedBall]
      calc
        dist y a ≤ L * dist (f y) (f a) := hInv y hy.1 a ha.1
        _ ≤ L * (q+q) := by
          apply mul_le_mul_of_nonneg_left _ hL.le
          calc
            _ ≤ dist (f y) v + dist v (f a) := dist_triangle _ _ _
            _ ≤ _ := add_le_add hy.2 (by rw [dist_comm]; exact ha.2)
        _ = _ := by ring
    apply (measure_mono hsub).trans
    rcases hq.eq_or_lt with heq | hpos
    · rw [← heq, mul_zero, smoothPatch_closedBall_zero_mass ν s K hs hK hF a]
      exact bot_le
    · exact hF a _ (by positivity)
  · have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change ν A ≤ _
    rw [he, measure_empty]
    exact bot_le

/-- The two-cap covering argument uses the full original probability
law; the complement of the patch may be discarded only if null. -/
theorem smoothPatch_two_cap_mass (ν : Measure Y) (S A : Set Y) (f : Y → G)
    (s K L q : ℝ) (hs : 0 < s) (hK : 0 ≤ K) (hL : 0 < L) (hq : 0 ≤ q)
    (hF : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (K*a^s))
    (hInv : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ L * dist (f y) (f z))
    (hS : ν Sᶜ = 0) (v w : G)
    (hcap : ∀ y ∈ A, y ∈ S → dist (f y) v ≤ q ∨ dist (f y) w ≤ q) :
    ν A ≤ ENNReal.ofReal (2*K*(2*L*q)^s) := by
  let B := {y | y ∈ S ∧ dist (f y) v ≤ q}
  let D := {y | y ∈ S ∧ dist (f y) w ≤ q}
  have hsub : A ⊆ (B ∪ D) ∪ Sᶜ := by
    intro y hy
    by_cases h : y ∈ S
    · rcases hcap y hy h with hv | hw
      · exact Or.inl (Or.inl ⟨h,hv⟩)
      · exact Or.inl (Or.inr ⟨h,hw⟩)
    · exact Or.inr h
  calc
    ν A ≤ ν ((B ∪ D) ∪ Sᶜ) := measure_mono hsub
    _ ≤ ν (B ∪ D) + ν Sᶜ := measure_union_le _ _
    _ = ν (B ∪ D) := by rw [hS, add_zero]
    _ ≤ ν B + ν D := measure_union_le _ _
    _ ≤ ENNReal.ofReal (K*(2*L*q)^s) + ENNReal.ofReal (K*(2*L*q)^s) :=
      add_le_add (smoothPatch_one_cap_mass ν S f s K L q hs hK hL hq hF hInv v)
        (smoothPatch_one_cap_mass ν S f s K L q hs hK hL hq hF hInv w)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Equation (1), including the clipped near-diagonal regime.
The geometric antipodal-cap inclusion and patch inverse Lipschitz
inequality remain the named geometric hypotheses. -/
theorem smoothPatch_two_point_kernel (ν : Measure Y) [IsProbabilityMeasure ν]
    (S A : Set Y) (f : Y → G) (x z : X)
    (r s K L M : ℝ) (hr : 0 ≤ r) (hs : 0 < s) (hK : 0 ≤ K)
    (hL : 0 < L) (hM : 0 < M)
    (hF : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (K*a^s))
    (hInv : ∀ y ∈ S, ∀ w ∈ S, dist y w ≤ L * dist (f y) (f w))
    (hS : ν Sᶜ = 0)
    (hcap : r < dist x z → ∃ v w : G, ∀ y ∈ A, y ∈ S →
      dist (f y) v ≤ M*(r/dist x z) ∨ dist (f y) w ≤ M*(r/dist x z)) :
    ν A ≤ ENNReal.ofReal (max 1 (2*K*(2*L*M)^s)) *
      smoothPatchKernel r s x z := by
  by_cases hd : dist x z ≤ r
  · rw [smoothPatchKernel, if_pos hd, mul_one]
    apply (measure_mono (subset_univ _)).trans
    rw [measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have h := lt_of_not_ge hd
    obtain ⟨v,w,hcap⟩ := hcap h
    have hratio : 0 ≤ r / dist x z := div_nonneg hr dist_nonneg
    refine (smoothPatch_two_cap_mass ν S A f s K L _ hs hK hL
      (mul_nonneg hM.le hratio) hF hInv hS v w hcap).trans ?_
    rw [smoothPatchKernel, if_neg hd, ← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left _ _))]
    apply ENNReal.ofReal_le_ofReal
    rw [show 2*L*(M*(r/dist x z)) = (2*L*M)*(r/dist x z) by ring,
      Real.mul_rpow (by positivity : 0 ≤ 2*L*M) hratio]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hratio _)

/-- This is exactly the hypothesis of smoothPatch_cap_mean. The measured
pair event requires no measurable choice of a preimage representative. -/
theorem smoothPatch_two_point_geometry (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Set Y) (π : Y × X → H) (ρ : X → Y → G)
    (r s K L M : ℝ) (hr : 0 ≤ r) (hs : 0 < s) (hK : 0 ≤ K)
    (hL : 0 < L) (hM : 0 < M)
    (hF : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (K*a^s))
    (hInv : ∀ x : X, ∀ y ∈ S, ∀ w ∈ S, dist y w ≤ L * dist (ρ x y) (ρ x w))
    (hS : ν Sᶜ = 0)
    (hcap : ∀ x z : X, r < dist x z → ∃ v w : G, ∀ y ∈ S,
      dist (π (y,x)) (π (y,z)) ≤ r →
      dist (ρ x y) v ≤ M*(r/dist x z) ∨ dist (ρ x y) w ≤ M*(r/dist x z)) :
    ∀ x z, ν {y | dist (π (y,x)) (π (y,z)) ≤ r} ≤
      ENNReal.ofReal (max 1 (2*K*(2*L*M)^s)) * smoothPatchKernel r s x z := by
  intro x z
  apply smoothPatch_two_point_kernel ν S _ (ρ x) x z r s K L M hr hs hK hL hM hF
    (hInv x) hS
  intro hd
  obtain ⟨v,w,hvw⟩ := hcap x z hd
  exact ⟨v,w,fun y hy hys => hvw y hys hy⟩

/-- If the geometric argument is valid only beyond a fixed multiple of
the cap scale, the whole intervening annulus is paid by probability
one and the larger fixed constant. -/
theorem smoothPatch_two_point_large_separation (ν : Measure Y) [IsProbabilityMeasure ν]
    (S A : Set Y) (f : Y → G) (x z : X)
    (r s K L M T : ℝ) (hr : 0 ≤ r) (hs : 0 < s) (hK : 0 ≤ K)
    (hL : 0 < L) (hM : 0 < M) (hT : 1 ≤ T)
    (hF : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (K*a^s))
    (hInv : ∀ y ∈ S, ∀ w ∈ S, dist y w ≤ L * dist (f y) (f w))
    (hS : ν Sᶜ = 0)
    (hcap : T*r < dist x z → ∃ v w : G, ∀ y ∈ A, y ∈ S →
      dist (f y) v ≤ M*(r/dist x z) ∨ dist (f y) w ≤ M*(r/dist x z)) :
    ν A ≤ ENNReal.ofReal (max (T^s) (2*K*(2*L*M)^s)) *
      smoothPatchKernel r s x z := by
  have hTs : 1 ≤ T^s := Real.one_le_rpow hT hs.le
  have hC : 0 ≤ max (T^s) (2*K*(2*L*M)^s) :=
    le_trans (by linarith : 0 ≤ T^s) (le_max_left _ _)
  by_cases htr : T*r < dist x z
  · have hd : ¬ dist x z ≤ r := not_le.mpr
      ((le_mul_of_one_le_left hr hT).trans_lt htr)
    obtain ⟨v,w,hvw⟩ := hcap htr
    have hratio : 0 ≤ r/dist x z := div_nonneg hr dist_nonneg
    refine (smoothPatch_two_cap_mass ν S A f s K L _ hs hK hL
      (mul_nonneg hM.le hratio) hF hInv hS v w hvw).trans ?_
    rw [smoothPatchKernel, if_neg hd, ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    rw [show 2*L*(M*(r/dist x z)) = (2*L*M)*(r/dist x z) by ring,
      Real.mul_rpow (by positivity : 0 ≤ 2*L*M) hratio, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hratio _)
  · have hmass : ν A ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    apply hmass.trans
    rw [smoothPatchKernel]
    split_ifs with hd
    · rw [mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hTs.trans (le_max_left _ _))
    · rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hdpos : 0 < dist x z := hr.trans_lt (lt_of_not_ge hd)
      have hratio : 0 ≤ r/dist x z := div_nonneg hr hdpos.le
      calc
        1 ≤ (T*(r/dist x z))^s := by
          apply Real.one_le_rpow _ hs.le
          rw [← mul_div_assoc]
          exact (one_le_div hdpos).mpr (le_of_not_gt htr)
        _ = T^s * (r/dist x z)^s := Real.mul_rpow (by linarith) hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hratio _)

theorem smoothPatch_two_point_geometry_large (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Set Y) (π : Y × X → H) (ρ : X → Y → G)
    (r s K L M T : ℝ) (hr : 0 ≤ r) (hs : 0 < s) (hK : 0 ≤ K)
    (hL : 0 < L) (hM : 0 < M) (hT : 1 ≤ T)
    (hF : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (K*a^s))
    (hInv : ∀ x : X, ∀ y ∈ S, ∀ w ∈ S, dist y w ≤ L * dist (ρ x y) (ρ x w))
    (hS : ν Sᶜ = 0)
    (hcap : ∀ x z : X, T*r < dist x z → ∃ v w : G, ∀ y ∈ S,
      dist (π (y,x)) (π (y,z)) ≤ r →
      dist (ρ x y) v ≤ M*(r/dist x z) ∨ dist (ρ x y) w ≤ M*(r/dist x z)) :
    ∀ x z, ν {y | dist (π (y,x)) (π (y,z)) ≤ r} ≤
      ENNReal.ofReal (max (T^s) (2*K*(2*L*M)^s)) * smoothPatchKernel r s x z := by
  intro x z
  apply smoothPatch_two_point_large_separation ν S _ (ρ x) x z r s K L M T hr hs hK hL hM hT
    hF (hInv x) hS
  intro hd
  obtain ⟨v,w,hvw⟩ := hcap x z hd
  exact ⟨v,w,fun y hy hys => hvw y hys hy⟩

variable [MeasurableSpace X] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [PseudoMetricSpace Y] [PseudoMetricSpace X] in
theorem smoothPatch_pair_event_measurable (π : Y × X → H) (hπ : Measurable π)
    (r : ℝ) (x z : X) :
    MeasurableSet {y | dist (π (y,x)) (π (y,z)) ≤ r} :=
  measurableSet_le
    ((hπ.comp (measurable_id.prodMk measurable_const)).dist
      (hπ.comp (measurable_id.prodMk measurable_const))) measurable_const

variable [BorelSpace X]

/-- Integrated original-law cap moment, with all measure-theoretic
inputs discharged from the original Frostman laws and two-cap
pointwise geometry rather than an assumed two-point mass estimate. -/
theorem smoothPatch_cap_mean_from_geometry
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set Y) (π : Y × X → H) (hπ : Measurable π) (ρ : X → Y → G)
    (r s t Kx Ky L M T : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hst : t < s)
    (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky) (hL : 0 < L) (hM : 0 < M) (hT : 1 ≤ T)
    (hFx : ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal (Kx*a^t))
    (hFy : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (Ky*a^s))
    (hInv : ∀ x : X, ∀ y ∈ S, ∀ w ∈ S, dist y w ≤ L * dist (ρ x y) (ρ x w))
    (hS : ν Sᶜ = 0)
    (hcap : ∀ x z : X, T*r < dist x z → ∃ v w : G, ∀ y ∈ S,
      dist (π (y,x)) (π (y,z)) ≤ r →
      dist (ρ x y) v ≤ M*(r/dist x z) ∨ dist (ρ x y) w ≤ M*(r/dist x z)) (x : X) :
    ∫⁻ y, μ {z | dist (π (y,x)) (π (y,z)) ≤ r} ∂ν ≤
      ENNReal.ofReal ((max (T^s) (2*Ky*(2*L*M)^s))*Kx*r^t*(2:ℝ)^t/(1-(2:ℝ)^(t-s))) := by
  apply smoothPatch_cap_mean μ ν π hπ r s t Kx _ hr ht hst hKx
    (le_trans (Real.rpow_nonneg (by linarith : 0 ≤ T) _) (le_max_left _ _)) hFx
  exact smoothPatch_two_point_geometry_large ν S π ρ r s Ky L M T hr.le (ht.trans_lt hst)
    hKy hL hM hT hFy hInv hS hcap

end Falconer
