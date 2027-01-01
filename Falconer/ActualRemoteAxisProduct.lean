import Falconer.GnomonicMeasure
import Falconer.FixedDirectionCover
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Fixed signed-axis coordinates for the actual remote angular box.
The transverse factor retains its Euclidean norm (not the sup norm). -/
open Set MeasureTheory Metric
open scoped BigOperators InnerProductSpace

namespace Falconer

abbrev RemoteAxisSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev RemoteAxisTail (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem exists_remoteAxis_coordinates {n : ℕ} (u : RemoteAxisSpace n) (hu : ‖u‖ = 1) :
    ∃ (T : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
      (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n),
      (∀ y, ⟪u,T y⟫_ℝ = 0) ∧ ∀ t y, L (t,y) = t • u + T y := by
  letI : Fact (Module.finrank ℝ (RemoteAxisSpace n) = n+1) := ⟨by simp [RemoteAxisSpace]⟩
  obtain ⟨T,hT,_⟩ := exists_transverse_euclidean_frame n u hu
  obtain ⟨L,hL⟩ := exists_axialCoordinates u T hu hT (by simp [RemoteAxisSpace,RemoteAxisTail])
  exact ⟨T,L,hT,hL⟩

variable {n : ℕ} {u : RemoteAxisSpace n}
    {T : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n}
    {L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n}

theorem remoteAxis_norm_sq (hu : ‖u‖ = 1) (hT : ∀ y, ⟪u,T y⟫_ℝ = 0)
    (hL : ∀ t y, L (t,y) = t • u + T y) (y : RemoteAxisTail n) (t : ℝ) :
    ‖L (t,y)‖^2 = ‖y‖^2 + t^2 := by
  rw [hL,norm_add_sq_real,norm_smul,real_inner_smul_left,hT,T.norm_map,hu,Real.norm_eq_abs]
  rw [mul_one,sq_abs]
  ring

theorem remoteAxis_deriv (hL : ∀ t y, L (t,y) = t • u + T y) (y : RemoteAxisTail n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => L (s,y)) u t := by
  simp_rw [hL]
  simpa using ((hasDerivAt_id t).smul_const u).add_const (T y)

theorem remoteAxis_abs_le_norm (hu : ‖u‖ = 1) (hT : ∀ y, ⟪u,T y⟫_ℝ = 0)
    (hL : ∀ t y, L (t,y) = t • u + T y) (y : RemoteAxisTail n) (t : ℝ) :
    |t| ≤ ‖L (t,y)‖ := by
  have hsq := remoteAxis_norm_sq hu hT hL y t
  have ha : |t|^2 = t^2 := sq_abs t
  nlinarith [norm_nonneg (L (t,y)), abs_nonneg t, sq_nonneg ‖y‖]

theorem remoteAxis_small_support (hu : ‖u‖ = 1) (hT : ∀ y, ⟪u,T y⟫_ℝ = 0)
    (hL : ∀ t y, L (t,y) = t • u + T y)
    {r : ℝ} (hr : 0 < r) (y : RemoteAxisTail n) (t : ℝ)
    (h : ‖L (t,y)‖ ≤ r/3) :
    ‖y‖ ≤ r/2 ∧ -(r/2) < t ∧ t ≤ r/2 := by
  have hsq := remoteAxis_norm_sq hu hT hL y t
  have hn := norm_nonneg (L (t,y))
  have hy := norm_nonneg y
  constructor
  · nlinarith [sq_nonneg t]
  constructor <;> nlinarith [sq_nonneg ‖y‖]

theorem remoteAxis_large_box (hu : ‖u‖ = 1) (hT : ∀ y, ⟪u,T y⟫_ℝ = 0)
    (hL : ∀ t y, L (t,y) = t • u + T y)
    {r : ℝ} (hr : 0 < r) (y : RemoteAxisTail n) (t : ℝ)
    (hy : ‖y‖ ≤ r/2) (ht : |t| ≤ r/2) :
    ‖L (t,y)‖ < r := by
  have hsq := remoteAxis_norm_sq hu hT hL y t
  have hn := norm_nonneg (L (t,y))
  rw [abs_le] at ht
  nlinarith [norm_nonneg y]

theorem remoteAxis_integral (hu : ‖u‖ = 1) (hT : ∀ y, ⟪u,T y⟫_ℝ = 0)
    (hL : ∀ t y, L (t,y) = t • u + T y) (f : RemoteAxisSpace n → ℂ) :
    ∫ z, f z = ∫ p : RemoteAxisTail n × ℝ, f (L (p.2,p.1)) := by
  have hmp : MeasurePreserving L
      ((volume : Measure ℝ).prod (volume : Measure (RemoteAxisTail n))) volume :=
    ⟨L.continuous.measurable,map_volume_prod_axial u T hu hT L hL⟩
  calc
    ∫ z, f z = ∫ p : ℝ × RemoteAxisTail n, f (L p) :=
      (hmp.integral_comp L.toHomeomorph.measurableEmbedding f).symm
    _ = ∫ p : RemoteAxisTail n × ℝ, f (L (p.2,p.1)) :=
      (integral_prod_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (RemoteAxisTail n))) (fun p : ℝ × RemoteAxisTail n => f (L p))).symm

theorem remoteAxis_integrableOn (hu : ‖u‖ = 1) (hT : ∀ y, ⟪u,T y⟫_ℝ = 0)
    (hL : ∀ t y, L (t,y) = t • u + T y) (f : RemoteAxisSpace n → ℂ)
    (hf : Integrable f volume) (s : Set (RemoteAxisTail n × ℝ)) :
    IntegrableOn (fun p : RemoteAxisTail n × ℝ => f (L (p.2,p.1))) s
      ((volume : Measure (RemoteAxisTail n)).prod volume) := by
  have hmp : MeasurePreserving L
      ((volume : Measure ℝ).prod (volume : Measure (RemoteAxisTail n))) volume :=
    ⟨L.continuous.measurable,map_volume_prod_axial u T hu hT L hL⟩
  have h : Integrable (fun p : ℝ × RemoteAxisTail n => f (L p))
      ((volume : Measure ℝ).prod (volume : Measure (RemoteAxisTail n))) :=
    (hmp.integrable_comp_emb L.toHomeomorph.measurableEmbedding).2 hf
  exact h.swap.integrableOn

theorem remoteAxis_restricted_integral (hu : ‖u‖ = 1) (hT : ∀ y, ⟪u,T y⟫_ℝ = 0)
    (hL : ∀ t y, L (t,y) = t • u + T y)
    {r : ℝ} (hr : 0 < r) (f : RemoteAxisSpace n → ℂ)
    (hS : Function.support f ⊆ closedBall (0 : RemoteAxisSpace n) (r/3)) :
    ∫ z, f z = ∫ p in closedBall (0 : RemoteAxisTail n) (r/2) ×ˢ Ioc (-(r/2)) (r/2),
      f (L (p.2,p.1)) := by
  rw [remoteAxis_integral hu hT hL f, ← integral_indicator (measurableSet_closedBall.prod measurableSet_Ioc)]
  congr 1
  funext p
  by_cases hp : p ∈ closedBall (0 : RemoteAxisTail n) (r/2) ×ˢ Ioc (-(r/2)) (r/2)
  · simp [hp]
  · simp only [Set.indicator_of_not_mem hp]
    by_contra hn
    have hh := hS hn
    rw [mem_closedBall, dist_zero_right] at hh
    obtain ⟨hy,ht,h't⟩ := remoteAxis_small_support hu hT hL hr p.1 p.2 hh
    exact hp ⟨by simpa [mem_closedBall] using hy, ⟨ht,h't⟩⟩

end Falconer
