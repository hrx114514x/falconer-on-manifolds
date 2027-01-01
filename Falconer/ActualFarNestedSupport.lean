import Falconer.SameLawMaskFamily
import Falconer.ActualIntrinsicTwoSignSupport

open Set Metric MeasureTheory
open scoped ContDiff BigOperators
namespace Falconer
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {I : Type*} [DecidableEq I]

/-- Ambient topological support of an actual fixed-volume spherical
mask, restricted to the sphere, passes the next-level buffered test.
The strict four-radius buffer leaves an ambient zero neighborhood. -/
theorem fixedVolumeDirectionMask_tsupport_good
    (G H : Set (DirectionSphere V)) {r : ℝ} (hr : 0 < r)
    (hbuffer : ∀ u v : DirectionSphere V, v ∈ G → dist u v < 4*r → u ∈ H)
    (x₀ x : DirectionSphere V)
    (hnz : (x:V) ∈ tsupport (fixedVolumeDirectionMask G hr x₀)) :
    x ∈ H := by
  classical
  by_contra hx
  have hnot : x ∉ directionNeighbourhood G (4*r) := by
    intro h
    obtain ⟨v,hv,hxv⟩ := mem_directionNeighbourhood_iff.mp h
    exact hx (hbuffer x v hv hxv)
  have hzero (p : V) (hp : dist p (x:V) < r) :
      fixedVolumeDirectionMask G hr x₀ p = 0 := by
    unfold fixedVolumeDirectionMask directionSelectedMass
    have hI : (∫ y in directionNeighbourhood G (2*r),
      directionKernel hr p (y:V) ∂(volume : Measure V).toSphere) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      apply directionKernel_zero hr
      apply le_of_not_gt
      intro hpy
      obtain ⟨z,hz,hyz⟩ := mem_directionNeighbourhood_iff.mp hy
      apply hnot
      refine mem_directionNeighbourhood_iff.mpr ⟨z,hz,?_⟩
      change dist (x:V) (z:V) < 4*r
      have hxp : dist (x:V) p < r := by rwa [dist_comm]
      have hxy := (dist_triangle (x:V) p (y:V)).trans_lt (add_lt_add hxp hpy)
      exact (dist_triangle (x:V) (y:V) (z:V)).trans_lt
        (by have h' : dist (y:V) (z:V) < 2*r := hyz; linarith)
    rw [hI,mul_zero]
  obtain ⟨p,hp,hd⟩ := Metric.mem_closure_iff.mp hnz r hr
  exact hp (hzero p (by rwa [dist_comm]))

theorem FullAnchorTests.product_tsupport_signed (F : FullAnchorTests I V)
    (n : ℕ) {s t : Finset I} (hst : t ⊆ s) (w₀ w : DirectionSphere V)
    (h : (w:V) ∈ tsupport (F.product n s w₀)) :
    ∀ i ∈ t, w ∈ F.good (n+1) i ∧ -w ∈ F.good (n+1) i := by
  intro i hi
  have hprod : F.product n s w₀ = fun y => F.mask n i w₀ y * F.product n (s.erase i) w₀ y := by
    funext y
    unfold FullAnchorTests.product
    rw [← Finset.mul_prod_erase _ _ (hst hi)]
  have hmask : (w:V) ∈ tsupport (F.mask n i w₀) := by
    rw [hprod] at h
    exact tsupport_mul_subset_left h
  have hw := fixedVolumeDirectionMask_tsupport_good _ _ (F.radius_pos i)
    (F.buffer n i) w₀ w hmask
  exact ⟨hw,(F.antipodal _ _ _).mpr hw⟩

/-- A complexified product of two original endpoint masks, possibly
multiplied by another smooth symbol, has no new topological support.
Each endpoint retains all of its descendant tests at level n+1. -/
theorem actualFar_twoEndpoint_nested_tests {J : Type*} [DecidableEq J]
    (F : FullAnchorTests I V) (G : FullAnchorTests J V)
    (n : ℕ) {s t : Finset I} (hst : t ⊆ s) {s' t' : Finset J} (hst' : t' ⊆ s')
    (w₀ w₀' w : DirectionSphere V) (a : V → ℂ)
    (h : (w:V) ∈ tsupport (fun v => (F.product n s w₀ v : ℂ) *
      (G.product n s' w₀' v : ℂ) * a v)) :
    (∀ i ∈ t, w ∈ F.good (n+1) i ∧ -w ∈ F.good (n+1) i) ∧
      (∀ i ∈ t', w ∈ G.good (n+1) i ∧ -w ∈ G.good (n+1) i) := by
  have h0 : (w:V) ∈ tsupport (fun v => (F.product n s w₀ v : ℂ) *
      (G.product n s' w₀' v : ℂ)) := tsupport_mul_subset_left h
  have h1 : (w:V) ∈ tsupport (fun v => (F.product n s w₀ v : ℂ)) := tsupport_mul_subset_left h0
  have h2 : (w:V) ∈ tsupport (fun v => (G.product n s' w₀' v : ℂ)) := tsupport_mul_subset_right h0
  have he1 : tsupport (fun v => (F.product n s w₀ v:ℂ)) = tsupport (F.product n s w₀) := by
    have he : Function.support (fun v => (F.product n s w₀ v:ℂ)) =
        Function.support (F.product n s w₀) := by
      ext v
      simp [Function.mem_support]
    simpa only [tsupport,he]
  have he2 : tsupport (fun v => (G.product n s' w₀' v:ℂ)) = tsupport (G.product n s' w₀') := by
    have he : Function.support (fun v => (G.product n s' w₀' v:ℂ)) =
        Function.support (G.product n s' w₀') := by
      ext v
      simp [Function.mem_support]
    simpa only [tsupport,he]
  exact ⟨F.product_tsupport_signed n hst w₀ w (he1 ▸ h1),G.product_tsupport_signed n hst' w₀' w (he2 ▸ h2)⟩
end
end Falconer
