import Falconer.RadialMiddleAngularLog
import Falconer.RenPlaneNets

/-! A single finite anchor grid covers every actual normalized middle
parent, with a uniform polynomial bound from the genuine bounded
Hilbert support. No choice depends on the pin or the bad direction. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialMiddle_uniform_anchor_grid
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (vol : Measure E) [vol.IsAddHaarMeasure] {e : ℝ} (he : 0<e) :
    ∃ G : Finset E,
      (G.card:ℝ) ≤ (2*(‖coord.symm.toContinuousLinearMap‖*C.side)/e+1)^Module.finrank ℝ E ∧
      (∀ a ∈ G, ‖a‖ ≤ ‖coord.symm.toContinuousLinearMap‖*C.side) ∧
      ∀ (N j : ℕ) (hN : 0<N) (p : List (Fin d → Bool)) (hdepth : p.length=j),
        ∀ z ∈ (C.descend p).carrier,
          ∃ a ∈ G, ‖((2:ℝ)^N)^((j:ℝ)/N) •
            (coord.symm z-coord.symm (C.descend p).origin)-a‖ ≤ e := by
  classical
  let D := ‖coord.symm.toContinuousLinearMap‖*C.side
  obtain ⟨S,hS,hnet⟩ := ren_bounded_test_net vol (closedBall (0:E) D) D e
    (mul_nonneg (norm_nonneg _) C.pos.le) he Subset.rfl
  let G := S.image Subtype.val
  refine ⟨G,?_,?_,?_⟩
  · have hcard : G.card=S.card := Finset.card_image_of_injective S Subtype.val_injective
    simpa [hcard,D] using hS
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    have hbD : dist (b:E) 0 ≤ D := mem_closedBall.mp b.property
    rw [dist_zero_right] at hbD
    exact hbD
  · intro N j hN p hdepth z hz
    let x := ((2:ℝ)^N)^((j:ℝ)/N) • (coord.symm z-coord.symm (C.descend p).origin)
    have hx : x ∈ closedBall (0:E) D := by
      rw [mem_closedBall,dist_zero_right]
      exact C.radial_cube_scaled_support coord p N j hN hdepth z hz
    obtain ⟨a,ha,hd⟩ := hnet ⟨x,hx⟩
    change dist x (a:E) ≤ e at hd
    rw [dist_eq_norm] at hd
    exact ⟨a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hd⟩

end
end FrostmanCube
end Falconer
