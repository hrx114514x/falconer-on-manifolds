import Falconer.RadialActualOneScalePayment
import Falconer.RadialMiddleActualTaylor
import Falconer.RenBadDirections

/-! Remove the arbitrary projection-union premise in the middle factor
from the measurable bad-direction set of the actual scaled parent
law. Empty balls are dropped, and every remaining anchor is an actual
point in the parent rather than an unbounded projection center. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

theorem renPerpendicular_eq_middle (w z : E) :
    renPerpendicular w z = radialMiddlePerp w z := by
  unfold renPerpendicular radialMiddlePerp
  rw [real_inner_comm]

theorem radialMiddle_anchorTube_measurable (w a : E) (r : ℝ) :
    MeasurableSet (renAnchorTube w a r) := by
  have h := renAnchorTube_joint_measurable a r
  exact (measurable_prodMk_left h : MeasurableSet ((fun x : E => (w,x)) ⁻¹'
    {p : E × E | p.2 ∈ renAnchorTube p.1 a r}))

theorem radialMiddle_anchorList_measurable (w : E) (A : Finset E) (r : ℝ) :
    MeasurableSet (renAnchorList w A r) :=
  A.measurableSet_biUnion fun a _ => radialMiddle_anchorTube_measurable w a r

theorem radialMiddle_good_projection_union
    (ρ : Measure X) [IsFiniteMeasure ρ] (V : Set X)
    (hV : MeasurableSet V) (hfull : ρ Vᶜ = 0)
    (scale : X → E) (hscale : Measurable scale)
    (w : E) (hw : ‖w‖ ≤ 1) (G : Finset E) {ℓ e : ℝ} (hℓ : 0 ≤ ℓ)
    (hgrid : ∀ x ∈ V, ∃ a ∈ G, ‖scale x-a‖ ≤ e)
    (m : ℕ) (c : ℝ≥0∞)
    (hout : w ∉ renBadDirections (Measure.map scale ρ) G m (4*ℓ+2*e) c) :
    ∀ S : Finset E, S.card ≤ m →
      ρ (⋃ b ∈ S, (fun x => renPerpendicular w (scale x)) ⁻¹' closedBall b (2*ℓ)) ≤ c := by
  classical
  intro S hS
  let proj := fun x => renPerpendicular w (scale x)
  let D := S.filter (fun b => ∃ x ∈ V, dist (proj x) b ≤ 2*ℓ)
  have hD (b : E) (hb : b ∈ D) : ∃ x ∈ V, dist (proj x) b ≤ 2*ℓ :=
    (Finset.mem_filter.mp hb).2
  let f : E → E := fun b => if h : b ∈ D then scale (Classical.choose (hD b h)) else 0
  let A := D.image f
  have hf (b : E) (hb : b ∈ D) : ∃ x ∈ V, f b = scale x ∧ dist (proj x) b ≤ 2*ℓ := by
    refine ⟨Classical.choose (hD b hb),(Classical.choose_spec (hD b hb)).1,?_,
      (Classical.choose_spec (hD b hb)).2⟩
    simp [f,hb]
  have hAg : ∀ a ∈ A, ∃ a' ∈ G, ‖a-a'‖ ≤ e := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,heq,_⟩ := hf b hb
    rw [heq]
    exact hgrid x hx
  have hAm : A.card ≤ m := Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans hS)
  have hbound := renBadDirections_outside (Measure.map scale ρ) A G w hw hAg hAm hout
  have hsub : (⋃ b ∈ S, proj ⁻¹' closedBall b (2*ℓ)) ∩ V ⊆
      scale ⁻¹' renAnchorList w A (4*ℓ) := by
    intro y hy
    obtain ⟨b,hb,hyb⟩ := mem_iUnion₂.mp hy.1
    have hyd : dist (proj y) b ≤ 2*ℓ := hyb
    have hbD : b ∈ D := Finset.mem_filter.mpr ⟨hb,y,hy.2,hyd⟩
    obtain ⟨x,hx,hf',hxb⟩ := hf b hbD
    apply mem_iUnion₂.mpr
    refine ⟨f b,Finset.mem_image.mpr ⟨b,hbD,rfl⟩,?_⟩
    change ‖renPerpendicular w (scale y-f b)‖ ≤ 4*ℓ
    rw [hf',← renPerpendicular_sub]
    change ‖proj y-proj x‖ ≤ _
    rw [← dist_eq_norm]
    linarith [dist_triangle (proj y) b (proj x),dist_comm b (proj x)]
  let W := ⋃ b ∈ S, proj ⁻¹' closedBall b (2*ℓ)
  have hW : ρ W = ρ (W ∩ V) := by
    apply le_antisymm _ (measure_mono inter_subset_left)
    calc
      ρ W ≤ ρ ((W ∩ V) ∪ Vᶜ) := measure_mono (by intro x hx; by_cases hv : x∈V <;> simp [hx,hv])
      _ ≤ ρ (W ∩ V) + ρ Vᶜ := measure_union_le _ _
      _ = _ := by simp [hfull]
  change ρ W ≤ c
  rw [hW]
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply hscale (radialMiddle_anchorList_measurable w A (4*ℓ))]
  exact hbound.le

end
end Falconer
