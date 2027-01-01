import Falconer.SmoothPatchActualPartitionTouching
open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Actual normalized physical phase chord around a genuine shifted
chart center o; no change to the original chart or to the metric. -/
def smoothPatchShiftedPhysicalMorseParameter (o : E) (a : ℝ) (p : E×E) :
    FixedFrameMorseParameter E :=
  smoothPatchPhysicalMorseParameter a (p.1-o,p.2-o)

theorem smoothPatchShiftedPhysicalMorseParameter_measurable (o:E) (a:ℝ) :
    Measurable (smoothPatchShiftedPhysicalMorseParameter o a) :=
  (smoothPatchPhysicalMorseParameter_measurable a).comp
    (((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)).measurable)

def shiftedIntrinsicZoomDistance {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] (Q : M→E→ℝ) (scale:ℝ) (z:M) (o:E)
    (p : FixedFrameMorseParameter E) : ℝ :=
  sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+p.1 • p.2.1))
    ((chartAt E z).symm (o+p.1 • (p.2.1+p.2.2.1 • p.2.2.2)))=>scale*path.length) '' univ)

theorem smoothPatch_shifted_partition_touching
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    (Q : M→E→ℝ) (scale:ℝ) (z:M) (o:E)
    (D Φ : E×E→ℝ) (w₀ : FixedFrameMorseParameter E→E) (ε a:ℝ) (ha:0<a) (haε:a≤ε/2)
    (hW : ∀ p∈Icc (-(ε/2)) (ε/2)×ˢ retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
        p.1=a → 0<p.2.2.1 →
        ‖w₀ p‖=1 ∧ Φ (w₀ p,o+a • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w₀ p,o+a • p.2.1)=
          shiftedIntrinsicZoomDistance Q scale z o p)
    (hD : ∀ x∈closedBall o (a/80),∀ y∈closedBall o (a/80),
      D (x,y)=sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm x)
        ((chartAt E z).symm y)=>scale*path.length) '' univ)) :
    ∀ x∈closedBall o (a/80),∀ y∈closedBall o (a/80),x≠y →
      let w := w₀ (smoothPatchShiftedPhysicalMorseParameter o a (x,y))
      ‖w‖=1 ∧ D (x,y)=Φ (w,y)-Φ (w,x) := by
  intro x hx y hy hne
  have hx' : x-o∈closedBall (0:E) (a*(1/80:ℝ)) := by
    rw [mem_closedBall,dist_zero_right]
    have hh := mem_closedBall.mp hx
    rw [dist_eq_norm] at hh
    convert hh using 1 <;> ring
  have hy' : y-o∈closedBall (0:E) (a*(1/80:ℝ)) := by
    rw [mem_closedBall,dist_zero_right]
    have hh := mem_closedBall.mp hy
    rw [dist_eq_norm] at hh
    convert hh using 1 <;> ring
  have hne' : x-o≠y-o := by intro h; apply hne; exact sub_left_inj.mp h
  let p := smoothPatchPhysicalMorseParameter a (x-o,y-o)
  obtain ⟨hpa,hℓ,_,he₁,he₂⟩ := smoothPatchPhysicalMorseParameter_endpoints a ha (x-o) (y-o) hne'
  have hpa' : p.1=a := hpa
  have hp : p∈Icc (-(ε/2)) (ε/2)×ˢ retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)) :=
    ⟨by rw [hpa']; exact ⟨by linarith,haε⟩,smoothPatchPhysicalMorseParameter_mem a ha (1/80) _ _ hx' hy' hne'⟩
  obtain ⟨hw,hval⟩ := hW p hp hpa' hℓ
  have h₁ : o+a • p.2.1=x := by rw [he₁]; abel
  have h₂ : o+a • (p.2.1+p.2.2.1 • p.2.2.2)=y := by rw [he₂]; abel
  unfold shiftedIntrinsicZoomDistance at hval
  rw [hpa',h₁,h₂,←hD x hx y hy] at hval
  exact ⟨hw,hval.symm⟩
end
end Falconer
