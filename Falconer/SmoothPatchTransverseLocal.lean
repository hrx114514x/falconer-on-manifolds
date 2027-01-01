import Falconer.SmoothPatchChartAmbient

/-! An actual transverse pair of the joint metric collar admits a
separated product neighborhood and an ambient inverse-Lipschitz
direction estimate on the image of a smaller chart. The measure
restrictions can be chosen afterwards. -/
open Set Metric Filter
open scoped ContDiff Topology
namespace Falconer
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem smoothPatch_transverse_neighborhood
    {G : E → E →L[ℝ] E} {Log : E × E → E} {T : Set (E × E)}
    (hT : IsOpen T)
    (hπ : ContDiffOn ℝ ∞ (smoothPatchMetricDirection G Log) (T ∩ {p | p.1 ≠ p.2}))
    (ψ : V → E) (x₀ : E) (u₀ : V) (R : ℝ) (hR : 0 < R)
    (hψ : ContDiffOn ℝ ∞ ψ (ball u₀ R))
    (hpair : (x₀,ψ u₀) ∈ T) (hsep : x₀ ≠ ψ u₀)
    (w : E) (H : Submodule ℝ E) (hw : w ∉ H)
    (hker : LinearMap.ker (fderiv ℝ (fun z => smoothPatchMetricDirection G Log (x₀,z))
      (ψ u₀)).toLinearMap = ℝ ∙ w)
    (hC : Function.Injective (fderiv ℝ ψ u₀))
    (hCH : ∀ v, fderiv ℝ ψ u₀ v ∈ H) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ∃ L : ℝ, 0 < L ∧
      Disjoint (closedBall x₀ δ) (ψ '' closedBall u₀ δ) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ ψ '' closedBall u₀ δ, (x,y) ∈ T) ∧
      ∀ x ∈ closedBall x₀ δ, ∀ y ∈ ψ '' closedBall u₀ δ,
      ∀ z ∈ ψ '' closedBall u₀ δ, dist y z ≤ L *
        dist (smoothPatchMetricDirection G Log (x,y)) (smoothPatchMetricDirection G Log (x,z)) := by
  let S := T ∩ {p : E × E | p.1 ≠ p.2}
  have hS : IsOpen S := hT.inter (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hψ0 : ContinuousAt ψ u₀ := hψ.continuousOn.continuousAt (ball_mem_nhds _ hR)
  have hc : ContinuousAt (fun p : E × V => (p.1,ψ p.2)) (x₀,u₀) :=
    continuous_fst.continuousAt.prodMk (hψ0.comp continuous_snd.continuousAt)
  have hpre : ∀ᶠ p in nhds (x₀,u₀), (p.1,ψ p.2) ∈ S :=
    hc.eventually_mem (hS.mem_nhds ⟨hpair,hsep⟩)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hpre
  let a := min R b
  have ha : 0 < a := lt_min hR hb
  have haR : a ≤ R := min_le_left _ _
  have hmap (x : E) (hx : x ∈ ball x₀ a) (u : V) (hu : u ∈ ball u₀ a) : (x,ψ u) ∈ S := by
    change (x,u) ∈ {p : E × V | (p.1,ψ p.2) ∈ S}
    apply hb'
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_ball.mp hx).trans_le (min_le_right _ _),(mem_ball.mp hu).trans_le (min_le_right _ _)⟩
  obtain ⟨δ,hδ,hδa,L,hL,hInv⟩ :=
    smoothPatch_transverse_ambient_inverse hS hπ ψ x₀ u₀ a ha
      (hψ.mono (ball_subset_ball haR)) hmap w H hw hker hC hCH
  have hmap' (x : E) (hx : x ∈ closedBall x₀ δ) (y : E) (hy : y ∈ ψ '' closedBall u₀ δ) : (x,y) ∈ S :=
    by
      obtain ⟨u,hu,rfl⟩ := hy
      exact hmap x (closedBall_subset_ball hδa hx) u (closedBall_subset_ball hδa hu)
  refine ⟨δ,hδ,hδa.trans_le haR,L,hL,?_,fun x hx y hy => (hmap' x hx y hy).1,hInv⟩
  exact Set.disjoint_left.mpr (fun x hx hy => (hmap' x hx x hy).2 rfl)
end Falconer
