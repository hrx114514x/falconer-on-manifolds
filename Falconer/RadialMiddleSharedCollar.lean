import Falconer.RadialMiddleActualTaylor
import Falconer.MetricLogShared

/-! The exact actual reverse and radial identities used by the middle
Taylor step are provided by the common inverse/spray collar. A compact
convex separated pair box may be chosen anywhere in a small product
neighbourhood, never crossing the diagonal. -/
namespace Falconer
noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]

theorem radialMiddle_shared_uniform
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (x₀ : E) (S T : Set (E × E)) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hL : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hscale : ∀ z ∈ S, ∀ t, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z))
    (hF : ∀ z ∈ S, Ray (0,z) = z ∧
       ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
          HasDerivAt (fun s => (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s => (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ > (0:ℝ), ∀ K : Set (E × E), IsCompact K → Convex ℝ K →
      (∀ p ∈ K, p.1 ∈ closedBall x₀ δ ∧ p.2 ∈ closedBall x₀ δ ∧ p.1 ≠ p.2) →
      ∃ k > (0:ℝ), ∃ H ≥ (0:ℝ),
      (∀ p ∈ K, ∀ v : E,
        let e := radialLogDirection Log p.2 p.1
        let D := fderiv ℝ (radialLogDirection Log p.1) p.2
        ‖e‖ = 1 ∧ D e = 0 ∧ (⟪e,v⟫_ℝ = 0 → k*‖v‖ ≤ ‖D v‖)) ∧
      ∀ x z₀ : E, ∀ V : Set E, ∀ r : ℝ,
        Convex ℝ V → (x,z₀) ∈ K → (∀ y ∈ V, (x,y) ∈ K) →
        V ⊆ closedBall z₀ r →
        ∀ y ∈ V, ∀ z ∈ V,
          ‖radialLogDirection Log x y-radialLogDirection Log x z-
            fderiv ℝ (radialLogDirection Log x) z₀ (y-z)‖ ≤ H*r*‖y-z‖ := by
  obtain ⟨T₀,hT₀,hT00,hT₀T,hrev⟩ :=
    metricLog_radius_flow_reverse hU hG hp x₀ S T hS hT hS0 hT0
      Exp Log Ray hL hRay hr hl hzero hscale hF
  let O₀ : Set (E × E) := T₀ ∩ ((fun p : E × E => (p.1,(0:E))) ⁻¹' S) ∩
    ((fun p : E × E => (p.2,(0:E))) ⁻¹' S)
  have hO₀ : IsOpen O₀ := (hT₀.inter (hS.preimage (continuous_fst.prodMk continuous_const))).inter
    (hS.preimage (continuous_snd.prodMk continuous_const))
  have h00 : (x₀,x₀) ∈ O₀ := ⟨⟨hT00,hS0⟩,hS0⟩
  obtain ⟨a,ha,haO⟩ := Metric.isOpen_iff.mp hO₀ _ h00
  let δ := a/2
  have hδ := half_pos ha
  let off : Set (E × E) := {p | p.1 ≠ p.2}
  have hoff : IsOpen off := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  let O := O₀ ∩ off
  let O' : Set (E × E) := (T ∩ ((fun p : E × E => (p.1,(0:E))) ⁻¹' S)) ∩ off
  have hO : IsOpen O := hO₀.inter hoff
  have hOT : O ⊆ T := fun _ h => hT₀T h.1.1.1
  have hO'T : O' ⊆ T := fun _ h => h.1.1
  have hn : ∀ p ∈ O, Log p ≠ 0 := by
    intro p pO
    intro hz
    have he := (hr p (hOT pO)).2
    rw [hz,hzero p.1 pO.1.1.2] at he
    exact pO.2 he
  have hn' : ∀ p ∈ O', Log p ≠ 0 := by
    intro p pO
    intro hz
    have he := (hr p (hO'T pO)).2
    rw [hz,hzero p.1 pO.1.2] at he
    exact pO.2 he
  refine ⟨δ,hδ,fun K hK hcK hbox => ?_⟩
  have hKO : K ⊆ O := by
    intro p pK
    obtain ⟨hx,hy,hne⟩ := hbox p pK
    refine ⟨haO ?_,hne⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hx).trans_lt (half_lt_self ha),
      (mem_closedBall.mp hy).trans_lt (half_lt_self ha)⟩
  have hKrev : ∀ p ∈ K, (p.2,p.1) ∈ O' := by
    intro p pK
    have hpO := hKO pK
    have hh := hrev p hpO.1.1.1
    exact ⟨⟨hh.2.2.1,hpO.1.2⟩,hpO.2.symm⟩
  exact radialMiddle_actual_uniform Exp Log hS hT hO hExp hL hr hOT hO'T hn hn'
    hK hcK hKO hKrev (fun p => (Ray (1,(p.1,Log p))).2)
    (fun p pK => (hrev p (hKO pK).1.1.1).2.2.2.1)
    (fun p pK => (hrev p (hKO pK).1.1.1).2.2.2.2)

end
end Falconer
