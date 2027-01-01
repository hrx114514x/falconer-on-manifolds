import Falconer.RadialMiddleSharedCollar
import Falconer.RadialEuclideanTwoCap
import Falconer.RadialActualTreeDirections

/-! All geometric inputs of radial one-sided preparation come from
the same genuine local metric Exp/Log and spray flow, with a fixed
common small ball. Each compact convex separated product has its own
uniform Lipschitz and middle Taylor constants. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialGenuinePrepared_collars
    {G : E → E →L[ℝ] E} {S T : Set (E×E)} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (Exp Log : E×E → E) (Ray : ℝ × (E×E) → E×E)
    (x₀ : E) (hx₀ : x₀ ∈ U) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hscale : ∀ z ∈ S, ∀ t, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z))
    (hF : ∀ z ∈ S, Ray (0,z) = z ∧
       ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
          HasDerivAt (fun s => (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s => (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ>0, ∃ K>0, ∃ O : Set (E×E),
      IsOpen O ∧ ContDiffOn ℝ ∞ Log O ∧ (∀ p∈O, Log p≠0) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
        ‖radialLogDirection Log y x-radialLogDirection Log y x'‖ ≤ r →
          ‖radialLogDirection Log x x'-radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
          ‖radialLogDirection Log x x'-(-radialLogDirection Log x y)‖ ≤ K*r/dist x x') ∧
      ∀ (P Z : Set E), IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z →
        Disjoint P Z → P ⊆ closedBall x₀ δ → Z ⊆ closedBall x₀ δ →
        P ×ˢ Z ⊆ O ∧ Z ×ˢ P ⊆ O ∧
        (∃ L>0, ∀ p : E, ∀ z ∈ Z, ∀ z' ∈ Z,
          dist (radialLogBoxBorel Log O P (p,z)) (radialLogBoxBorel Log O P (p,z')) ≤ L*dist z z') ∧
        ∃ u>0, ∃ H≥0,
          (∀ p ∈ P ×ˢ Z, ∀ v : E,
            let e := radialLogDirection Log p.2 p.1
            let D := fderiv ℝ (radialLogDirection Log p.1) p.2
            ‖e‖ = 1 ∧ D e = 0 ∧ (⟪e,v⟫_ℝ = 0 → u*‖v‖ ≤ ‖D v‖)) ∧
          ∀ x z₀ : E, ∀ V : Set E, ∀ r : ℝ,
            Convex ℝ V → (x,z₀) ∈ P ×ˢ Z → (∀ y ∈ V, (x,y) ∈ P ×ˢ Z) →
            V ⊆ closedBall z₀ r →
            ∀ y ∈ V, ∀ z ∈ V,
              ‖radialLogDirection Log x y-radialLogDirection Log x z-
                fderiv ℝ (radialLogDirection Log x) z₀ (y-z)‖ ≤ H*r*‖y-z‖ := by
  obtain ⟨δ₁,hδ₁,K,hK,htwo⟩ := radial_actual_euclidean_twoPoint hU hG hp hsym
    Exp Log Ray x₀ hx₀ hS hT hS0 hT0 hExp hLog hRay hzero hr hl hscale hF
  obtain ⟨δ₂,hδ₂,hmiddle⟩ := radialMiddle_shared_uniform hU hG hp x₀ S T hS hT hS0 hT0
    Exp Log Ray hExp hLog hRay hr hl hzero hscale hF
  let V := T ∩ ((fun p : E×E => (p.1,(0:E))) ⁻¹' S)
  have hV : IsOpen V := hT.inter (hS.preimage (continuous_fst.prodMk continuous_const))
  have hV0 : (x₀,x₀) ∈ V := ⟨hT0,hS0⟩
  obtain ⟨a,ha,haV⟩ := Metric.isOpen_iff.mp hV _ hV0
  let δ := min (min δ₁ δ₂) (a/2)
  have hδ : 0<δ := lt_min (lt_min hδ₁ hδ₂) (half_pos ha)
  let O : Set (E×E) := V ∩ {p | p.1≠p.2}
  have hO : IsOpen O := hV.inter (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hn : ∀ p∈O, Log p≠0 := by
    intro p hpO h
    have he := (hr p hpO.1.1).2
    rw [h,hzero p.1 hpO.1.2] at he
    exact hpO.2 he
  have hδ₁' : δ≤δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂' : δ≤δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hbox (x y : E) (hx : x∈closedBall x₀ δ) (hy : y∈closedBall x₀ δ) (hxy : x≠y) :
      (x,y)∈O := by
    refine ⟨haV ?_,hxy⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    have hd := min_le_right (min δ₁ δ₂) (a/2)
    exact ⟨((mem_closedBall.mp hx).trans hd).trans_lt (half_lt_self ha),
      ((mem_closedBall.mp hy).trans hd).trans_lt (half_lt_self ha)⟩
  refine ⟨δ,hδ,K,hK,O,hO,hLog.mono (fun p hpO => hpO.1.1),hn,?_,?_⟩
  · intro x hx x' hx' y hy
    exact htwo x (closedBall_subset_closedBall hδ₁' hx)
      x' (closedBall_subset_closedBall hδ₁' hx') y (closedBall_subset_closedBall hδ₁' hy)
  · intro P Z hP hZ hcP hcZ hsep hPs hZs
    have hne : ∀ p∈P, ∀ z∈Z, p≠z := fun p hp z hz he => Set.disjoint_left.mp hsep hp (he ▸ hz)
    have hPZ : P ×ˢ Z ⊆ O := fun p hp => hbox _ _ (hPs hp.1) (hZs hp.2) (hne _ hp.1 _ hp.2)
    have hZP : Z ×ˢ P ⊆ O := fun p hp => hbox _ _ (hZs hp.1) (hPs hp.2) (hne _ hp.2 _ hp.1).symm
    refine ⟨hPZ,hZP,?_,?_⟩
    · exact radialLogBoxBorel_uniform_lipschitz Log hO (hLog.mono (fun p hpO => hpO.1.1))
        hn (hP.prod hZ) (hcP.prod hcZ) hPZ P Z Subset.rfl
    · exact hmiddle (P ×ˢ Z) (hP.prod hZ) (hcP.prod hcZ) (fun p hp =>
        ⟨closedBall_subset_closedBall hδ₂' (hPs hp.1),closedBall_subset_closedBall hδ₂' (hZs hp.2),
          hne _ hp.1 _ hp.2⟩)

end
end Falconer
