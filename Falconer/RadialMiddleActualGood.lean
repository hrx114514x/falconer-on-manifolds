import Falconer.RadialMiddleGoodTube

/-! For a pin with any retained source witness, choose that witness
as the actual Taylor center. Its good reverse direction, not a
fictitious direction at the cube center, supplies the tube bound.
The parent law is the unchanged original class. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace
variable {X : Type*} {E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialActualParent_middle_geometric
    (μ : Measure X) (ν : Measure E) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (C Q : Set X) (hC : MeasurableSet C) (hQ : MeasurableSet Q)
    (Γ : Set (X × E)) (hΓ : MeasurableSet Γ)
    (f : X → E) (hf : Measurable f)
    (π : E × X → E) (hπ : Measurable π)
    (Log : E × E → E) {K : Set (E × E)}
    (V : Set E) (hV : Convex ℝ V) (hCV : ∀ z ∈ C∩Q, f z ∈ V)
    {k H : ℝ} (hk : 0 < k) (hH : 0 ≤ H)
    (hgeom : ∀ p ∈ K, ∀ v : E,
      let e := radialLogDirection Log p.2 p.1
      let D := fderiv ℝ (radialLogDirection Log p.1) p.2
      ‖e‖ = 1 ∧ D e = 0 ∧ (⟪e,v⟫_ℝ = 0 → k*‖v‖ ≤ ‖D v‖))
    (hTaylor : ∀ x z₀ : E, ∀ V : Set E, ∀ r : ℝ,
      Convex ℝ V → (x,z₀) ∈ K → (∀ y ∈ V, (x,y) ∈ K) →
      V ⊆ closedBall z₀ r →
      ∀ y ∈ V, ∀ z ∈ V,
        ‖radialLogDirection Log x y-radialLogDirection Log x z-
          fderiv ℝ (radialLogDirection Log x) z₀ (y-z)‖ ≤ H*r*‖y-z‖)
    {R A B q c h D₀ Kdir : ℝ} (hR : 1 < R) (hmargin : B ≤ 2*A)
    (hh : h ≤ B-A) (hh0 : 0 ≤ h) (hc : 0 ≤ c)
    (hD₀ : 0 ≤ D₀) (hKdir : 0 ≤ Kdir)
    (hball : ∀ z ∈ C∩Q, V ⊆ closedBall (f z) (D₀*R^(-A)))
    (hdom : ∀ p, (∃ z ∈ C∩Q, (z,p) ∈ Γ) → ∀ y ∈ V, (p,y) ∈ K)
    (hactual : ∀ p, (∃ z ∈ C∩Q, (z,p) ∈ Γ) → ∀ y ∈ C∩Q,
      π (p,y) = radialLogDirection Log p (f y))
    (anchor : E) (G : Finset E) {e : ℝ}
    (hgrid : ∀ z ∈ C∩Q, ∃ a ∈ G, ‖R^A • (f z-anchor)-a‖ ≤ e)
    (hout : ∀ z ∈ C∩Q, ∀ p, (z,p) ∈ Γ →
      radialLogDirection Log (f z) p ∉ renBadDirections
        (Measure.map (fun z => R^A • (f z-anchor)) (radialActualParentLaw μ C Q)) G
        ⌊(R^(-(B-A)))^(-q-c/2)⌋₊
        (4*(((Kdir+2*(H*D₀^2))/k)*R^(A-B))+2*e)
        (ENNReal.ofReal ((R^(-(B-A)))^c))) :
    (μ.prod ν) (radialActualBadParent μ C Q Γ π (Kdir*R^(-B))
        (radialActualContactFactor R q A B c (c*h/20) 1)) ≤
      ENNReal.ofReal (R^(-c*h/40)) * (μ.restrict C) Q := by
  let ρ := radialActualParentLaw μ C Q
  let ℓ := ((Kdir+2*(H*D₀^2))/k)*R^(A-B)
  let scale := fun z : X => R^A • (f z-anchor)
  have hscale : Measurable scale := (hf.sub measurable_const).const_smul _
  have hfull : ρ (C∩Q)ᶜ = 0 := by
    rw [radialActualParentLaw_apply μ C Q hQ]
    rw [Measure.restrict_apply' hC]
    rw [show Q ∩ (C∩Q)ᶜ ∩ C = ∅ by ext x; simp; tauto]
    simp
  apply radialActualParent_middle_factor (U:=E) μ ν C Q hC hQ Γ hΓ π hπ
    (Kdir*R^(-B)) ℓ R q A B c h (by dsimp [ℓ]; positivity) hR (by simp) hh hh0 hc
  intro p hp
  obtain ⟨z₀,hz₀,hz₀Γ⟩ := hp
  let w := radialLogDirection Log (f z₀) p
  have hp' : ∃ z ∈ C∩Q, (z,p) ∈ Γ := ⟨z₀,hz₀,hz₀Γ⟩
  have hw : ‖w‖ = 1 := (hgeom _ (hdom p hp' _ (hCV z₀ hz₀)) 0).1
  let proj := fun z => renPerpendicular w (scale z)
  have hproj : Measurable proj := by
    have hc' : Continuous (fun z : E => renPerpendicular w z) := by unfold renPerpendicular; fun_prop
    exact hc'.measurable.comp hscale
  refine ⟨proj,hproj,?_,?_⟩
  · intro z hz hzΓ y hy hdist
    rw [hactual p hp' z hz,hactual p hp' y hy,dist_eq_norm] at hdist
    have ht := radialMiddle_actual_contact_of_uniform (E:=E) (K:=K) (R:=R) (A:=A) (B:=B) (C:=Kdir) (D₀:=D₀) Log hk hH hgeom hTaylor p
      (f z₀) (f z) (f y) V hV (hCV z₀ hz₀) (hdom p hp') (hCV z hz) (hCV y hy)
      hR.le hmargin hD₀ (hball z₀ hz₀) hdist
    change dist (renPerpendicular w (scale z)) (renPerpendicular w (scale y)) ≤ ℓ
    rw [dist_eq_norm,renPerpendicular_sub]
    have heq : scale z-scale y = R^A • f z-R^A • f y := by
      dsimp [scale]; rw [smul_sub,smul_sub]; abel
    rw [heq,← renPerpendicular_sub,renPerpendicular_eq_middle,renPerpendicular_eq_middle]
    exact ht
  · intro S hS
    have hcard : S.card ≤ ⌊(R^(-(B-A)))^(-q-c/2)⌋₊ := by
      exact Nat.le_floor hS.le
    exact radialMiddle_good_projection_union (ℓ:=ℓ) (e:=e) ρ (C∩Q) (hC.inter hQ) hfull scale hscale
      w hw.le G (by dsimp [ℓ]; positivity) hgrid _ _ (hout z₀ hz₀ p hz₀Γ) S hcard

end
end Falconer
