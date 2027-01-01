import Falconer.RadialMiddleAnchorGrid
import Falconer.RadialMiddleAngularPlate

/-! The actual half-open parent, shifted normalized law and fixed grid
instantiate the middle payment with no additional geometric premises.
Only avoidance of the true finite bad angular set remains. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialMiddle_actual_parent_payment
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Set (Fin d → ℝ)) (hQ : MeasurableSet Q)
    (Log : E × E → E) (O : Set (E × E)) (P Z : Set E)
    (hC : ∀ x ∈ C.carrier, coord.symm x ∈ Z) (hPZ : P ×ˢ Z ⊆ O)
    (K : Set (E×E)) (hPK : P ×ˢ Z ⊆ K)
    {u H : ℝ} (hu : 0<u) (hH : 0≤H)
    (hgeom : ∀ p ∈ K, ∀ v : E,
      let e := radialLogDirection Log p.2 p.1
      let D := fderiv ℝ (radialLogDirection Log p.1) p.2
      ‖e‖ = 1 ∧ D e = 0 ∧ (⟪e,v⟫_ℝ = 0 → u*‖v‖ ≤ ‖D v‖))
    (hTaylor : ∀ x z₀ : E, ∀ V : Set E, ∀ r : ℝ,
      Convex ℝ V → (x,z₀) ∈ K → (∀ y ∈ V, (x,y) ∈ K) →
      V ⊆ closedBall z₀ r →
      ∀ y ∈ V, ∀ z ∈ V,
        ‖radialLogDirection Log x y-radialLogDirection Log x z-
          fderiv ℝ (radialLogDirection Log x) z₀ (y-z)‖ ≤ H*r*‖y-z‖)
    (N j k : ℕ) (hN : 0<N) (hmargin : (k:ℝ)/N ≤ 2*((j:ℝ)/N))
    (parent : List (Fin d → Bool)) (hparent : parent.length=j)
    {q c h L e : ℝ} (hh : h ≤ (k:ℝ)/N-(j:ℝ)/N) (hh0 : 0≤h) (hc : 0≤c) (hL : 0≤L)
    (Γ : Set ((Fin d → ℝ)×E)) (hΓ : MeasurableSet Γ) (hΓbox : Γ ⊆ C.carrier ×ˢ P)
    (G : Finset E)
    (hgrid : ∀ z ∈ (C.descend parent).carrier, ∃ a ∈ G,
      ‖C.radialMiddleScale coord parent j z-a‖ ≤ e)
    (hπ : Measurable (fun p : E × (Fin d → ℝ) => radialLogBoxBorel Log O P (p.1,coord.symm p.2)))
    (hout : ∀ z ∈ Q∩(C.descend parent).carrier, ∀ p, (z,p) ∈ Γ →
      radialLogDirection Log (coord.symm z) p ∉ renBadDirections
        (Measure.map (C.radialMiddleScale coord parent j) (radialActualParentLaw μ Q (C.descend parent).carrier))
        G ⌊(((2:ℝ)^N)^(-((k:ℝ)/N-(j:ℝ)/N)))^(-q-c/2)⌋₊
        (4*(((L+2*(H*(‖coord.symm.toContinuousLinearMap‖*C.side)^2))/u)*((2:ℝ)^N)^((j:ℝ)/N-(k:ℝ)/N))+2*e)
        (ENNReal.ofReal ((((2:ℝ)^N)^(-((k:ℝ)/N-(j:ℝ)/N)))^c))) :
    (μ.prod ν) (radialActualBadParent μ Q (C.descend parent).carrier Γ
      (fun p : E × (Fin d → ℝ) => radialLogBoxBorel Log O P (p.1,coord.symm p.2)) (L/2^k)
      (radialActualContactFactor ((2:ℝ)^N) q ((j:ℝ)/N) ((k:ℝ)/N) c (c*h/20) 1)) ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-c*h/40)) * (μ.restrict Q) (C.descend parent).carrier := by
  let V := coord.symm '' (C.descend parent).carrier
  have hV : Convex ℝ V := (C.descend parent).radial_cube_Hilbert_convex coord
  have hCV : ∀ z ∈ Q∩(C.descend parent).carrier, coord.symm z ∈ V :=
    fun z hz => ⟨z,hz.2,rfl⟩
  have hR : 1<(2:ℝ)^N := one_lt_pow₀ (by norm_num) hN.ne'
  have hD₀ : 0 ≤ ‖coord.symm.toContinuousLinearMap‖*C.side := mul_nonneg (norm_nonneg _) C.pos.le
  have hball : ∀ z ∈ Q∩(C.descend parent).carrier,
      V ⊆ closedBall (coord.symm z) ((‖coord.symm.toContinuousLinearMap‖*C.side)*((2:ℝ)^N)^(-((j:ℝ)/N))) :=
    fun z hz => C.radial_cube_Hilbert_parent_ball coord parent _ (hCV z hz) N j hN hparent
  have hdom (p : E) (hp : ∃ z ∈ Q∩(C.descend parent).carrier, (z,p) ∈ Γ) :
      ∀ y ∈ V, (p,y) ∈ K := by
    obtain ⟨z,hz,hzp⟩ := hp
    intro y hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact hPK ⟨(hΓbox hzp).2,hC v (C.descend_subset parent hv)⟩
  have hactual (p : E) (hp : ∃ z ∈ Q∩(C.descend parent).carrier, (z,p) ∈ Γ)
      (y : Fin d → ℝ) (hy : y∈Q∩(C.descend parent).carrier) :
      radialLogBoxBorel Log O P (p,coord.symm y) = radialLogDirection Log p (coord.symm y) := by
    obtain ⟨z,hz,hzp⟩ := hp
    exact radialLogBoxBorel_eq Log O P p _ (hΓbox hzp).2 (hPZ ⟨(hΓbox hzp).2,hC y (C.descend_subset parent hy.2)⟩)
  have hscale : (fun z : Fin d → ℝ => ((2:ℝ)^N)^((j:ℝ)/N) •
      (coord.symm z-coord.symm (C.descend parent).origin)) = C.radialMiddleScale coord parent j := by
    funext z
    rw [radial_dyadic_contact_scale N j hN]
    rfl
  have hp := radialActualParent_middle_geometric μ ν Q (C.descend parent).carrier hQ
    (C.descend parent).carrier_measurable Γ hΓ coord.symm coord.symm.continuous.measurable
    _ hπ Log V hV hCV hu hH hgeom hTaylor hR hmargin hh hh0 hc hD₀ hL hball hdom hactual
    (coord.symm (C.descend parent).origin) G (e:=e)
    (by intro z hz; simpa [radialMiddleScale,radial_dyadic_contact_scale N j hN] using hgrid z hz.2)
    (by rw [hscale]; exact hout)
  rw [radial_dyadic_contact_scale_neg N k hN, mul_one_div] at hp
  exact hp

end
end FrostmanCube
end Falconer
