import Falconer.RadialActualOuterComplete
import Falconer.RadialActualMeshPrepared

/-! The two actual outer contact factors are paid on the selected fixed
mesh tree. Their profile bounds follow from the actual retained class
representative, rather than extra assumed inequalities. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialOuterChart_factors_eventual
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hroot : μ C.carrier = 1)
    (Log : E × E → E) (O : Set (E × E)) (P Z : Set E)
    (hC : ∀ x ∈ C.carrier, coord.symm x ∈ Z) (hPZ : P ×ˢ Z ⊆ O)
    (hsep : Disjoint P Z) (x₀ : E) {δ K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hP : P ⊆ closedBall x₀ δ) (hZ : Z ⊆ closedBall x₀ δ)
    (hgeo : ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
      ‖radialLogDirection Log y x-radialLogDirection Log y x'‖ ≤ r →
        ‖radialLogDirection Log x x'-radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
        ‖radialLogDirection Log x x'-(-radialLogDirection Log x y)‖ ≤ K*r/dist x x')
    {c h lam err ε q s t : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlam : 0 < lam) (hlamθ : lam ≤ (c*h/20)/400)
    (herr : err ≤ (c*h/20)/32) (hε : 0 ≤ ε)
    (hεθ : ε ≤ (c*h/20)/16) (hq : 0 ≤ q) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (M : ℕ), 0 < M →
      (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam →
      ∀ ref, ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N →
      ∀ j k (hv : C.radialFixedContactValid μ lam N ref s t q err j k),
      ∀ Γ : Set ((Fin d → ℝ) × E), MeasurableSet Γ → Γ ⊆ C.carrier ×ˢ P →
      Γ ⊆ Prod.fst ⁻¹' (C.radialFixedLabelDensityBad μ lam N M)ᶜ →
      let π := fun p : E × (Fin d → ℝ) => radialLogBoxBorel Log O P (p.1,coord.symm p.2)
      Measurable π →
      (∀ z v r, radialDepthRadius N ≤ r → r ≤ 1 →
        (ν.restrict (Prod.mk z ⁻¹' Γ))
          ((fun p => radialLogDirection Log (coord.symm z) p) ⁻¹' closedBall v r) ≤
          ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
      let tree := radialFrostmanContactTree_of_depths C j k N hv.1.le hv.2.1
      let lv := radialFrostmanContactLevels j k N
      ∀ i < 3, i ≠ 1 → ∀ n ∈ tree.parents i,
        (μ.prod ν) (radialActualBadParent μ (C.radialFixedLabelClass μ lam N M ref)
          (tree.cell n) Γ π (L/2^(lv i))
          (radialActualContactFactor ((2:ℝ)^N) q ((j:ℝ)/N) ((k:ℝ)/N) c (c*h/20) i)) ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-c*h/40)) *
          (μ.restrict (C.radialFixedLabelClass μ lam N M ref)) (tree.cell n) := by
  classical
  obtain ⟨N₀,hpay⟩ := radialOuterChart_payment_eventual C coord μ ν hroot Log O P Z hC
    hPZ hsep x₀ hK hL hP hZ hgeo (θ:=c*h/20)
    (by positivity) hlam hlamθ herr hε hεθ hq
  refine ⟨max N₀ 1,?_⟩
  intro N hN M hM hgap ref href j k hv Γ hΓm hΓ hΓgood
  dsimp only
  intro hπ hcap i hi hne n hn
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  let lv := radialFrostmanContactLevels j k N
  have hparents : n ∈ radialGridParents lv i := hn
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hparents
  obtain ⟨u,hu,rfl⟩ := (FrostmanCube.frontier_spec _).mp hp
  have hvalid : radialGridValid lv (i+1,p) := ⟨by omega,hu⟩
  have hcell : (radialFrostmanContactTree_of_depths C j k N hv.1.le hv.2.1).cell (i+1,p)
      = (C.descend p).carrier := by
    change radialGridCell C lv (i+1,p) = _
    simp [radialGridCell,hvalid]
  rw [hcell]
  have hpay' := hpay N ((le_max_left N₀ 1).trans hN) M hM hgap ref href
  have hfirst := hv.2.2.2.2.2.2.1
  have hlast := hv.2.2.2.2.2.2.2.2
  interval_cases i
  · have hu' : p.length = k := hu
    have hb := hpay' k N hv.2.1 le_rfl p hu' Γ hΓm hΓ hΓgood hπ hcap
      (q/N+2*lam) (Or.inr le_rfl) (fun z hkz hzN => by simpa [add_assoc] using hlast z hkz hzN)
    have hNN : (N:ℝ)/(N:ℝ) = 1 := div_self (by exact_mod_cast hNpos.ne')
    simpa [radialActualContactFactor,radialFrostmanContactLevels,hNN,
      show -(c*h/20)/2 = -c*h/40 by ring] using hb
  · contradiction
  · have hu' : p.length = 0 := hu
    have hb := hpay' 0 j (Nat.zero_le _) (hv.1.le.trans hv.2.1) p hu'
      Γ hΓm hΓ hΓgood hπ hcap (err+lam) (Or.inl le_rfl)
      (fun z _ hz => by simpa [zero_div,sub_zero,add_assoc] using hfirst z hz)
    simpa [radialActualContactFactor,radialFrostmanContactLevels,
      show -(c*h/20)/2 = -c*h/40 by ring] using hb

end
end FrostmanCube
end Falconer
