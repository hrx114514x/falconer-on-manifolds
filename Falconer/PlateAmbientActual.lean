import Falconer.PlateAmbientFamily

/-! Actual diffuse near-full curved plate grid on the original Hilbert pair relation. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff Topology
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 2000

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem plateActualDiffuse_ambient_family
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Exp Log : E × E → E) (S T K K' : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hKT : K ⊆ T)
    (hK' : IsCompact K') (hcK' : Convex ℝ K') (hKT' : K' ⊆ T)
    (X Y : Set E) (hX : IsCompact X) (hY : IsCompact Y)
    (hcX : Convex ℝ X) (hcY : Convex ℝ Y)
    (hCX : ∀ x ∈ C.carrier, coord.symm x ∈ X)
    (hDY : ∀ y ∈ D.carrier, coord.symm y ∈ Y)
    (hXY : X ×ˢ Y ⊆ K) (hYX : Y ×ˢ X ⊆ K')
    (δ : ℝ) (hδ : 0 < δ)
    (hγ : ∀ p ∈ K, fderiv ℝ (fun q => Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p)
    (hγ' : ∀ p ∈ K', fderiv ℝ (fun q => Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p)
    (hsep : ∀ p ∈ K, δ ≤ ‖Log p‖)
    (hsep' : ∀ p ∈ K', δ ≤ ‖Log p‖)
    (ξ η : Measure E) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
    (hξ : (ξ.map coord) C.carrier = 1) (hη : (η.map coord) D.carrier = 1)
    (hξX : ξ Xᶜ = 0) (hηY : η Yᶜ = 0)
    (k : ℕ) (hk : 1 ≤ k)
    (sξ sη Lξ Lη : ℝ) (hLξ : 0 ≤ Lξ) (hLη : 0 ≤ Lη)
    (hsξ : sξ ≤ (Module.finrank ℝ E:ℝ)) (hsη : sη ≤ (Module.finrank ℝ E:ℝ))
    (hFξ : ∀ y ρ, 0 ≤ ρ → ξ (closedBall y ρ) ≤ ENNReal.ofReal (Lξ*ρ^sξ))
    (hFη : ∀ y ρ, 0 ≤ ρ → η (closedBall y ρ) ≤ ENNReal.ofReal (Lη*ρ^sη))
    (hdiff : ∀ x ∈ Y, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      ξ ((fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H)) = 0)
    (hdiff' : ∀ x ∈ X, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      η ((fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H)) = 0)
    {α b omegaVal : ℝ} (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (homegaVal : 0 < omegaVal) (homegaVal1 : omegaVal ≤ 1)
    (hgapξ : 0 < sξ-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α-8*b/α)
    (hgapη : 0 < sη-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α-8*b/α)
    (R : Set (E × E)) (hR : 0 < (ξ.prod η) R) :
      Nonempty (PlateAmbientFamily C D coord ξ η Log R k omegaVal b) := by
  obtain ⟨M₀,L₀,M₁,L₁,ctail,Ctail,hc,hCtail,hnear⟩ := plateActualDiffuse_coarse_near_full C D coord
    Exp Log S T K K' hS hT hExp hLog hright hleft hK hcK hKT hK' hcK' hKT'
    X Y hX hY hcX hcY hCX hDY hXY hYX δ hδ hγ hγ' hsep hsep'
    ξ η hξ hη hξX hηY k hk sξ sη Lξ Lη hLξ hLη hsξ hsη hFξ hFη hdiff hdiff'
    hα hα1 hb homegaVal homegaVal1 hgapξ hgapη
  let μ := ξ.map coord
  let ν := η.map coord
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  let logCoord := fun p : (Fin d → ℝ) × (Fin d → ℝ) => Log (coord.symm p.1,coord.symm p.2)
  let G := fun start j => (plateGridActualDelayed C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k start b j).1
  let band := plateGridScaleBand C logCoord M₀ L₀ k
  let revBand := plateGridScaleBand D logCoord M₁ L₁ k
  let τ := fun n => (plateScale n)^b
  have hτ (n : ℕ) : 0 < τ n := by unfold τ plateScale; positivity
  apply plateAmbientFamily_of_near_full C D coord ξ η Log R hR k omegaVal b α homegaVal homegaVal1
    ctail Ctail hc hCtail G
    (fun start j => (plateGridActualDelayed C D μ ν logCoord logCoord M₀ L₀ M₁ L₁ k start b j).2)
    (fun start => plateDelayedSeq_refinement C D μ ν band revBand τ hτ start)
  · intro θ hθ hθ1
    exact (hnear θ hθ hθ1).mono (fun _ h => h.1)
  · exact (hnear 0 le_rfl zero_lt_one).mono (fun _ h => h.2.1)
  · exact (hnear 0 le_rfl zero_lt_one).mono (fun _ h => h.2.2.1)

theorem PlateAmbientFamily.subset_box
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) (Log : E × E → E) (R : Set (E × E)) (k : ℕ)
    (omegaVal b : ℝ) (P : PlateAmbientFamily C D coord μ ν Log R k omegaVal b)
    (X Y : Set E) (hCX : ∀ x ∈ C.carrier, coord.symm x ∈ X)
    (hDY : ∀ y ∈ D.carrier, coord.symm y ∈ Y) :
    ∀ N, P.ΓN N ⊆ X ×ˢ Y := by
  intro N p hp
  rw [P.ΓN_exact N] at hp
  change (coord p.1,coord p.2) ∈ plateCoarseSet C D P.grid omegaVal N at hp
  obtain ⟨a,b,hab,ha,hb⟩ := (plateTable_mem C D _ _ _).mp hp
  exact ⟨by simpa using hCX _ (C.descend_subset a ha),
    by simpa using hDY _ (D.descend_subset b hb)⟩

end
end FrostmanCube
end Falconer
