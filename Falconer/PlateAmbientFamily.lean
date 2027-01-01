import Falconer.PlateAmbientPrepared

/-! One fixed actual coarse limiting relation in the original Hilbert
coordinates, with a measurable antitone family of coarse approximants
and genuine normalized Log plane bounds. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 2500000

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual plate family needed by the radial and analytic inputs.
The fixed limit intersects any prescribed positive original relation;
rectangular complexity applies to the approximants, not to an
arbitrary intersection with that relation. -/
structure PlateAmbientFamily (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) (Log : E × E → E) (R : Set (E × E))
    (k : ℕ) (ω b : ℝ) where
  grid : ℕ → Finset (PlateAddr d × PlateAddr d)
  depth : ∀ j, plateDepth j (grid j)
  ΓN : ℕ → Set (E × E)
  Γ : Set (E × E)
  ΓN_exact : ∀ N, ΓN N = plateAmbientCoarse C D coord grid ω N
  Γ_exact : Γ = ⋂ N, ΓN N
  measurable_N : ∀ N, MeasurableSet (ΓN N)
  measurable_limit : MeasurableSet Γ
  antitone_N : Antitone ΓN
  subset_N : ∀ N, Γ ⊆ ΓN N
  positive_intersection : 0 < (μ.prod ν) (R ∩ Γ)
  positive_limit : 0 < (μ.prod ν) Γ
  mass_N : ∀ N, (μ.prod ν) (ΓN N) =
    ((μ.map coord).prod (ν.map coord)) (plateCoarseSet C D grid ω N)
  mass_limit : (μ.prod ν) Γ =
    ((μ.map coord).prod (ν.map coord)) (⋂ N, plateCoarseSet C D grid ω N)
  tail_exp : ℝ
  tail_exp_pos : 0 < tail_exp
  tail_const : ℝ≥0∞
  tail_const_fin : tail_const < ⊤
  tail_depth : ℕ
  tail : ∀ N ≥ tail_depth,
    (μ.prod ν) (ΓN N \ Γ) ≤ tail_const * ENNReal.ofReal ((plateScale N)^tail_exp)
  rectangles : ∀ N : ℕ,
    ∃ I : Finset (PlateAddr d), (I.card:ℝ) ≤ (2:ℝ)^((d:ℝ)*ω*N) ∧
      ∃ A B : PlateAddr d → Set E, (∀ i ∈ I, MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
        ΓN N = ⋃ i ∈ I, A i ×ˢ B i
  cap_const : ℝ
  cap_const_pos : 0 < cap_const
  cap : ∀ N : ℕ, ∀ r : ℝ, plateScale N ≤ r → r ≤ 1 →
    (∀ x : E, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      ν ({z | (x,z) ∈ ΓN N} ∩ plateAmbientLogBand Log x H.1 r) ≤
        ENNReal.ofReal (cap_const*r^(ω*b))) ∧
    (∀ y : E, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      μ ({z | (z,y) ∈ ΓN N} ∩ plateAmbientLogBand Log y H.1 r) ≤
        ENNReal.ofReal (cap_const*r^(ω*b)))

/-- A near-full family in maximum-coordinate grids produces one fixed
ambient Hilbert relation intersecting the requested positive relation.
No artificial uniform law or new coordinates for the opposite marginal
are introduced. -/
theorem plateAmbientFamily_of_near_full
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E × E → E) (R : Set (E × E)) (hR : 0 < (μ.prod ν) R)
    (k : ℕ) (ω b α : ℝ)
    (hω : 0 < ω) (hω1 : ω ≤ 1)
    (ctail Ctail : ℝ) (hc : 0 < ctail) (hCtail : 0 ≤ Ctail)
    (G : ℕ → ℕ → Finset (PlateAddr d × PlateAddr d))
    (hdepth : ∀ start j, plateDepth j (G start j))
    (href : ∀ start j, G start (j+1) ⊆ plateRefine (G start j) 1)
    (hnear : ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      ∀ᶠ start : ℕ in atTop,
        ENNReal.ofReal θ ≤ ((μ.map coord).prod (ν.map coord))
          (⋂ N, plateCoarseSet C D (G start) ω N))
    (hcap : ∀ᶠ start : ℕ in atTop, ∀ N : ℕ, ∀ r : ℝ,
      plateScale N ≤ r → r ≤ 1 →
      (∀ x ∈ C.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
        (ν.map coord) ({y | (x,y) ∈ plateCoarseSet C D (G start) ω N} ∩
          plateGridDirectionBand (fun p => Log (coord.symm p.1,coord.symm p.2)) x H.1 r) ≤
          ENNReal.ofReal ((2:ℝ)^(b*start)*(2:ℝ)^b*r^(ω*b))) ∧
      (∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
        (μ.map coord) ({x | (x,y) ∈ plateCoarseSet C D (G start) ω N} ∩
          plateGridDirectionBand (fun p => Log (coord.symm p.1,coord.symm p.2)) y H.1 r) ≤
          ENNReal.ofReal ((2:ℝ)^(b*start)*(2:ℝ)^b*r^(ω*b))))
    (htail : ∀ᶠ start : ℕ in atTop, ∀ N : ℕ,
      plateInitialEnd α start ≤ plateCoarseDepth ω N →
      ((μ.map coord).prod (ν.map coord)) (plateCoarseSet C D (G start) ω N \
        (⋂ n, plateCoarseSet C D (G start) ω n)) ≤
        ENNReal.ofReal Ctail * ENNReal.ofReal ((2:ℝ)^ctail*(plateScale N)^(ω*ctail)) *
          (1-ENNReal.ofReal ((2:ℝ)^(-ctail)))⁻¹) :
    Nonempty (PlateAmbientFamily C D coord μ ν Log R k ω b) := by
  let A := fun start => ⋂ N, plateAmbientCoarse C D coord (G start) ω N
  have hAm (start : ℕ) : MeasurableSet (A start) :=
    MeasurableSet.iInter (plateAmbientCoarse_measurable C D coord (G start) ω)
  have hmass : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ᶠ start : ℕ in atTop,
      ENNReal.ofReal θ ≤ (μ.prod ν) (A start) := by
    intro θ hθ hθ1
    filter_upwards [hnear θ hθ hθ1] with start hs
    rw [show A start = ⋂ N, plateAmbientCoarse C D coord (G start) ω N from rfl,
      plateAmbientCoarse_limit_mass]
    exact hs
  obtain ⟨start,hr,hcapN,htailN⟩ := ((plateNearFull_meets_positive (μ.prod ν) A hAm hmass R hR).and
    (hcap.and htail)).exists
  let ΓN := plateAmbientCoarse C D coord (G start) ω
  let Γ := A start
  let q := ENNReal.ofReal ((2:ℝ)^(-ctail))
  have hq : q < 1 := by
    dsimp [q]
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).mpr
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hc)
  let K := ENNReal.ofReal Ctail*ENNReal.ofReal ((2:ℝ)^ctail)*(1-q)⁻¹
  have hK : K < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))
  obtain ⟨N₀,hN₀⟩ := plateCoarseDepth_unbounded hω (plateInitialEnd α start)
  let B := (2:ℝ)^(b*start)*(2:ℝ)^b
  have hB : 0 < B := by dsimp [B]; positivity
  have hΓN (N : ℕ) : Γ ⊆ ΓN N := iInter_subset _ _
  refine ⟨{
    grid := G start
    depth := hdepth start
    ΓN := ΓN
    Γ := Γ
    ΓN_exact := fun _ => rfl
    Γ_exact := rfl
    measurable_N := plateAmbientCoarse_measurable C D coord _ _
    measurable_limit := hAm start
    antitone_N := plateAmbientCoarse_antitone C D coord _ hω.le (href start)
    subset_N := hΓN
    positive_intersection := hr
    positive_limit := hr.trans_le (measure_mono inter_subset_right)
    mass_N := plateAmbientCoarse_mass C D coord μ ν _ _
    mass_limit := plateAmbientCoarse_limit_mass C D coord μ ν _ _
    tail_exp := ω*ctail
    tail_exp_pos := mul_pos hω hc
    tail_const := K
    tail_const_fin := hK
    tail_depth := N₀
    tail := ?_
    rectangles := plateAmbientCoarse_grouped_rectangles C D coord _ ω hω.le hω1 (hdepth start)
    cap_const := B
    cap_const_pos := hB
    cap := ?_ }⟩
  · intro N hN
    change (μ.prod ν) (plateAmbientCoarse C D coord (G start) ω N \
      (⋂ n, plateAmbientCoarse C D coord (G start) ω n)) ≤ K * ENNReal.ofReal ((plateScale N)^(ω*ctail))
    rw [plateAmbientCoarse_excess_mass]
    apply (htailN N (hN₀.trans (plateCoarseDepth_mono hω.le hN))).trans
    rw [ENNReal.ofReal_mul (by positivity)]
    dsimp [K,q]
    ring_nf
    exact le_rfl
  · intro N r hr hr1
    exact plateAmbientCoarse_caps C D coord μ ν Log _ ω N k r _
      (hcapN N r hr hr1).1 (hcapN N r hr hr1).2

end
end FrostmanCube
end Falconer
