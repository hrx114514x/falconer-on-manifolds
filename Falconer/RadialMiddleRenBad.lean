import Falconer.RadialMiddleBadFibre
import Falconer.RenRadialIsometry

/-! The actual selected middle-parent bad set has the exact width,
mass and integer tube bound of the relative-scale Ren theorem. The
only unresolved incidence input is its genuine dual lower bound. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal ContDiff

theorem radialMiddleDelta_contact_identity (N j k : ℕ) (hN : 0<N) (hjk : j≤k) :
    radialMiddleDelta j k = (radialMiddleR N)^(-((k:ℝ)/N-(j:ℝ)/N)) := by
  unfold radialMiddleDelta radialMiddleR
  rw [← Real.rpow_natCast (2:ℝ) N,← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
  congr 1
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_sub hjk]
  field_simp

namespace FrostmanCube
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
local notation "V" => RenGraphSampleSpace d

theorem PlateAmbientFamily.coordinate_middle_bad_fibre_of_dual
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (iso : E ≃ₗᵢ[ℝ] V) (hd : 0<d) (basis : OrthonormalBasis (Fin d) ℝ V)
    (vol : Measure V) [vol.IsAddHaarMeasure]
    (volP : Measure (V→L[ℝ] V)) [volP.IsAddHaarMeasure]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hroot : (μ.map coord) C.carrier=1)
    (Log : E×E → E) (R : Set (E×E)) (m : ℕ) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R m omegaVal b)
    (hsmall : ‖coord.symm.toContinuousLinearMap‖*C.side<1)
    {q t' κ c η u εRen Cwidth : ℝ}
    (hq : 0≤q) (ht' : 0≤t') (hκ : 0≤κ) (hκq : κ≤q) (hκband : κ≤omegaVal*b)
    (hc : 0≤c) (hηu : η≤u) (hcu : c≤u) (hu : 0<u)
    (hεRen : 10*u<εRen) (hwidth : 0≤Cwidth) :
    ∃ N₀ : ℕ, ∀ {lam : ℝ} (hlam : 0<lam) (N M : ℕ) (hN : 0<N) (hM : 0<M),
      (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ))≤lam →
      ∀ ref ∈ C.radialRetainedLeaves (μ.map coord) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N,
      ∀ (s t err : ℝ) (ht : 0≤t) (j k : ℕ)
        (hv : C.radialFixedContactValid (μ.map coord) lam N ref s t q err j k),
      N₀≤k-j →
      renGraphDualNiceLowerAt basis (k-j) m q t' κ εRen 1 (2*Cwidth+5) →
      ∀ parent : List (Fin d → Bool), parent.length=j →
      ∀ G : Set ((Fin d → ℝ)×E), MeasurableSet G →
      (∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ P.ΓN N) →
      G ⊆ Prod.fst ⁻¹' (C.radialFixedLabelDensityBad (μ.map coord) lam N M)ᶜ →
      ∀ (O : Set (E×E)), IsOpen O → ContDiffOn ℝ ∞ Log O →
      (∀ p ∈ O, Log p ≠ 0) →
      (∀ z p, (z,p) ∈ G → (coord.symm z,p) ∈ O) →
      ∀ {β ε h : ℝ}, β≤η*h/4 → 0≤h → 0≤η →
      h≤((k-j:ℕ):ℝ)/N →
      P.cap_const≤(radialMiddleR N)^(η*h/4) →
      (radialMiddleR N)^(ε+β)≤(radialMiddleDelta j k)^(-η) →
      (∀ z v r, radialMiddleDelta j k ≤ r → r≤1 →
        (ν.restrict (Prod.mk z ⁻¹' G)) {p | radialLogDirection Log (coord.symm z) p ∈ closedBall v r} ≤
          ENNReal.ofReal ((radialMiddleR N)^ε*r^q)) →
      (∀ r, radialMiddleDelta j k ≤ r → r≤1 →
        let A := C.side/max 1 ‖coord.toContinuousLinearMap‖
        A*radialMiddleDelta j k ≤ max 1 A*r ∧
        (7:ℝ)^d*(radialMiddleR N)^(t/N+11*lam)*2^t*((max 1 A*r)/A)^t ≤
          (radialMiddleDelta j k)^(-η)*r^t') →
      ∀ grid : Finset E,
      let Q := C.radialFixedLabelClass (μ.map coord) lam N M ref
      let α := Measure.map (C.radialMiddleScale coord parent j)
        (radialActualParentLaw (μ.map coord) Q (C.descend parent).carrier)
      let δ := radialMiddleDelta j k
      let Bad := renBadDirections α grid ⌊δ^(-q-c/2)⌋₊ (Cwidth*δ) (ENNReal.ofReal (δ^c))
      ∀ᵐ z ∂(μ.map coord).restrict (Q∩(C.descend parent).carrier),
        (ν.restrict (Prod.mk z ⁻¹' G)) {p | radialLogBorel Log O (coord.symm z,p) ∈ Bad} ≤
          ENNReal.ofReal ((radialMiddleR N)^(-β)) := by
  classical
  obtain ⟨N₀,hmain⟩ := ren_radial_normalized_bad_isometry iso hd basis vol volP
    (R₀:=‖coord.symm.toContinuousLinearMap‖*C.side) (q:=q) (t:=t') (κ:=κ) (c:=c)
    (η:=η) (u:=u) (ε:=εRen) (Cwidth:=Cwidth) (Cm:=1) m
    (mul_nonneg (norm_nonneg _) C.pos.le) hsmall hq ht' hκ hκq hc hηu hcu hu hεRen hwidth (by norm_num)
  refine ⟨N₀,?_⟩
  intro lam hlam N M hN hM hgap ref href s t err ht j k hv hdepth hdeep
    parent hp G hGm hG htrim O hO hLog hn hGO β ε h hβ hh hη hrelgap hC hcapbudget hcap hpointbudget grid
  let δ := radialMiddleDelta j k
  have hδ : 0<δ := (radialMiddle_numeric_delta (j:=j) hv.2.1).1
  have hm : (⌊δ^(-q-c/2)⌋₊:ℝ)≤1*δ^(-(q+c/2)) := by
    rw [one_mul,show -(q+c/2) = -q-c/2 by ring]
    exact Nat.floor_le (Real.rpow_nonneg hδ.le _)
  apply P.coordinate_middle_bad_fibre C D coord μ ν hroot Log R m omegaVal b
    hlam N M hN hM hgap ref href s t q err ht j k hv parent hp G hGm hG htrim O hO hLog hn hGO
    hβ hh hη hrelgap hC hcapbudget hcap hpointbudget grid ⌊δ^(-q-c/2)⌋₊
    (Cwidth*δ) (ENNReal.ofReal (δ^c))
  intro hα hαsupp hpoint σ hσ hσsupp hσcap hσplane
  haveI := hα
  haveI := hσ
  apply hmain j k hdepth hdeep _ σ grid _ hm hαsupp hσsupp hpoint hσcap
  intro W hW r hr hr1
  have h := hσplane W hW r hr hr1
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hr) hr1 hκband)
      (Real.rpow_nonneg hδ.le _)))

end FrostmanCube
end
end Falconer
