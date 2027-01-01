import Falconer.ActualProjectionOriginalNormalization
import Falconer.ProjectionActualNormalizedMean

open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω]

/-- Actual full original projection test Markov estimate, with the
original conditioned mass restored exactly and real physical tolerance
scaled to the unit anchor. No change to the angular law. -/
theorem originalProjection_actual_Markov
    (R : ℝ) (hR : 0<R) {S : ℝ} (hS : 0≤S) (hd : (Module.finrank ℝ E:ℝ)≤2*S) :
    ∃ C : ℝ≥0∞, C<⊤ ∧
    ∀ (ρ : Measure E) [IsFiniteMeasure ρ] (Y : Set E) (hY : MeasurableSet Y)
    (z : E) {s : ℝ} (hs : 0<s) (hpos : ρ Y≠0),
    let τ := originalProjectionNormalizedLaw ρ Y z s
    (∀ᵐ x ∂τ, ‖x‖≤R) →
    ∀ (ν : Measure Ω) [IsFiniteMeasure ν]
    (B : Ω→E→L[ℝ]ℝ) (v : Ω→E) (hv : Measurable v) (hu : ∀ ω, ‖v ω‖=1)
    (c : Ω→ℝ) (hc : Measurable c)
    (hB : ∀ ω x, B ω x=c ω*⟪v ω,x⟫_ℝ)
    {a W H K L rmin : ℝ} (ha : 0<a) (hcn : ∀ ω, a≤|c ω|)
    (hW : 0≤W) (hH : 0<H) (hrmin : 0≤rmin)
    (hK : 1≤K) (hL : 1≤L) (hν : ν univ≤1) (hmin : rmin*H≤4)
    (hsp : ∀ x : E, ∀ r : ℝ, H⁻¹≤r → r≤1 → τ (closedBall x r)≤ENNReal.ofReal (K*r^S))
    (hcap : ∀ ω r, rmin≤r → r≤1 → ν (v ⁻¹' closedBall (v ω) r)≤ENNReal.ofReal (L*r^S))
    (N : ℕ) (hN : H≤(2:ℝ)^N) (T : ℝ≥0∞),
    ENNReal.ofReal ((2/Real.pi)^2)*T*
      ν {ω | T*(ρ Y)^2 < (ρ.prod ρ) {xy∈Y×ˢY | |B ω (xy.1-xy.2)|≤W}} ≤
      ENNReal.ofReal (2/H+2*(W/s)/a)*(ν univ+N*(C*ENNReal.ofReal (K*L))) := by
  obtain ⟨C,hC,HC⟩ := projection_actual_normalized_Markov_bandwidth (V:=E) (Ω:=Ω) R hR hS hd
  refine ⟨C,hC,?_⟩
  intro ρ instρ Y hY z s hs hpos
  dsimp only
  intro hsupp ν instν B v hv hu c hc hB a W H K L rmin ha hcn hW hH hrmin hK hL hν hmin hsp hcap N hN T
  let τ := originalProjectionNormalizedLaw ρ Y z s
  haveI : IsProbabilityMeasure τ := originalProjectionNormalizedLaw_probability ρ Y hY z s hpos
  have hevent : {ω | T*(ρ Y)^2 < (ρ.prod ρ) {xy∈Y×ˢY | |B ω (xy.1-xy.2)|≤W}} =
      {ω | T<(τ.prod τ) {xy | |c ω*(⟪v ω,xy.1⟫_ℝ-⟪v ω,xy.2⟫_ℝ)|≤W/s}} := by
    ext ω
    change T*(ρ Y)^2 < (ρ.prod ρ) {xy∈Y×ˢY | |B ω (xy.1-xy.2)|≤W} ↔ _
    rw [originalProjectionNormalized_bad_iff ρ Y hY z hs hpos (B ω) W T]
    simp only [hB,inner_sub_right,Set.mem_setOf_eq,τ]
  rw [hevent]
  exact HC ν τ hsupp v hv hu c hc ha hcn (div_nonneg hW hs.le) hH hrmin
    hK hL hν hmin hsp hcap N hN T

/-- Support radius of the normalized full anchor is a fixed geometric
constant of dimension, in the same original Hilbert chart. -/
theorem originalProjectionNormalized_support_cube {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (ρ : Measure E) [IsFiniteMeasure ρ] :
    let Y := suffixPhysicalCube b o C
    let z := suffixPhysicalCentre b o C
    let τ := originalProjectionNormalizedLaw ρ Y z C.side
    ∀ᵐ x ∂τ, ‖x‖≤Real.sqrt d := by
  dsimp only
  let Y := suffixPhysicalCube b o C
  let z := suffixPhysicalCentre b o C
  let f := fun x:E => C.side⁻¹ • (x-z)
  have hf : Measurable f := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have H : ∀ᵐ x ∂(ρ.restrict Y).map f, ‖x‖≤Real.sqrt d := by
    apply (ae_map_iff hf.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)).2
    filter_upwards [ae_restrict_mem (suffixPhysicalCube_measurable b o C)] with x hx
    have hd := suffixPhysicalCube_diam b o C hx (suffixPhysicalCentre_mem b o C)
    change ‖C.side⁻¹ • (x-z)‖≤Real.sqrt d
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr C.pos),← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr C.pos.le)).trans_eq (by
      field_simp [C.pos.ne'] <;> ring)
  exact Measure.ae_smul_measure H _

end
end Falconer
