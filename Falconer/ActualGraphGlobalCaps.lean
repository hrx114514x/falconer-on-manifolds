import Falconer.NormalizedCapJets
import Falconer.GnomonicCapCoordinates

open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- True globally smooth normalized cap weights, with the same normalized
partition and jets on the entire unit sphere. Their ambient extensions
are obtained by a smooth reciprocal cutoff on the actual denominator
range; no division near a zero denominator is differentiated. -/
theorem exists_actualGraph_global_cap_weights (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ K : ℕ→ℝ, (∀ j, 0≤K j) ∧
      ∀ δ > (0:ℝ), δ ≤ 1 →
      ∃ (S : Finset (sphere (0:E) 1)) (β : sphere (0:E) 1 → E → ℝ),
      (S.card:ℝ)≤(16/δ+1)^Module.finrank ℝ E ∧
      (∀ c∈S, ContDiff ℝ ∞ (β c)) ∧
      (∀ x∈sphere (0:E) 1, (∑ c∈S,β c x)=1 ∧ ∀ c∈S, 0≤β c x ∧ β c x≤1) ∧
      (∀ c∈S, ∀ x:E, δ/4≤dist x (c:E) → β c x=0) ∧
      (∀ c∈S, ∀ x∈sphere (0:E) 1, ∀ j, ‖iteratedFDeriv ℝ j (β c) x‖≤K j*(δ⁻¹)^j) := by
  choose C hC HC using fun j => normalizedAngularCap_iteratedFDeriv_bound μ j
  refine ⟨fun j => C j*4^j,fun j => mul_nonneg (hC j) (by positivity),?_⟩
  intro δ hδ hδ1
  have hr : 0 < δ/4 := by positivity
  obtain ⟨S,hsep,hcover,hcard,hoverlap⟩ := exists_angular_half_cap_net μ hr
  let D := angularCapDenominator S hr
  have hD := angularCapDenominator_contDiff S hr
  obtain ⟨K,hK,HK⟩ := angularCapDenominator_derivative_bound μ 0
  let M := max 1 K
  obtain ⟨g,hg,_,Hg⟩ := exists_smooth_reciprocal_cutoff (M := M) (le_max_left _ _)
  let β (c : sphere (0:E) 1) (x : E) := halfCapBump (c:E) hr x*g (D x)
  have hlow (x : E) (hx : x∈sphere (0:E) 1) : 1≤D x :=
    angularCapDenominator_one_le S hr (hcover ⟨x,hx⟩)
  have hhi (x : E) (hx : x∈sphere (0:E) 1) : D x≤M := by
    have h := HK S (δ/4) hr hsep x
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (hlow x hx))] at h
    exact h.trans (le_max_right _ _)
  have hEq (c : sphere (0:E) 1) (x:E) (hx:x∈sphere (0:E) 1) :
    β c =ᶠ[𝓝 x] fun y => halfCapBump (c:E) hr y/D y := by
    filter_upwards [(Hg (D x) ⟨hlow x hx,hhi x hx⟩).comp_tendsto hD.continuous.continuousAt]
      with y hy
    change g (D y) = (D y)⁻¹ at hy
    simp [β,hy,div_eq_mul_inv]
  refine ⟨S,β,?_,?_,?_,?_,?_⟩
  · convert hcard using 1
    congr 2
    field_simp
    ring
  · intro c _
    exact (halfCapBump (c:E) hr).contDiff.mul (hg.comp hD)
  · intro x hx
    have hpos := zero_lt_one.trans_le (hlow x hx)
    have heq (c : sphere (0:E) 1) : β c x = halfCapBump (c:E) hr x/D x :=
      (hEq c x hx).eq_of_nhds
    constructor
    · simp_rw [heq,← Finset.sum_div]
      change D x / D x = 1
      exact div_self hpos.ne'
    · intro c hc
      rw [heq]
      refine ⟨div_nonneg (halfCapBump (c:E) hr).nonneg hpos.le,?_⟩
      rw [div_le_one hpos]
      exact Finset.single_le_sum (f := fun c : sphere (0:E) 1 => halfCapBump (c:E) hr x)
        (fun c _ => (halfCapBump (c:E) hr).nonneg) hc
  · intro c hc x hx
    simp [β,(halfCapBump (c:E) hr).zero_of_le_dist hx]
  · intro c hc x hx j
    have he' := (show β c =ᶠ[𝓝[univ] x] fun y => halfCapBump (c:E) hr y / D y from by
      simpa only [nhdsWithin_univ] using hEq c x hx).iteratedFDerivWithin (𝕜 := ℝ) j
    have he := he'.self_of_nhdsWithin (mem_univ x)
    simp only [iteratedFDerivWithin_univ] at he
    rw [he]
    refine (HC j S (δ/4) hr hsep c x (hcover ⟨x,hx⟩)).trans_eq ?_
    rw [inv_div,div_eq_mul_inv,mul_pow,mul_assoc]

/-- A genuine chordal radius δ/4 is strictly inside the δ/3 coordinate
cap used in the actual angular IBP. -/
theorem actualGraph_chord_to_gnomonic_support {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (q : E) (hq : ‖q‖=1) (T : E' →ₗᵢ[ℝ] E)
    (hT : ∀ v, ⟪q,T v⟫_ℝ=0)
    (hTr : ∀ v:E, ⟪v,q⟫_ℝ=0 → ∃ a:E', T a=v)
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (β : E→ℝ) (hS : ∀ x:E, δ/4≤dist x q → β x=0) :
    ∀ w:sphere (0:E) 1, β w≠0 → ∃ v∈ball (0:E') (δ/3), gnomonicChart q T v=w := by
  intro w hw
  have hdist : dist (w:E) q < δ/4 := lt_of_not_ge (fun h => hw (hS _ h))
  have hnorm : ‖(w:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using w.property
  obtain ⟨v,hv,hvn⟩ := exists_gnomonicCoord_of_chord q T hq hT (fun v hv => hTr v (by rwa [real_inner_comm])) hnorm
    (show δ/4≤1/2 by linarith) (by rw [← dist_eq_norm]; exact hdist.le)
  exact ⟨v,by rw [mem_ball,dist_zero_right]; linarith,hv⟩

end
end Falconer
