import Falconer.RegularMeshProfile
import Falconer.ProjectionActualNormalizedMean

/-! The interpolated analytic mesh profile supplies the actual class
conditional Frostman law on every occupied anchor. The root mass cancels,
including at non-mesh depths. The directional cap assumption is still
the prepared angular law for the particular normalized test. -/
open Set MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace
namespace Falconer
noncomputable section
def regularMeshInterpolant (depth : ℕ → ℕ) (J : ℕ) (b : ℕ → ℕ) (t : ℕ) : ℝ :=
  if h : ∃ i, i < J ∧ depth (i+1) ≤ t ∧ t ≤ depth i then
    let i := Classical.choose h
    regularMeshLine (depth (i+1):ℝ) (depth i:ℝ) (regularMeshProfile b J (i+1):ℝ)
      ((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)) (t:ℝ)
  else 0

theorem regularMesh_line_consistency (depth : ℕ → ℕ) (J : ℕ) (b : ℕ → ℕ)
    (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hstrict : ∀ j < J, depth (j+1) < depth j)
    (i k t : ℕ) (hi : i < J) (hk : k < J)
    (hilo : depth (i+1) ≤ t) (hihi : t ≤ depth i)
    (hklo : depth (k+1) ≤ t) (hkhi : t ≤ depth k) :
    regularMeshLine (depth (i+1):ℝ) (depth i:ℝ) (regularMeshProfile b J (i+1):ℝ)
      ((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)) (t:ℝ) =
    regularMeshLine (depth (k+1):ℝ) (depth k:ℝ) (regularMeshProfile b J (k+1):ℝ)
      ((regularMeshProfile b J k:ℝ)-(regularMeshProfile b J (k+1):ℝ)) (t:ℝ) := by
  have step (a c : ℕ) (hac : a < c) (haj : a < J) (hcj : c < J)
      (halt : depth (a+1) ≤ t) (hct : t ≤ depth c) :
      regularMeshLine (depth (a+1):ℝ) (depth a:ℝ) (regularMeshProfile b J (a+1):ℝ)
        ((regularMeshProfile b J a:ℝ)-(regularMeshProfile b J (a+1):ℝ)) (t:ℝ) =
      regularMeshLine (depth (c+1):ℝ) (depth c:ℝ) (regularMeshProfile b J (c+1):ℝ)
        ((regularMeshProfile b J c:ℝ)-(regularMeshProfile b J (c+1):ℝ)) (t:ℝ) := by
    have hm := antitone_nat_of_succ_le hdepth
    have hEq : c = a+1 := by
      by_contra! hne
      have h := hm (show a+2 ≤ c by omega)
      have hs := hstrict (a+1) (by omega)
      change depth (a+2) < depth (a+1) at hs
      omega
    have htEq : t = depth c := by
      rw [← hEq] at halt
      omega
    have hne : (depth c:ℝ) - (depth (c+1):ℝ) ≠ 0 := by
      have h : (depth (c+1):ℝ) < depth c := by exact_mod_cast hstrict c hcj
      linarith
    rw [htEq,hEq]
    -- hEq rewrites c to a+1 everywhere, hne still indexed c
    rw [hEq] at hne
    unfold regularMeshLine
    rw [sub_self,mul_zero,zero_div,add_zero]
    field_simp [hne]
    <;> ring
  rcases lt_trichotomy i k with h | h | h
  · exact step i k h hi hk hilo hkhi
  · subst k; rfl
  · exact (step k i h hk hi hklo hihi).symm

theorem regularMeshInterpolant_on_interval (depth : ℕ → ℕ) (J : ℕ) (b : ℕ → ℕ)
    (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hstrict : ∀ j < J, depth (j+1) < depth j)
    (i t : ℕ) (hi : i < J) (hlo : depth (i+1) ≤ t) (hhi : t ≤ depth i) :
    regularMeshInterpolant depth J b t =
      regularMeshLine (depth (i+1):ℝ) (depth i:ℝ) (regularMeshProfile b J (i+1):ℝ)
      ((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)) (t:ℝ) := by
  have h : ∃ k, k < J ∧ depth (k+1) ≤ t ∧ t ≤ depth k := ⟨i,hi,hlo,hhi⟩
  unfold regularMeshInterpolant
  rw [dif_pos h]
  exact regularMesh_line_consistency depth J b hdepth hstrict _ i t
    (Classical.choose_spec h).1 hi (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2 hlo hhi
end

namespace FrostmanCube
noncomputable section
set_option maxHeartbeats 1000000
variable {d N : ℕ}

/-- Every depth lies in a nondegenerate interval of a strictly descending
mesh, including the finest and coarsest endpoints. -/
theorem regularMesh_bracket (depth : ℕ → ℕ) (J t : ℕ)
    (hJ : 0 < J) (hz : depth J = 0) (ht : t ≤ depth 0)
    (hstrict : ∀ i < J, depth (i+1) < depth i) :
    ∃ i, i < J ∧ depth (i+1) ≤ t ∧ t ≤ depth i := by
  by_cases he : t = depth 0
  · exact ⟨0,hJ,by rw [he]; exact (hstrict 0 hJ).le,he.le⟩
  have hex : ∃ j, depth j ≤ t := ⟨J, by rw [hz]; omega⟩
  let k := Nat.find hex
  have hk : k ≤ J := Nat.find_min' hex (by rw [hz]; omega)
  have hkt : depth k ≤ t := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra! hh
    have hz' : k = 0 := by omega
    rw [hz'] at hkt
    omega
  refine ⟨k-1,by omega,?_ ,?_⟩
  · rwa [show k-1+1=k by omega]
  · exact (le_of_lt (lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))))

/-- Conversion of bounds normalized by one common positive mass into
an actual ENNReal inequality. There is no replacement by bin weights. -/
theorem regularClass_common_mass_cancel
    {A B G : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hG : 0 < G.toReal)
    {m₀ m₁ e : ℝ}
    (ha : (2:ℝ)^(-m₀-e) ≤ A.toReal/G.toReal)
    (hb : B.toReal/G.toReal ≤ (2:ℝ)^(-m₁+e)) :
    B ≤ ENNReal.ofReal ((2:ℝ)^(2*e)*(2:ℝ)^(m₀-m₁)) * A := by
  have hc : 0 ≤ (2:ℝ)^(2*e)*(2:ℝ)^(m₀-m₁) := by positivity
  have he : ((2:ℝ)^(2*e)*(2:ℝ)^(m₀-m₁))*(2:ℝ)^(-m₀-e) =
      (2:ℝ)^(-m₁+e) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have h := hb.trans (he ▸ mul_le_mul_of_nonneg_left ha hc)
  have hreal : B.toReal ≤ ((2:ℝ)^(2*e)*(2:ℝ)^(m₀-m₁))*A.toReal := by
    apply (div_le_div_iff_of_pos_right hG).mp
    simpa [mul_div_assoc] using h
  have h' := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hB, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hA] at h'
  exact h'

/-- The actual probability measure obtained by scaling the original
restricted anchor to unit side in Euclidean coordinates. -/
def actualNormalizedCoordinateLaw (μ : Measure (Fin d → ℝ)) (C : FrostmanCube d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (conditionalLaw μ C).map (fun x =>
    (WithLp.equiv 2 (Fin d → ℝ)).symm (C.side⁻¹ • (x-C.origin)))

theorem conditionalLaw_rescaled_euclidean_exact (μ : Measure (Fin d → ℝ))
    (C : FrostmanCube d) (N : ℕ) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hpos : μ C.carrier ≠ 0) (hfin : μ C.carrier ≠ ⊤)
    (hbudget : ∀ p : List (Fin d → Bool), p.length ≤ N →
      μ (C.descend p).carrier ≤ ENNReal.ofReal (K*((2:ℝ)^p.length)⁻¹^S) * μ C.carrier) :
    let ν := actualNormalizedCoordinateLaw μ C
    IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, ‖x‖ ≤ max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)) ∧
      (∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        ν (closedBall z r) ≤ ENNReal.ofReal ((7:ℝ)^d * K * (2*r)^S)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ) := WithLp.equiv 2 _
  have hl : LipschitzWith 1 e := PiLp.lipschitzWith_equiv 2 _
  have ha : AntilipschitzWith _ e := PiLp.antilipschitzWith_equiv 2 _
  have he : Continuous e.symm := by
    apply LipschitzWith.continuous (K := ((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal))
    intro x y
    simpa using ha (e.symm x) (e.symm y)
  let f (x : Fin d → ℝ) := e.symm (C.side⁻¹ • (x - C.origin))
  have hf : Measurable f := he.measurable.comp
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  let ν := (conditionalLaw μ C).map f
  change IsProbabilityMeasure ν ∧ _
  refine ⟨⟨?_⟩,?_,?_⟩
  · rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ]
    exact C.conditionalLaw_univ μ hpos hfin
  · have hae : ∀ᵐ x ∂conditionalLaw μ C, x ∈ C.carrier :=
      Measure.ae_smul_measure (ae_restrict_mem C.carrier_measurable) _
    apply (ae_map_iff hf.aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)).mpr
    filter_upwards [hae] with x hx
    have hdist := C.dist_le_side hx C.origin_mem
    have hnorm : ‖C.side⁻¹ • (x-C.origin)‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr C.pos),← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr C.pos.le)).trans_eq (inv_mul_cancel₀ C.pos.ne')
    have h := ha.le_mul_dist (f x) 0
    have hs : ‖f x‖ ≤ ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ) *
      ‖C.side⁻¹ • (x-C.origin)‖ := by
      have he0 : e 0 = 0 := rfl
      simpa [f,he0,edist_dist] using h
    exact (hs.trans (by simpa using mul_le_mul_of_nonneg_left hnorm (by positivity :
      0 ≤ ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)))).trans (le_max_right _ _)
  · intro r hr hru z
    change ν (closedBall z r) ≤ _
    rw [Measure.map_apply hf isClosed_closedBall.measurableSet]
    let w := C.origin + C.side • e z
    have hsub : f ⁻¹' closedBall z r ⊆ closedBall w (C.side*r) := by
      intro x hx
      have h := hl.dist_le_mul (f x) z
      have hd : dist (e (f x)) (e z) ≤ r := h.trans (by simpa using (mem_closedBall.mp hx))
      have heq : e (f x) = C.side⁻¹ • (x-C.origin) := e.apply_symm_apply _
      rw [heq,dist_eq_norm] at hd
      rw [mem_closedBall,dist_eq_norm]
      have hform : x-w = C.side • (C.side⁻¹ • (x-C.origin) - e z) := by
        dsimp [w]
        rw [smul_sub,smul_smul,mul_inv_cancel₀ C.pos.ne',one_smul]
        abel
      rw [hform,norm_smul,Real.norm_eq_abs,abs_of_pos C.pos]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hd) C.pos.le
    apply (measure_mono hsub).trans
    have hlow : C.side / 2^N ≤ C.side*r := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hr C.pos.le
    have hhigh : C.side*r ≤ C.side := mul_le_of_le_one_right C.pos.le hru
    have H := C.conditionalLaw_frostman_actual μ N hS hK hpos hfin hbudget w (C.side*r) hlow hhigh
    convert H using 4 <;> field_simp [C.pos.ne'] <;> ring



variable (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
  (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)

local notation "ν" => C.actualRegularClassLaw μ s depth M J ref
local notation "b" => C.actualMeshBranchBin μ s depth M ref

/-- Uniform interpolation error for every occupied prefix. The chosen
profile must be the physical mesh's interpolating line on each interval. -/
theorem actualClass_interpolated_prefix
    (h0 : depth 0 = N) (hJ : depth J = 0) (hJp : 0 < J)
    (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hstrict : ∀ j < J, depth (j+1) < depth j)
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l ≤ 1)
    (href : ref ∈ s) (m : ℕ → ℝ) (e : ℝ)
    (hline : ∀ i < J, ∀ t : ℕ, depth (i+1) ≤ t → t ≤ depth i →
       m t = regularMeshLine (depth (i+1):ℝ) (depth i:ℝ)
          (regularMeshProfile b J (i+1):ℝ)
          ((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)) (t:ℝ))
    (herror : ∀ i < J, (J:ℝ)+1+(d:ℝ)*((depth i:ℝ)-(depth (i+1):ℝ)) ≤ e)
    (p : List (Fin d → Bool)) (hp : p.length ≤ N)
    (hpos : ν (C.descend p).carrier ≠ 0) :
    (2:ℝ)^(-m p.length-e) ≤ (ν (C.descend p).carrier).toReal/(ν C.carrier).toReal ∧
    (ν (C.descend p).carrier).toReal/(ν C.carrier).toReal ≤ (2:ℝ)^(-m p.length+e) := by
  obtain ⟨l,hl,hlp⟩ := C.actualRegularClassLaw_nonzero_exists_leaf μ s depth M J ref p hp hpos
  have hm := Finset.mem_filter.mp hl
  obtain ⟨i,hi,hlo,hhi⟩ := regularMesh_bracket depth J p.length hJp hJ (by rw [h0]; exact hp) hstrict
  have h := C.actual_mesh_profile_intermediate_mass μ s depth M J ref l h0 hJ hdepth hw href hm.1 hm.2
     i p.length (by omega) (hstrict i hi) hlo hhi
  dsimp only at h
  rw [hlp, ← hline i hi _ hlo hhi] at h
  refine ⟨?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [herror i hi])).trans h.1
  · exact h.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [herror i hi]))

/-- The genuine class measure has positive mass on the root and on any
prefix containing a retained leaf. -/
theorem actualClass_prefix_pos
    (hw : ∀ l ∈ s, 0 < C.originalLeafWeight μ l)
    (l : GridLeaf d N) (hl : l ∈ C.actualRegularClassLeaves μ s depth M J ref)
    (p : List (Fin d → Bool)) (hp : p.length ≤ N) (hpre : l.val.take p.length = p) :
    0 < (ν (C.descend p).carrier).toReal := by
  rw [C.actualRegularClassLaw_intermediate_mass μ s depth M J ref p hp]
  have hmem : l ∈ (C.actualRegularClassLeaves μ s depth M J ref).filter (fun l => l.val.take p.length = p) := Finset.mem_filter.mpr ⟨hl,hpre⟩
  exact (hw l (Finset.mem_filter.mp hl).1).trans_le
    (Finset.single_le_sum (f := C.originalLeafWeight μ) (fun _ _ => ENNReal.toReal_nonneg) hmem)

/-- The actual normalized prefix inequalities, for the same selected
class, imply all anchor-to-descendant ratio bounds. Empty descendants
are paid by zero, not by a geometric model mass. -/
theorem actualClass_anchor_ratio_budget
    (h0 : depth 0 = N) (hJ : depth J = 0) (hJp : 0 < J)
    (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hstrict : ∀ j < J, depth (j+1) < depth j)
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l ≤ 1)
    (href : ref ∈ s) (m : ℕ → ℝ) (e : ℝ)
    (hline : ∀ i < J, ∀ t : ℕ, depth (i+1) ≤ t → t ≤ depth i →
       m t = regularMeshLine (depth (i+1):ℝ) (depth i:ℝ)
          (regularMeshProfile b J (i+1):ℝ)
          ((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)) (t:ℝ))
    (herror : ∀ i < J, (J:ℝ)+1+(d:ℝ)*((depth i:ℝ)-(depth (i+1):ℝ)) ≤ e)
    (p : List (Fin d → Bool)) (n : ℕ) (hpn : p.length+n ≤ N)
    (hpos : ν (C.descend p).carrier ≠ 0) :
    ∀ q : List (Fin d → Bool), q.length ≤ n →
      ν ((C.descend p).descend q).carrier ≤
        ENNReal.ofReal ((2:ℝ)^(2*e)*(2:ℝ)^(m p.length-m (p.length+q.length))) *
        ν (C.descend p).carrier := by
  letI : IsFiniteMeasure ν := by unfold actualRegularClassLaw; infer_instance
  have hG : 0 < (ν C.carrier).toReal := by
    have href' : ref ∈ C.actualRegularClassLeaves μ s depth M J ref := by
      simp [actualRegularClassLeaves,href]
    have h := C.actualClass_prefix_pos μ s depth M J ref
      (fun l hl => (show 0 < ((2:ℝ)^M)⁻¹ by positivity).trans_le (hw l hl).1)
      ref href' [] (by simp) (by simp)
    simpa [FrostmanCube.descend] using h
  have ha := (C.actualClass_interpolated_prefix μ s depth M J ref h0 hJ hJp hdepth hstrict hw href
      m e hline herror p (by omega) hpos).1
  intro q hq
  rw [← descend_append]
  by_cases hz : ν (C.descend (p++q)).carrier = 0
  · rw [hz]; exact zero_le _
  have hb := (C.actualClass_interpolated_prefix μ s depth M J ref h0 hJ hJp hdepth hstrict hw href
      m e hline herror (p++q) (by simp; omega) hz).2
  rw [List.length_append] at hb
  exact regularClass_common_mass_cancel (measure_ne_top _ _) (measure_ne_top _ _) hG ha hb

/-- The ratio budget for one fixed original anchor yields a projection-ready
law. Its finite scale includes every radius down to the finest grid,
with precisely the profile deficit and the uniform interpolation slack. -/
theorem actualClass_anchor_projection_ready
    (m : ℕ → ℝ) (e : ℝ) (p : List (Fin d → Bool)) (n : ℕ)
    {S Amin : ℝ} (hS : 0 ≤ S)
    (hmin : ∀ j, j ≤ n → Amin ≤ m (p.length+j)-S*((p.length+j:ℕ):ℝ))
    (hpos : ν (C.descend p).carrier ≠ 0)
    (hbudget : ∀ q : List (Fin d → Bool), q.length ≤ n →
      ν ((C.descend p).descend q).carrier ≤
        ENNReal.ofReal ((2:ℝ)^(2*e)*(2:ℝ)^(m p.length-m (p.length+q.length))) *
        ν (C.descend p).carrier) :
    let τ := actualNormalizedCoordinateLaw ν (C.descend p)
    IsProbabilityMeasure τ ∧
      (∀ᵐ x ∂τ, ‖x‖ ≤ max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)) ∧
      (∀ r : ℝ, ((2:ℝ)^n)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        τ (closedBall z r) ≤ ENNReal.ofReal (max 1 ((7:ℝ)^d*(2:ℝ)^(2*e)*
          (2:ℝ)^(m p.length-S*(p.length:ℝ)-Amin)*(2:ℝ)^S)*r^S)) := by
  letI : IsFiniteMeasure ν := by unfold actualRegularClassLaw; infer_instance
  let K := (2:ℝ)^(2*e)
  let D := K*(2:ℝ)^(m p.length-S*(p.length:ℝ)-Amin)
  have hD : 0 ≤ D := by dsimp [D,K]; positivity
  have hrat : ∀ q : List (Fin d → Bool), q.length ≤ n →
      ν ((C.descend p).descend q).carrier ≤ ENNReal.ofReal (D*((2:ℝ)^q.length)⁻¹^S) * ν (C.descend p).carrier := by
    intro q hq
    exact (hbudget q hq).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
      (conditional_profile_ratio_le m p.length n q.length (show 0 ≤ K by positivity) hq hmin)) _)
  obtain ⟨hν,hsupp,hF⟩ := (C.descend p).conditionalLaw_rescaled_euclidean_exact ν n hS hD hpos (measure_ne_top _ _) hrat
  refine ⟨hν,hsupp,?_⟩
  intro r hr hru z
  have hrp : 0 ≤ r := (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹).trans hr
  apply (hF r hr hru z).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hrp]
  calc
    _ = ((7:ℝ)^d*K*(2:ℝ)^(m p.length-S*(p.length:ℝ)-Amin)*(2:ℝ)^S)*r^S := by dsimp [D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hrp _)

/-- The full mesh-to-Frostman bridge: for an occupied actual anchor,
all intermediate scales, the true class normalizer, and the interpolation
loss are assembled without postulating any descendant mass budgets. -/
theorem actualClass_profile_projection_ready
    (h0 : depth 0 = N) (hJ : depth J = 0) (hJp : 0 < J)
    (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hstrict : ∀ j < J, depth (j+1) < depth j)
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l ≤ 1)
    (href : ref ∈ s) (m : ℕ → ℝ) (e : ℝ)
    (hline : ∀ i < J, ∀ t : ℕ, depth (i+1) ≤ t → t ≤ depth i →
       m t = regularMeshLine (depth (i+1):ℝ) (depth i:ℝ)
          (regularMeshProfile b J (i+1):ℝ)
          ((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)) (t:ℝ))
    (herror : ∀ i < J, (J:ℝ)+1+(d:ℝ)*((depth i:ℝ)-(depth (i+1):ℝ)) ≤ e)
    (p : List (Fin d → Bool)) (n : ℕ) (hpn : p.length+n ≤ N)
    (hpos : ν (C.descend p).carrier ≠ 0)
    {S Amin : ℝ} (hS : 0 ≤ S)
    (hmin : ∀ j, j ≤ n → Amin ≤ m (p.length+j)-S*((p.length+j:ℕ):ℝ)) :
    let τ := actualNormalizedCoordinateLaw ν (C.descend p)
    IsProbabilityMeasure τ ∧
      (∀ᵐ x ∂τ, ‖x‖ ≤ max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)) ∧
      (∀ r : ℝ, ((2:ℝ)^n)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        τ (closedBall z r) ≤ ENNReal.ofReal (max 1 ((7:ℝ)^d*(2:ℝ)^(2*e)*
          (2:ℝ)^(m p.length-S*(p.length:ℝ)-Amin)*(2:ℝ)^S)*r^S)) := by
  exact C.actualClass_anchor_projection_ready μ s depth M J ref m e p n hS hmin hpos
    (C.actualClass_anchor_ratio_budget μ s depth M J ref h0 hJ hJp hdepth hstrict hw href
      m e hline herror p n hpn hpos)

end
end FrostmanCube

noncomputable section
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Feed the actual normalized class Frostman law into the projection
Markov bound; only the prepared angular cap law remains analytic. -/
theorem actualClass_projection_Markov
    {S : ℝ} (hS : 0 ≤ S) (hd : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)):ℝ) ≤ 2*S) :
    let R := max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (τ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure τ]
      (hsupp : ∀ᵐ x ∂τ, ‖x‖ ≤ R)
      (n : ℕ) {K : ℝ} (hK : 1 ≤ K)
      (hsp : ∀ r : ℝ, ((2:ℝ)^n)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        τ (closedBall z r) ≤ ENNReal.ofReal (K*r^S))
      (σ : Measure Ω) [IsFiniteMeasure σ]
      (v : Ω → EuclideanSpace ℝ (Fin d)) (hv : Measurable v) (hu : ∀ ω, ‖v ω‖ = 1)
      (c : Ω → ℝ) (hc : Measurable c) {a w L rmin : ℝ}
      (ha : 0 < a) (hcn : ∀ ω, a ≤ |c ω|)
      (hw : 0 ≤ w) (hrmin : 0 ≤ rmin) (hL : 1 ≤ L) (hσ : σ univ ≤ 1)
      (hmin : rmin*(2:ℝ)^n ≤ 4)
      (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
        σ (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (L*r^S))
      (T : ℝ≥0∞),
      ENNReal.ofReal ((2/Real.pi)^2) * T *
        σ {ω | T < (τ.prod τ) {p | |c ω*(⟪v ω,p.1⟫_ℝ-⟪v ω,p.2⟫_ℝ)| ≤ w}} ≤
      ENNReal.ofReal (2/(2:ℝ)^n+2*w/a)*(σ univ+n*(C*ENNReal.ofReal (K*L))) := by
  let R := max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)
  have hR : 0 < R := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  obtain ⟨C,hC,h⟩ := projection_actual_normalized_Markov_bandwidth
    (V:=EuclideanSpace ℝ (Fin d)) (Ω:=Ω) R hR hS hd
  refine ⟨C,hC,?_⟩
  intro τ _ hsupp n K hK hsp σ _ v hv hu c hc a w L rmin ha hcn hw hrmin hL hσ hmin hcap T
  exact h σ τ hsupp v hv hu c hc ha hcn hw (by positivity) hrmin hK hL hσ hmin
    (fun z r hr hru => hsp r hr hru z) hcap n le_rfl T


/-- One fixed class and one occupied anchor give a specific original
conditional pushforward in the pair event; the angular measure is not
changed during the frequency cutoff and Markov argument. -/
theorem actualClass_anchor_Markov
    (C₀ : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {N : ℕ} (s : Finset (FrostmanCube.GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ)
    (ref : FrostmanCube.GridLeaf d N) (p : List (Fin d → Bool)) (n : ℕ)
    (m : ℕ → ℝ) (e : ℝ) {S Amin : ℝ} (hS : 0 ≤ S)
    (hd : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)):ℝ) ≤ 2*S)
    (hmin : ∀ j, j ≤ n → Amin ≤ m (p.length+j)-S*((p.length+j:ℕ):ℝ)) :
    let ν := C₀.actualRegularClassLaw μ s depth M J ref
    let τ := FrostmanCube.actualNormalizedCoordinateLaw ν (C₀.descend p)
    let K := max 1 ((7:ℝ)^d*(2:ℝ)^(2*e)*
          (2:ℝ)^(m p.length-S*(p.length:ℝ)-Amin)*(2:ℝ)^S)
    ν (C₀.descend p).carrier ≠ 0 →
    (∀ q : List (Fin d → Bool), q.length ≤ n →
      ν ((C₀.descend p).descend q).carrier ≤
        ENNReal.ofReal ((2:ℝ)^(2*e)*(2:ℝ)^(m p.length-m (p.length+q.length))) *
        ν (C₀.descend p).carrier) →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (σ : Measure Ω) [IsFiniteMeasure σ]
      (v : Ω → EuclideanSpace ℝ (Fin d)) (hv : Measurable v) (hu : ∀ ω, ‖v ω‖ = 1)
      (c : Ω → ℝ) (hc : Measurable c) {a w L rmin : ℝ}
      (ha : 0 < a) (hcn : ∀ ω, a ≤ |c ω|)
      (hw : 0 ≤ w) (hrmin : 0 ≤ rmin) (hL : 1 ≤ L) (hσ : σ univ ≤ 1)
      (hmin' : rmin*(2:ℝ)^n ≤ 4)
      (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
        σ (v ⁻¹' closedBall (v ω) r) ≤ ENNReal.ofReal (L*r^S))
      (T : ℝ≥0∞),
      ENNReal.ofReal ((2/Real.pi)^2) * T *
        σ {ω | T < (τ.prod τ) {p | |c ω*(⟪v ω,p.1⟫_ℝ-⟪v ω,p.2⟫_ℝ)| ≤ w}} ≤
      ENNReal.ofReal (2/(2:ℝ)^n+2*w/a)*(σ univ+n*(C*ENNReal.ofReal (K*L))) := by
  dsimp only
  intro hpos hbudget
  obtain ⟨hτ,hsupp,hF⟩ := C₀.actualClass_anchor_projection_ready μ s depth M J ref m e p n hS hmin hpos hbudget
  letI := hτ
  obtain ⟨C,hC,h⟩ := actualClass_projection_Markov (d:=d) (Ω:=Ω) hS hd
  refine ⟨C,hC,?_⟩
  intro σ _ v hv hu c hc a w L rmin ha hcn hw hrmin hL hσ hmin' hcap T
  exact h _ hsupp n (le_max_left _ _) hF σ v hv hu c hc ha hcn hw hrmin hL hσ hmin' hcap T

end
end Falconer
