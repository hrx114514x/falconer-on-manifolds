import Mathlib
import Falconer.ShellScales

/-! Scalar budgets for the actual cap/rejected-cell decomposition of §4.
Write Z=R^σ, X=2^(v-p), Y=2^(p-a), L=2^Llength. The cap may be
capped; no assumption that it is the small branch is needed. -/
namespace Falconer
noncomputable section

def rejectionCapRadius (Z Y c : ℝ) : ℝ := min c (Z^10/Y)
def rejectionSymbolBudget (Z L : ℝ) : ℝ := Z * max 1 (L/Z^50)

theorem rejectionCapRadius_pos {Z Y c : ℝ} (hZ : 0 < Z)
    (hY : 0 < Y) (hc : 0 < c) : 0 < rejectionCapRadius Z Y c :=
  lt_min hc (by positivity)

theorem rejectionCapRadius_mul_le {Z Y c : ℝ} (hY : 0 < Y) :
    Y * rejectionCapRadius Z Y c ≤ Z^10 := by
  calc
    _ ≤ Y * (Z^10/Y) := mul_le_mul_of_nonneg_left (min_le_right _ _) hY.le
    _ = _ := by field_simp

theorem rejectionCapRadius_inverse_bound {Z Y X c : ℝ}
    (hZ : 1 ≤ Z) (hY : 0 < Y) (hc : 0 < c)
    (hXY : Y ≤ X*Z^2) :
    (rejectionCapRadius Z Y c)⁻¹ ≤ c⁻¹ + X/Z^8 := by
  have hZp : 0 < Z := by linarith
  have hX : 0 < X := by
    by_contra! h
    exact (not_lt_of_ge (hXY.trans (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg Z)))) hY
  unfold rejectionCapRadius
  by_cases h : c ≤ Z^10/Y
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right (le_of_not_ge h),inv_div]
    have hh : Y/Z^10 ≤ X/Z^8 := by
      apply (div_le_iff₀ (by positivity : 0 < Z^10)).mpr
      calc
        _ ≤ X*Z^2 := hXY
        _ = (X/Z^8)*Z^10 := by field_simp <;> ring
    exact hh.trans (le_add_of_nonneg_left (by positivity))

theorem rejectionSymbolBudget_bound {Z X L : ℝ}
    (hZ : 1 ≤ Z) (hL : 0 ≤ L) (hXL : L ≤ X*Z^2) :
    rejectionSymbolBudget Z L ≤ Z+X/Z^47 := by
  have hZp : 0 < Z := by linarith
  have hh : max 1 (L/Z^50) ≤ 1+L/Z^50 :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
  unfold rejectionSymbolBudget
  calc
    _ ≤ Z*(1+L/Z^50) := mul_le_mul_of_nonneg_left hh hZp.le
    _ ≤ Z*(1+X*Z^2/Z^50) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hXL (by positivity)) _) hZp.le
    _ = _ := by field_simp <;> ring

/-- Drift relative to τ = Z^30/P, with P=2^p, A=2^a. This is
uniform in the capped and uncapped choices of the cap. -/
theorem rejectionDrift_relative_bound {Z P A c : ℝ}
    (hZ : 1 ≤ Z) (hP : 0 < P) (hA : 0 < A) :
    (P⁻¹ + A⁻¹*rejectionCapRadius Z (P/A) c)/(Z^30/P) ≤
      1/Z^30 + 1/Z^20 := by
  have hZp : 0 < Z := by linarith
  have hh := rejectionCapRadius_mul_le (Z := Z) (c := c) (div_pos hP hA)
  apply (div_le_iff₀ (by positivity : 0 < Z^30/P)).mpr
  have hleft : P⁻¹ + A⁻¹*rejectionCapRadius Z (P/A) c ≤ (1+Z^10)/P := by
    apply (le_div_iff₀ hP).mpr
    convert add_le_add_left hh 1 using 1 <;> field_simp <;> ring
  refine hleft.trans_eq ?_
  field_simp <;> ring

/-- The relative large derivative cost has the precise §4 scale. -/
theorem rejectionPhaseDerivative_ratio {Z X Y : ℝ}
    (hZ : 1 ≤ Z) (hXY : Y ≤ X*Z^2) :
    Y/Z^30 ≤ X/Z^28 := by
  have hZp : 0 < Z := by linarith
  apply (div_le_iff₀ (by positivity : 0 < Z^30)).mpr
  exact hXY.trans_eq (by field_simp <;> ring)

/-- Vτ=X Z^30≥Z^40. -/
theorem rejectionRadial_denominator {Z X : ℝ} (hZ : 1 ≤ Z)
    (hX : Z^10 ≤ X) : Z^40 ≤ X*Z^30 := by
  calc
    _ = Z^10*Z^30 := by rw [← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right hX (by positivity)

/-- After accounting for the cap, symbol and variable-phase derivative
costs, their combined ratio is at most a fixed constant times Z⁻²⁶.
Use deliberately loose termwise bounds to make the capped case uniform. -/
theorem rejectionCombined_contraction {Z X Y L c : ℝ}
    (hZ : 1 ≤ Z) (hX : Z^10 ≤ X) (hY : 0 < Y)
    (hc : 0 < c) (hL : 0 ≤ L)
    (hXY : Y ≤ X*Z^2) (hXL : L ≤ X*Z^2) :
    (1+rejectionSymbolBudget Z L+(rejectionCapRadius Z Y c)⁻¹+Y/Z^30)/(X*Z^30)
      ≤ (c⁻¹+5)/Z^26 := by
  have hZp : 0 < Z := by linarith
  have hX1 : 1 ≤ X := (one_le_pow₀ hZ).trans hX
  have hXp : 0 < X := by linarith
  have hz4 : 1 ≤ Z^4 := one_le_pow₀ hZ
  have hbase : 1 ≤ X*Z^4 := one_le_mul_of_one_le_of_one_le hX1 hz4
  have hZle : Z ≤ X*Z^4 := by
    calc
      _ ≤ Z^4 := by simpa using pow_le_pow_right₀ hZ (show 1 ≤ 4 by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hX1
  have hsmall (k : ℕ) : X/Z^k ≤ X*Z^4 := by
    calc
      _ ≤ X := div_le_self (by positivity) (one_le_pow₀ hZ)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hz4
  have hc0 : 0 ≤ c⁻¹ := by positivity
  have hcB : c⁻¹ ≤ c⁻¹*(X*Z^4) := le_mul_of_one_le_right hc0 hbase
  apply (div_le_iff₀ (by positivity : 0 < X*Z^30)).mpr
  calc
    _ ≤ 1+(Z+X/Z^47)+(c⁻¹+X/Z^8)+X/Z^28 :=
      add_le_add (add_le_add (add_le_add_left (rejectionSymbolBudget_bound hZ hL hXL) _)
        (rejectionCapRadius_inverse_bound hZ hY hc hXY)) (rejectionPhaseDerivative_ratio hZ hXY)
    _ ≤ (c⁻¹+5)*(X*Z^4) := by
      have h := add_le_add (add_le_add (add_le_add hbase (add_le_add hZle (hsmall 47)))
        (add_le_add hcB (hsmall 8))) (hsmall 28)
      refine h.trans_eq ?_
      ring
    _ = _ := by field_simp <;> ring

/-- Direct substitution of the manuscript's dyadic scale conventions:
s=σN, w=v−p and y=p−a, with the capped radius exactly as in §4. -/
theorem rejectionCombined_dyadic {s w y l c : ℝ}
    (hs : 0 ≤ s) (hw : 10*s ≤ w) (hy : y ≤ w+2*s)
    (hl : l ≤ w+2*s) (hc : 0 < c) :
    (1+rejectionSymbolBudget ((2:ℝ)^s) ((2:ℝ)^l)+
      (rejectionCapRadius ((2:ℝ)^s) ((2:ℝ)^y) c)⁻¹+
      (2:ℝ)^y/((2:ℝ)^s)^30)/(((2:ℝ)^w)*((2:ℝ)^s)^30)
      ≤ (c⁻¹+5)*(2:ℝ)^(-26*s) := by
  have hb : (0:ℝ) ≤ 2 := by norm_num
  have hp : (0:ℝ) < 2 := by norm_num
  have hZ : 1 ≤ (2:ℝ)^s := Real.one_le_rpow (by norm_num) hs
  have hx : ((2:ℝ)^s)^10 ≤ (2:ℝ)^w := by
    rw [← Real.rpow_mul_natCast hb]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hxy : (2:ℝ)^y ≤ (2:ℝ)^w*((2:ℝ)^s)^2 := by
    rw [← Real.rpow_mul_natCast hb,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hxl : (2:ℝ)^l ≤ (2:ℝ)^w*((2:ℝ)^s)^2 := by
    rw [← Real.rpow_mul_natCast hb,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  refine (rejectionCombined_contraction hZ hx (by positivity) hc
    (by positivity) hxy hxl).trans_eq ?_
  rw [← Real.rpow_mul_natCast hb,div_eq_mul_inv,← Real.rpow_neg hb]
  congr 2
  push_cast
  ring

/-- A fixed multiplicative constant in the IBP gain is kept explicitly.
Any polynomial count or model mass losses are absorbed by increasing
the number of integrations by parts. -/
theorem rejectionCombined_power_gain {R σ q C K T : ℝ}
    (hR : 1 ≤ R) (hq : 0 ≤ q) (hC : 0 < C)
    (hcontract : q ≤ C*R^(-26*σ)) (J : ℕ)
    (hbudget : K+T ≤ (26*σ)*(J:ℝ)) :
    q^J*R^K ≤ C^J*R^(-T) := by
  have hqC : q/C ≤ R^(-(26*σ)) := by
    apply (div_le_iff₀ hC).mpr
    convert hcontract using 1 <;> ring
  have H := shell_remainder_absorbs_polynomial hR (div_nonneg hq hC.le)
    hqC J hbudget
  calc
    _ = C^J*((q/C)^J*R^K) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

/-- An explicit large-scale condition guaranteeing at most half-threshold
drift, including the capped aperture branch. -/
theorem rejectionDrift_half_threshold {Z P A c C : ℝ}
    (hZ : 1 ≤ Z) (hP : 0 < P) (hA : 0 < A) (hC : 0 ≤ C)
    (hlarge : 4*C ≤ Z^20) :
    C*(P⁻¹+A⁻¹*rejectionCapRadius Z (P/A) c) ≤ (Z^30/P)/2 := by
  have hZp : 0 < Z := by linarith
  have hp20 : 0 < Z^20 := by positivity
  have hp30 : 0 < Z^30 := by positivity
  have hle : 1/Z^30 ≤ 1/Z^20 := one_div_le_one_div_of_le hp20
    (pow_le_pow_right₀ hZ (by omega))
  have H : C*((P⁻¹+A⁻¹*rejectionCapRadius Z (P/A) c)/(Z^30/P)) ≤ 1/2 := by
    calc
      _ ≤ C*(1/Z^30+1/Z^20) := mul_le_mul_of_nonneg_left
        (rejectionDrift_relative_bound hZ hP hA) hC
      _ ≤ C*(1/Z^20+1/Z^20) := mul_le_mul_of_nonneg_left
        (add_le_add_right hle _) hC
      _ = (2*C)/(Z^20) := by ring
      _ ≤ _ := (div_le_iff₀ hp20).mpr (by linarith)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hh := (div_le_iff₀ (by positivity : 0 < Z^30/P)).mp
    (show (C*(P⁻¹+A⁻¹*rejectionCapRadius Z (P/A) c))/(Z^30/P) ≤ 1/2 by
      simpa only [mul_div_assoc] using H)
  linarith

/-- Once a center test fails strictly, bounded drift retains its sign
on the enlarged slice. This does not require an upper bound on the
normalized slope; useful for the positive reciprocal jet lemma. -/
theorem rejection_signed_slope_lb {center actual τ drift : ℝ}
    (hcenter : τ < |center|) (hτ : 0 < τ)
    (hdrift : |actual-center| ≤ drift) (hhalf : drift ≤ τ/2) :
    τ/2 < (if 0 ≤ center then actual else -actual) := by
  have H := abs_le.mp hdrift
  split_ifs with h
  · rw [abs_of_nonneg h] at hcenter
    linarith
  · rw [abs_of_neg (lt_of_not_ge h)] at hcenter
    linarith

/-- A finite family of rejected labels may carry different transverse
mass and box-volume constants. The count/mass loss is paid only
here, once, after the individual IBP estimates. This does not affect
the retained graph's cap-independent Schur bound. -/
theorem rejection_label_sum_power_gain {ι : Type*} (S : Finset ι)
    (I : ι → ℂ) (loss : ι → ℝ)
    {R σ q C K T : ℝ} (hR : 1 ≤ R) (hq : 0 ≤ q) (hC : 0 < C)
    (hcontract : q ≤ C*R^(-26*σ)) (J : ℕ)
    (hbudget : K+T ≤ (26*σ)*(J:ℝ))
    (hI : ∀ i ∈ S, ‖I i‖ ≤ loss i*q^J)
    (hcount : ∑ i ∈ S, loss i ≤ R^K) :
    ‖∑ i ∈ S, I i‖ ≤ C^J*R^(-T) := by
  calc
    _ ≤ ∑ i ∈ S, ‖I i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, loss i*q^J := Finset.sum_le_sum hI
    _ = (∑ i ∈ S, loss i)*q^J := (Finset.sum_mul _ _ _).symm
    _ ≤ R^K*q^J := mul_le_mul_of_nonneg_right hcount (pow_nonneg hq _)
    _ = q^J*R^K := mul_comm ..
    _ ≤ _ := rejectionCombined_power_gain hR hq hC hcontract J hbudget

/-- The common W budget includes each positive-order slope cost and the
symbol and aperture scales. For the radial branch one can simply use
W≥1 in this same ratio, paying no angular loss separately. -/
theorem rejectionJointCost_dominates {Z X Y L c : ℝ}
    (hZ : 1 ≤ Z) (hY : 0 < Y) (hc : 0 < c) (hL : 0 ≤ L) :
    let W := 1+rejectionSymbolBudget Z L+(rejectionCapRadius Z Y c)⁻¹+Y/Z^30
    1 ≤ W ∧ rejectionSymbolBudget Z L ≤ W ∧
    (rejectionCapRadius Z Y c)⁻¹ ≤ W ∧ Y/Z^30 ≤ W := by
  dsimp only
  have hZp : 0 < Z := by linarith
  have hW : 0 ≤ rejectionSymbolBudget Z L := by
    unfold rejectionSymbolBudget
    exact mul_nonneg hZp.le ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _))
  have hcap : 0 ≤ (rejectionCapRadius Z Y c)⁻¹ :=
    inv_nonneg.mpr (rejectionCapRadius_pos hZp hY hc).le
  have hder : 0 ≤ Y/Z^30 := by positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- A common normalized angular and half-threshold radial gain;
the factor two on the radial branch is the loss from the slope
floor τ/2. Both are controlled by the same constant. -/
theorem rejectionCommon_branch_ratio {Z X Y L c : ℝ}
    (hZ : 1 ≤ Z) (hX : Z^10 ≤ X) (hY : 0 < Y)
    (hc : 0 < c) (hL : 0 ≤ L)
    (hXY : Y ≤ X*Z^2) (hXL : L ≤ X*Z^2) :
    let W := 1+rejectionSymbolBudget Z L+(rejectionCapRadius Z Y c)⁻¹+Y/Z^30
    W/(X*Z^30) ≤ (c⁻¹+7)/Z^26 ∧
      2/(X*Z^30) ≤ (c⁻¹+7)/Z^26 := by
  dsimp only
  have hZp : 0 < Z := by linarith
  have hZ26 : 0 < Z^26 := by positivity
  have hp : 0 < X*Z^30 := lt_of_lt_of_le
    (by positivity : 0 < Z^40) (rejectionRadial_denominator hZ hX)
  constructor
  · refine (rejectionCombined_contraction hZ hX hY hc hL hXY hXL).trans ?_
    exact div_le_div_of_nonneg_right (by linarith : c⁻¹+5 ≤ c⁻¹+7) hZ26.le
  · have hden : Z^26 ≤ X*Z^30 :=
      (pow_le_pow_right₀ hZ (by omega : 26 ≤ 40)).trans
        (rejectionRadial_denominator hZ hX)
    calc
      _ ≤ 2/Z^26 := div_le_div_of_nonneg_left (by norm_num) hZ26 hden
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [inv_pos.mpr hc]) hZ26.le

/-- Independent choice of radial or either angular rejecting branch at
each label is permitted. Its scalar IBP factor need only obey the
common bound; losses are summed after the disjoint routing. -/
theorem rejection_selected_labels_power_gain {ι : Type*} (S : Finset ι)
    (I : ι → ℂ) (loss q : ι → ℝ)
    {R σ C K T : ℝ} (hR : 1 ≤ R) (hC : 0 < C) (J : ℕ)
    (hbudget : K+T ≤ (26*σ)*(J:ℝ))
    (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ C*R^(-26*σ))
    (hL : ∀ i ∈ S, 0 ≤ loss i)
    (hI : ∀ i ∈ S, ‖I i‖ ≤ loss i*(q i)^J)
    (hcount : ∑ i ∈ S, loss i ≤ R^K) :
    ‖∑ i ∈ S, I i‖ ≤ C^J*R^(-T) := by
  apply rejection_label_sum_power_gain S I loss hR (q := C*R^(-26*σ))
    (by positivity) hC le_rfl J hbudget _ hcount
  intro i hi
  exact (hI i hi).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hq i hi).1 (hq i hi).2 _) (hL i hi))

end
end Falconer
