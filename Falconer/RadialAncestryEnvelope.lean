import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

open scoped NNReal

/-! Original ancestry mass profile, distinct from regularized analytic class labels.
The minimum is over the actual finite depth indices. No regularity of the
original data beyond the stated monotonicity and child loss is assumed. -/
namespace Falconer
noncomputable section

/-- The one-sided affine cone issued from a measured ancestry depth. -/
def ancestryCone (d a b u : ℝ) : ℝ := b + d * max 0 (u-a)

/-- Lower envelope of the cones from an arbitrary nonempty finite depth set. -/
def ancestryEnvelope {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (d : ℝ) (a b : ι → ℝ) (u : ℝ) : ℝ :=
  I.inf' hI (fun j => ancestryCone d (a j) (b j) u)

theorem ancestryCone_mono (d a b : ℝ) (hd : 0 ≤ d) :
    Monotone (ancestryCone d a b) := by
  intro u v huv
  unfold ancestryCone
  gcongr

theorem ancestryCone_upper_increment (d a b u v : ℝ) (hd : 0 ≤ d)
    (huv : u ≤ v) :
    ancestryCone d a b v ≤ ancestryCone d a b u + d*(v-u) := by
  unfold ancestryCone
  have h : max 0 (v-a) ≤ max 0 (u-a) + (v-u) := by
    apply max_le
    · have := le_max_left (0:ℝ) (u-a)
      linarith
    · have := le_max_right (0:ℝ) (u-a)
      linarith
  have hh := mul_le_mul_of_nonneg_left h hd
  nlinarith

theorem ancestryEnvelope_le_cone {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ) (a b : ι → ℝ) (u : ℝ) {j : ι}
    (hj : j ∈ I) :
    ancestryEnvelope I hI d a b u ≤ ancestryCone d (a j) (b j) u := by
  exact Finset.inf'_le _ hj

theorem le_ancestryEnvelope {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ) (a b : ι → ℝ) (u c : ℝ)
    (hc : ∀ j ∈ I, c ≤ ancestryCone d (a j) (b j) u) :
    c ≤ ancestryEnvelope I hI d a b u := by
  exact Finset.le_inf' hI _ hc

theorem ancestryEnvelope_attained {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ) (a b : ι → ℝ) (u : ℝ) :
    ∃ j ∈ I, ancestryEnvelope I hI d a b u = ancestryCone d (a j) (b j) u := by
  exact Finset.exists_mem_eq_inf' hI _

theorem ancestryEnvelope_mono {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ) (a b : ι → ℝ) (hd : 0 ≤ d) :
    Monotone (ancestryEnvelope I hI d a b) := by
  intro u v huv
  apply le_ancestryEnvelope
  intro j hj
  exact (ancestryEnvelope_le_cone I hI d a b u hj).trans
    (ancestryCone_mono d (a j) (b j) hd huv)

theorem ancestryEnvelope_upper_increment {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ) (a b : ι → ℝ) (hd : 0 ≤ d)
    (u v : ℝ) (huv : u ≤ v) :
    ancestryEnvelope I hI d a b v ≤ ancestryEnvelope I hI d a b u + d*(v-u) := by
  obtain ⟨j,hj,heq⟩ := ancestryEnvelope_attained I hI d a b u
  exact (ancestryEnvelope_le_cone I hI d a b v hj).trans
    (by rw [heq]; exact ancestryCone_upper_increment d (a j) (b j) u v hd huv)

theorem ancestryEnvelope_abs_sub_le {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ) (a b : ι → ℝ) (hd : 0 ≤ d)
    (u v : ℝ) :
    |ancestryEnvelope I hI d a b u - ancestryEnvelope I hI d a b v| ≤ d*|u-v| := by
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (ancestryEnvelope_mono I hI d a b hd h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [ancestryEnvelope_upper_increment I hI d a b hd u v h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (ancestryEnvelope_mono I hI d a b hd h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [ancestryEnvelope_upper_increment I hI d a b hd v u h]

/-- At each sampled depth the envelope never exceeds the observed log mass,
and loses at most the pairwise original child estimate's error. -/
theorem ancestryEnvelope_sample {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d loss : ℝ) (a b : ι → ℝ) (_hd : 0 ≤ d) (hloss : 0 ≤ loss)
    (hmono : ∀ i ∈ I, ∀ j ∈ I, a i ≤ a j → b i ≤ b j)
    (hchild : ∀ i ∈ I, ∀ j ∈ I, a i ≤ a j → b j ≤ b i + d*(a j-a i) + loss)
    {k : ι} (hk : k ∈ I) :
    b k - loss ≤ ancestryEnvelope I hI d a b (a k) ∧
      ancestryEnvelope I hI d a b (a k) ≤ b k := by
  constructor
  · apply le_ancestryEnvelope
    intro i hi
    rcases le_total (a i) (a k) with h|h
    · unfold ancestryCone
      rw [max_eq_right (sub_nonneg.mpr h)]
      linarith [hchild i hi k hk h]
    · unfold ancestryCone
      rw [max_eq_left (sub_nonpos.mpr h)]
      linarith [hmono k hk i hi h]
  · simpa [ancestryCone] using ancestryEnvelope_le_cone I hI d a b (a k) hk

/-- Global Frostman lower bound extends without any additional child loss. -/
theorem ancestryEnvelope_frostman {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d s err : ℝ) (a b : ι → ℝ) (hs : 0 ≤ s) (hsd : s ≤ d)
    (hdata : ∀ i ∈ I, s*a i-err ≤ b i) (u : ℝ) :
    s*u-err ≤ ancestryEnvelope I hI d a b u := by
  apply le_ancestryEnvelope
  intro i hi
  unfold ancestryCone
  rcases le_total (a i) u with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have := mul_le_mul_of_nonneg_right hsd (sub_nonneg.mpr h)
    nlinarith [hdata i hi]
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero, add_zero]
    nlinarith [hdata i hi, mul_le_mul_of_nonneg_left h hs]

theorem ancestryEnvelope_root {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ) (a b : ι → ℝ) (hb : ∀ j ∈ I, 0 ≤ b j)
    {k : ι} (hk : k ∈ I) (ha0 : a k = 0) (hb0 : b k = 0) (hd : 0 ≤ d) :
    ancestryEnvelope I hI d a b 0 = 0 := by
  apply le_antisymm
  · simpa [ancestryCone,ha0,hb0] using ancestryEnvelope_le_cone I hI d a b 0 hk
  · apply le_ancestryEnvelope
    intro j hj
    unfold ancestryCone
    exact add_nonneg (hb j hj) (mul_nonneg hd (le_max_left _ _))

/-- The manuscript's finite envelope with the actual normalized depths j/N. -/
def dyadicAncestryEnvelope (N : ℕ) (d : ℝ) (b : ℕ → ℝ) : ℝ → ℝ :=
  ancestryEnvelope (Finset.range (N+1)) ⟨0, by simp⟩ d (fun j => (j:ℝ)/N) b

theorem dyadicAncestryEnvelope_sample (N : ℕ) (d loss : ℝ) (b : ℕ → ℝ)
    (hN : 0 < N) (hd : 0 ≤ d) (hloss : 0 ≤ loss)
    (hmono : ∀ i ≤ N, ∀ j ≤ N, i ≤ j → b i ≤ b j)
    (hchild : ∀ i ≤ N, ∀ j ≤ N, i ≤ j → b j ≤ b i+d*((j:ℝ)/N-(i:ℝ)/N)+loss)
    (k : ℕ) (hk : k ≤ N) :
    b k - loss ≤ dyadicAncestryEnvelope N d b ((k:ℝ)/N) ∧
      dyadicAncestryEnvelope N d b ((k:ℝ)/N) ≤ b k := by
  unfold dyadicAncestryEnvelope
  apply ancestryEnvelope_sample _ _ d loss _ _ hd hloss
  · intro i hi j hj hij
    apply hmono i (Finset.mem_range_succ_iff.mp hi) j (Finset.mem_range_succ_iff.mp hj)
    exact_mod_cast (div_le_div_iff_of_pos_right (by exact_mod_cast hN : (0:ℝ)<N)).mp hij
  · intro i hi j hj hij
    apply hchild i (Finset.mem_range_succ_iff.mp hi) j (Finset.mem_range_succ_iff.mp hj)
    exact_mod_cast (div_le_div_iff_of_pos_right (by exact_mod_cast hN : (0:ℝ)<N)).mp hij
  · exact Finset.mem_range_succ_iff.mpr hk

/-- Logarithm of original positive mass, with R>1. -/
def ancestryLogMass (R ρ : ℝ) : ℝ := -Real.log ρ / Real.log R

theorem ancestryLogMass_nonneg (R ρ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ ancestryLogMass R ρ := by
  unfold ancestryLogMass
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1)) (Real.log_pos hR).le

theorem ancestryLogMass_one (R : ℝ) : ancestryLogMass R 1 = 0 := by
  simp [ancestryLogMass]

theorem ancestryLogMass_antitone (R a b : ℝ) (hR : 1 < R)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ancestryLogMass R b ≤ ancestryLogMass R a := by
  unfold ancestryLogMass
  exact div_le_div_of_nonneg_right (neg_le_neg ((Real.log_le_log_iff ha hb).2 hab)) (Real.log_pos hR).le

theorem ancestryLogMass_child (R a b dgap loss : ℝ) (hR : 1 < R)
    (ha : 0 < a) (hb : 0 < b) (h : R ^ (-(dgap+loss)) * a ≤ b) :
    ancestryLogMass R b ≤ ancestryLogMass R a + dgap + loss := by
  have hR0 : 0 < R := by linarith
  have hp : 0 < R ^ (-(dgap+loss)) := Real.rpow_pos_of_pos hR0 _
  have hlog := (Real.log_le_log_iff (mul_pos hp ha) hb).2 h
  rw [Real.log_mul hp.ne' ha.ne', Real.log_rpow hR0] at hlog
  unfold ancestryLogMass
  rw [div_le_iff₀ (Real.log_pos hR), add_mul, add_mul, div_mul_cancel₀ _ (Real.log_pos hR).ne']
  linarith

theorem ancestryLogMass_inverse (R ρ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) :
    R ^ (-ancestryLogMass R ρ) = ρ := by
  have hR0 : 0 < R := by linarith
  rw [Real.rpow_def_of_pos hR0, ancestryLogMass]
  have hc : Real.log R * -(-Real.log ρ / Real.log R) = Real.log ρ := by
    field_simp [(Real.log_pos hR).ne']
  rw [hc, Real.exp_log hρ]

/-- Reconvert an approximate original log mass to both physical power bounds. -/
theorem ancestryLogMass_power_bounds (R ρ m e : ℝ) (hR : 1<R) (hρ : 0<ρ)
    (hclose : |ancestryLogMass R ρ-m| ≤ e) :
    R ^ (-m-e) ≤ ρ ∧ ρ ≤ R ^ (-m+e) := by
  rw [abs_le] at hclose
  rw [← ancestryLogMass_inverse R ρ hR hρ]
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le hR.le <;> linarith [hclose.1,hclose.2]

/-- Two measured profiles having close values at adjacent mesh samples remain
close between those depths if one has the original child-loss bound.
This explicitly uses both monotonicity and the actual mesh width. -/
theorem ancestry_bracket_compare (r p : ℝ → ℝ) (d loss e gap l u v : ℝ)
    (hd : 0 ≤ d) (hl : l ≤ u) (hu : u ≤ v) (hgap : v-l ≤ gap)
    (hr : Monotone r) (hp : Monotone p)
    (hchild : r v ≤ r l+d*(v-l)+loss)
    (hlclose : |p l-r l| ≤ e) (hvclose : |p v-r v| ≤ e) :
    |p u-r u| ≤ e+d*gap+loss := by
  rw [abs_le] at hlclose hvclose ⊢
  have hdgap := mul_le_mul_of_nonneg_left hgap hd
  constructor <;> linarith [hr hl, hr hu, hp hl, hp hu]


/-- Any class member between mesh samples obeys the representative envelope
within one bin error, a child loss, and a mesh-width loss. This does not
replace or remove original class points of small witness density. -/
theorem ancestryEnvelope_class_at_bracket {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d loss e gap : ℝ) (a b c : ι → ℝ)
    (hd : 0 ≤ d) (hloss : 0 ≤ loss)
    (hmono : ∀ i ∈ I, ∀ j ∈ I, a i ≤ a j → b i ≤ b j)
    (hcmono : ∀ i ∈ I, ∀ j ∈ I, a i ≤ a j → c i ≤ c j)
    (hchild : ∀ i ∈ I, ∀ j ∈ I, a i ≤ a j → b j ≤ b i+d*(a j-a i)+loss)
    {l k v : ι} (hl : l ∈ I) (hk : k ∈ I) (hv : v ∈ I)
    (hlk : a l ≤ a k) (hkv : a k ≤ a v) (hgap : a v-a l ≤ gap)
    (hlclose : |c l-b l| ≤ e) (hvclose : |c v-b v| ≤ e) :
    |c k - ancestryEnvelope I hI d a b (a k)| ≤ e+d*gap+2*loss := by
  obtain ⟨hlo,hhi⟩ := ancestryEnvelope_sample I hI d loss a b hd hloss hmono hchild hk
  rw [abs_le] at hlclose hvclose ⊢
  have hchildlv := hchild l hl v hv (hlk.trans hkv)
  have hbgap := mul_le_mul_of_nonneg_left hgap hd
  constructor <;> linarith [hmono l hl k hk hlk, hmono k hk v hv hkv,
    hcmono l hl k hk hlk, hcmono k hk v hv hkv]

/-- Exact real Lipschitz constant, also allowing dimension d=0. -/
theorem ancestryEnvelope_lipschitz {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (d : ℝ≥0) (a b : ι → ℝ) :
    LipschitzWith d (ancestryEnvelope I hI d a b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa [Real.dist_eq] using ancestryEnvelope_abs_sub_le I hI d a b d.coe_nonneg u v


theorem ancestryLogMass_frostman (R ρ s u err : ℝ) (hR : 1<R) (hρ : 0<ρ)
    (h : ρ ≤ R ^ (err-s*u)) :
    s*u-err ≤ ancestryLogMass R ρ := by
  have hR0 : 0<R := by linarith
  have hp := Real.rpow_pos_of_pos hR0 (err-s*u)
  have hlog := (Real.log_le_log_iff hρ hp).2 h
  rw [Real.log_rpow hR0] at hlog
  rw [ancestryLogMass, le_div_iff₀ (Real.log_pos hR)]
  linarith

/-- Actual original mass data give a normalized envelope and the sample and
global Frostman bounds, without requiring class-level normalized mass. -/
theorem originalMassAncestryEnvelope {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (R d s err loss : ℝ) (a mass : ι → ℝ)
    (hR : 1<R) (hd : 0≤d) (hs : 0≤s) (hsd : s≤d) (hloss : 0≤loss)
    (hpos : ∀ j ∈ I, 0<mass j) (hprob : ∀ j ∈ I, mass j≤1)
    (hmono : ∀ i ∈ I, ∀ j ∈ I, a i≤a j → mass j≤mass i)
    (hchild : ∀ i ∈ I, ∀ j ∈ I, a i≤a j →
      R^(-(d*(a j-a i)+loss))*mass i ≤ mass j)
    (hF : ∀ i ∈ I, mass i ≤ R^(err-s*a i))
    (root : ι) (hr : root ∈ I) (ha : a root=0) (hm : mass root=1) :
    let m := ancestryEnvelope I hI d a (fun j => ancestryLogMass R (mass j))
    m 0=0 ∧ Monotone m ∧
      (∀ u v, |m u-m v| ≤ d*|u-v|) ∧
      (∀ u, s*u-err ≤ m u) ∧
      (∀ k ∈ I, ancestryLogMass R (mass k)-loss ≤ m (a k) ∧
        m (a k) ≤ ancestryLogMass R (mass k)) := by
  dsimp
  refine ⟨?_, ancestryEnvelope_mono I hI d _ _ hd,
    ancestryEnvelope_abs_sub_le I hI d _ _ hd,
    ?_, ?_⟩
  · apply ancestryEnvelope_root I hI d _ _
      (fun j hj => ancestryLogMass_nonneg R _ hR (hpos j hj) (hprob j hj)) hr ha
    · simp [hm,ancestryLogMass]
    · exact hd
  · intro u
    exact ancestryEnvelope_frostman I hI d s err _ _ hs hsd
      (fun i hi => ancestryLogMass_frostman R _ s (a i) err hR (hpos i hi) (hF i hi)) u
  · intro k hk
    exact ancestryEnvelope_sample I hI d loss _ _ hd hloss
      (fun i hi j hj hij => ancestryLogMass_antitone R _ _ hR
        (hpos j hj) (hpos i hi) (hmono i hi j hj hij))
      (fun i hi j hj hij => ancestryLogMass_child R _ _ _ loss hR
        (hpos i hi) (hpos j hj) (hchild i hi j hj hij)) hk

end
end Falconer
