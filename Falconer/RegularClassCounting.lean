import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Counting and trimming regular classes, and mesh interpolation with
the original weights retained. -/
open scoped BigOperators
namespace Falconer
noncomputable section

/-- All lists of bin labels with a fixed number and range of entries. -/
def meshLabelUniverse (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => ((Finset.range B).product (meshLabelUniverse B n)).image
      (fun p => p.1 :: p.2)

theorem meshLabelUniverse_card_le (B n : ℕ) :
    (meshLabelUniverse B n).card ≤ B^n := by
  induction n with
  | zero => simp [meshLabelUniverse]
  | succ n ih =>
    rw [meshLabelUniverse, pow_succ]
    exact Finset.card_image_le.trans (by
      change ((Finset.range B) ×ˢ (meshLabelUniverse B n)).card ≤ _
      rw [Finset.card_product,Finset.card_range,mul_comm B]
      exact Nat.mul_le_mul_right B ih)

theorem meshLabelUniverse_mem (B : ℕ) (l : List ℕ)
    (h : ∀ b ∈ l, b < B) : l ∈ meshLabelUniverse B l.length := by
  induction l with
  | nil => simp [meshLabelUniverse]
  | cons a l ih =>
    apply Finset.mem_image.mpr
    refine ⟨(a,l), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (h a (by simp)),
      ih (fun b hb => h b (by simp [hb]))⟩,rfl⟩

theorem regular_label_image_card {X : Type*} (s : Finset X)
    (label : X → List ℕ) (B n : ℕ)
    (hlen : ∀ x ∈ s, (label x).length = n)
    (hbin : ∀ x ∈ s, ∀ b ∈ label x, b < B) :
    (s.image label).card ≤ B^n := by
  apply (Finset.card_le_card ?_).trans (meshLabelUniverse_card_le B n)
  intro l hl
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
  have h := meshLabelUniverse_mem B (label x) (hbin x hx)
  rwa [hlen x hx] at h

/-- Uniform finite-bin label count; for a mesh with J branching bins
and one original weight bin, the exponent is J+1. -/
theorem regular_label_polynomial_card {X : Type*} (s : Finset X)
    (label : X → List ℕ) (N J d : ℕ)
    (hlen : ∀ x ∈ s, (label x).length = J+1)
    (hbin : ∀ x ∈ s, ∀ b ∈ label x, b ≤ (d+2)*N) :
    (s.image label).card ≤ ((d+2)*N+1)^(J+1) :=
  regular_label_image_card s label _ _ hlen (fun x hx b hb => Nat.lt_succ_of_le (hbin x hx b hb))

/-- A finite collection of weights below a threshold costs at most
the original cardinality times the threshold. -/
theorem finite_light_weight_sum {X : Type*} (s : Finset X) (w : X → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ x ∈ s.filter (fun x => w x < ε), w x ≤ s.card * ε := by
  classical
  calc
    _ ≤ ∑ _x ∈ s.filter (fun x => w x < ε), ε :=
      Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
    _ = ((s.filter (fun x => w x < ε)).card : ℝ)*ε := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le s _) hε

/-- With R^d possible terminal dyadic cells, trimming weights below
R^(-d-2) deletes at most R^-2 of original mass. -/
theorem regular_light_leaf_loss {X : Type*} (s : Finset X) (w : X → ℝ)
    {R d : ℝ} (hR : 0 < R) (hcard : (s.card : ℝ) ≤ R^d) :
    ∑ x ∈ s.filter (fun x => w x < R^(-d-2)), w x ≤ R^(-2:ℝ) := by
  classical
  calc
    _ ≤ s.card * R^(-d-2) := finite_light_weight_sum s w _ (by positivity)
    _ ≤ R^d*R^(-d-2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring

/-- Original class weights, not normalized class probabilities, are
trimmed after label construction. -/
theorem regular_light_class_loss {X : Type*} (s : Finset X)
    (label : X → List ℕ) (W : List ℕ → ℝ) (B J : ℕ) {R lam : ℝ} (hR : 0 < R)
    (hlen : ∀ x ∈ s, (label x).length = J+1)
    (hbin : ∀ x ∈ s, ∀ b ∈ label x, b < B) :
    ∑ l ∈ (s.image label).filter (fun l => W l < R^(-lam)), W l ≤
      (B:ℝ)^(J+1)*R^(-lam) := by
  classical
  apply (finite_light_weight_sum (s.image label) W _ (by positivity)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast regular_label_image_card s label B (J+1) hlen hbin

/-- The class weight uses the unnormalized sum of original leaf
weights. Summing a selected family of classes is literally the mass
of the leaves with those labels. -/
def originalRegularClassWeight {X A : Type*} [DecidableEq A]
    (s : Finset X) (label : X → A) (w : X → ℝ) (a : A) : ℝ :=
  ∑ x ∈ s.filter (fun x => label x = a), w x

theorem regular_class_mass_fiberwise {X A : Type*} [DecidableEq A]
    (s : Finset X) (label : X → A) (w : X → ℝ) (T : Finset A) :
    ∑ a ∈ T, originalRegularClassWeight s label w a =
      ∑ x ∈ s.filter (fun x => label x ∈ T), w x := by
  exact Finset.sum_fiberwise_eq_sum_filter s T label w

theorem regular_class_mass_partition {X A : Type*} [DecidableEq A]
    (s : Finset X) (label : X → A) (w : X → ℝ) :
    ∑ a ∈ s.image label, originalRegularClassWeight s label w a =
      ∑ x ∈ s, w x := by
  rw [regular_class_mass_fiberwise]
  have h : s.filter (fun x => label x ∈ s.image label) = s :=
    Finset.filter_eq_self.mpr (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [h]

theorem regular_leaf_mass_removed_by_class {X : Type*} (s : Finset X)
    (label : X → List ℕ) (w : X → ℝ) (B J : ℕ) {R lam : ℝ} (hR : 0 < R)
    (hlen : ∀ x ∈ s, (label x).length = J+1)
    (hbin : ∀ x ∈ s, ∀ b ∈ label x, b < B) :
    ∑ x ∈ s.filter (fun x => originalRegularClassWeight s label w (label x) < R^(-lam)), w x ≤
      (B:ℝ)^(J+1)*R^(-lam) := by
  classical
  let W := originalRegularClassWeight s label w
  have h := regular_light_class_loss s label W B J hR (lam:=lam) hlen hbin
  rw [regular_class_mass_fiberwise] at h
  have he : s.filter (fun x => label x ∈ (s.image label).filter (fun l => W l < R^(-lam))) =
      s.filter (fun x => W (label x) < R^(-lam)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨hx,_,hh⟩; exact ⟨hx,hh⟩
    · rintro ⟨hx,hh⟩; exact ⟨hx,⟨⟨x,hx,rfl⟩,hh⟩⟩
  rwa [he] at h

/-- One linear mesh segment is increasing and d-Lipschitz when its
branching logarithm is between zero and d times the mesh length. -/
def regularMeshLine (x y m b : ℝ) (t : ℝ) : ℝ :=
  m + b*(t-x)/(y-x)

theorem regularMeshLine_slope (x y m b d : ℝ) (hxy : x < y)
    (hb : 0 ≤ b) (hbd : b ≤ d*(y-x))
    {s t : ℝ} (hst : s ≤ t) :
    0 ≤ regularMeshLine x y m b t - regularMeshLine x y m b s ∧
    regularMeshLine x y m b t - regularMeshLine x y m b s ≤ d*(t-s) := by
  have hΔ : 0 < y-x := sub_pos.mpr hxy
  have hEq : regularMeshLine x y m b t - regularMeshLine x y m b s =
      b*(t-s)/(y-x) := by unfold regularMeshLine; ring
  rw [hEq]
  constructor
  · exact div_nonneg (mul_nonneg hb (sub_nonneg.mpr hst)) hΔ.le
  · apply (div_le_iff₀ hΔ).mpr
    calc
      _ ≤ (d*(y-x))*(t-s) := mul_le_mul_of_nonneg_right hbd (sub_nonneg.mpr hst)
      _ = _ := by ring

/-- If a finer node is between a mesh ancestor and an occupied mesh
descendant, its normalized mass is within one mesh gap of the
interpolated model. No renormalization at the intermediate node. -/
theorem regularMeshLine_intermediate {x y m b d R M U L e : ℝ}
    (hxy : x < y) (hR : 1 ≤ R) (hb : 0 ≤ b) (hbd : b ≤ d*(y-x))
    {t : ℝ} (hxt : x ≤ t) (hty : t ≤ y)
    (hlo : R^(-(m+b)-e) ≤ L) (hhi : U ≤ R^(-m+e))
    (hLM : L ≤ M) (hMU : M ≤ U) :
    R^(-regularMeshLine x y m b t - (e+d*(y-x))) ≤ M ∧
      M ≤ R^(-regularMeshLine x y m b t + (e+d*(y-x))) := by
  have hL : regularMeshLine x y m b t ≥ m := by
    unfold regularMeshLine; have : 0 ≤ b*(t-x)/(y-x) :=
      div_nonneg (mul_nonneg hb (sub_nonneg.mpr hxt)) (sub_nonneg.mpr hxy.le)
    linarith
  have hU : regularMeshLine x y m b t ≤ m+b := by
    unfold regularMeshLine
    have h : b*(t-x)/(y-x) ≤ b := (div_le_iff₀ (sub_pos.mpr hxy)).mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hty x) hb)
    linarith
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le hR (by linarith)).trans (hlo.trans hLM)
  · exact (hMU.trans hhi).trans (Real.rpow_le_rpow_of_exponent_le hR (by linarith))


/-- The logarithm of an occupied-child count is bounded by the physical
number of dyadic children of a mesh parent. -/
theorem regular_dyadic_mesh_bin_le (d gap c : ℕ) (hc : c ≤ 2^(d*gap)) :
    Nat.log 2 c ≤ d*gap :=
  (Nat.log_le_clog 2 c).trans ((Nat.le_pow_iff_clog_le (by decide)).mp hc)

theorem regular_mesh_bin_budget (N d a b c : ℕ) (hN : 0 < N)
    (hab : a < b) (hc : c ≤ 2^(d*(b-a))) :
    0 ≤ (Nat.log 2 c : ℝ)/N ∧
      (Nat.log 2 c : ℝ)/N ≤ (d:ℝ)*((b:ℝ)/N-(a:ℝ)/N) := by
  constructor
  · positivity
  · have h := regular_dyadic_mesh_bin_le d (b-a) c hc
    have h' : (Nat.log 2 c : ℝ) ≤ (d:ℝ)*((b:ℝ)-(a:ℝ)) := by
      have h'' : (Nat.log 2 c : ℝ) ≤ ((d*(b-a):ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul,Nat.cast_sub hab.le] at h''
      exact h''
    have hp : (0:ℝ) < N := by exact_mod_cast hN
    calc
      _ ≤ ((d:ℝ)*((b:ℝ)-(a:ℝ)))/N :=
        div_le_div_of_nonneg_right h' hp.le
      _ = _ := by ring

/-- Physical dyadic branching gives the actual monotone Lipschitz
profile slope after normalizing mesh depths by N. -/
theorem regular_mesh_actual_slope (N d a b c : ℕ) (hN : 0 < N)
    (hab : a < b) (hc : c ≤ 2^(d*(b-a))) (m : ℝ) {s t : ℝ} (hst : s ≤ t) :
    let f := regularMeshLine ((a:ℝ)/N) ((b:ℝ)/N) m ((Nat.log 2 c:ℝ)/N)
    0 ≤ f t-f s ∧ f t-f s ≤ (d:ℝ)*(t-s) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hdepth : (a:ℝ)/N < (b:ℝ)/N := div_lt_div_of_pos_right (by exact_mod_cast hab) hp
  exact regularMeshLine_slope _ _ _ _ _ hdepth
    (regular_mesh_bin_budget N d a b c hN hab hc).1
    (regular_mesh_bin_budget N d a b c hN hab hc).2 hst


end
end Falconer
