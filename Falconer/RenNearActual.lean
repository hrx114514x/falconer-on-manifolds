import Falconer.RenNearBins

/-! Actual finite R-adic child-box tree for near-axis tube families.
The original labels survive by true nonempty geometric intersection. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2500000

variable {n l R : ℕ} {ι : Type*}
abbrev RenNearPath (n l R : ℕ) := List (RenGridAddress n (Fin R) (Fin l → Fin R))

def renNearSide (β : ℝ) (h R depth : ℕ) : ℝ := β*(R:ℝ)^(h-depth)

theorem renNearSide_pos {β : ℝ} (hβ : 0 < β) {R : ℕ} (hR : 1 ≤ R) (h d : ℕ) :
    0 < renNearSide β h R d := by
  unfold renNearSide
  have : (0:ℝ)<R := by exact_mod_cast (by omega : 0<R)
  positivity

theorem renNearSide_ge_base {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) (h d : ℕ) :
    β ≤ renNearSide β h R d := by
  unfold renNearSide
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n:=h-d)) hβ

theorem renNearSide_succ {β : ℝ} {h R d : ℕ} (hd : d<h) :
    renNearSide β h R (d+1)*(R:ℝ) = renNearSide β h R d := by
  unfold renNearSide
  rw [show h-d = (h-(d+1))+1 by omega,pow_succ,mul_assoc]

def renNearOrigin (o : RenNearCoord n l → ℝ) (β : ℝ) (h : ℕ) :
    RenNearPath n l R → RenNearCoord n l → ℝ
  | [] => o
  | u::a => fun j => renNearOrigin o β h a j +
      renNearSide β h R (a.length+1)*(renNearAddress u j).val

def renNearBox (o : RenNearCoord n l → ℝ) (b : ℝ) : Set (RenNearCoord n l → ℝ) :=
  {x | ∀ j, o j ≤ x j ∧ x j ≤ o j+b}

theorem renNearBox_child_eq (o : RenNearCoord n l → ℝ) (β : ℝ) (h : ℕ)
    (a : RenNearPath n l R) (u : RenGridAddress n (Fin R) (Fin l → Fin R)) :
    renNearBox (renNearOrigin o β h (u::a)) (renNearSide β h R (a.length+1)) =
      renNearCell (renNearOrigin o β h a) (renNearSide β h R (a.length+1)) (renNearAddress u) := by
  ext x
  simp only [renNearBox,renNearCell,Set.mem_setOf_eq,renNearOrigin,mul_add,mul_one,add_assoc]

theorem renNearBox_child_subset (o : RenNearCoord n l → ℝ) {β : ℝ} (hβ : 0<β)
    {h : ℕ} (hR : 1≤R) (a : RenNearPath n l R) (ha : a.length<h)
    (u : RenGridAddress n (Fin R) (Fin l → Fin R)) :
    renNearBox (renNearOrigin o β h (u::a)) (renNearSide β h R (a.length+1)) ⊆
      renNearBox (renNearOrigin o β h a) (renNearSide β h R a.length) := by
  rw [renNearBox_child_eq]
  intro x hx j
  have hh := hx j
  have hb := (renNearSide_pos hβ hR h (a.length+1)).le
  have h0 : (0:ℝ) ≤ (renNearAddress u j).val := by positivity
  have h1 : ((renNearAddress u j).val:ℝ)+1 ≤ R := by exact_mod_cast (renNearAddress u j).isLt
  have h2 := renNearSide_succ (β:=β) (R:=R) ha
  constructor
  · linarith [mul_nonneg hb h0]
  · linarith [mul_le_mul_of_nonneg_left h1 hb]

def renNearActualFamilies (o : RenNearCoord n l → ℝ) (β w : ℝ) (h : ℕ)
    (T : Fin (n+2) → Finset ι) (a v : ι → RenNearCoord n l → ℝ) :
    RenNearPath n l R → Fin (n+2) → Finset ι :=
  fun path i => if path.length≤h then (T i).filter (fun t =>
      (renNearBox (renNearOrigin o β h path) (renNearSide β h R path.length) ∩ renNearTube (a t) (v t) w).Nonempty)
    else ∅

theorem renNearActualFamilies_subset (o : RenNearCoord n l → ℝ) (β w : ℝ) (h : ℕ)
    (T : Fin (n+2) → Finset ι) (a v : ι → RenNearCoord n l → ℝ)
    (path : RenNearPath n l R) (i : Fin (n+2)) :
    renNearActualFamilies o β w h T a v path i ⊆ T i := by
  unfold renNearActualFamilies
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

theorem renNearActualLeaves_bound (o : RenNearCoord n l → ℝ) (β w : ℝ) (h : ℕ)
    (T : Fin (n+2) → Finset ι) (a v : ι → RenNearCoord n l → ℝ)
    (hβ : 0<β) (hw : w≤β) (hR : 1≤R)
    (hs : ∀ i t, t∈T i → ∀ j ≠ Sum.inl i, (R:ℝ)*|v t j| ≤ |v t (Sum.inl i)|) :
    renGridLeafHits (renNearActualFamilies (R:=R) o β w h T a v) h [] ≤
      (renGridStepFactor n (13^(n+1+l)))^h*renGridWeight T := by
  letI : Nonempty (Fin R) := ⟨⟨0,by omega⟩⟩
  let F := renNearActualFamilies (R:=R) o β w h T a v
  let B := fun (path : RenNearPath n l R) i t => renNearProjectedBins (R:=R) (a t) (v t)
    (renNearOrigin o β h path) i (renNearSide β h R (path.length+1)) w
  have hB : ∀ path i t, t∈F path i → (B path i t).card ≤ 13^(n+1+l) := by
    intro path i t ht
    apply renNearProjectedBins_card _ _ _ _ (renNearSide_pos hβ hR _ _) (hw.trans (renNearSide_ge_base hβ.le hR _ _)) hR
    exact hs i t (renNearActualFamilies_subset _ _ _ _ _ _ _ _ _ ht)
  have hc : ∀ path x z i t, t∈F ((x,z)::path) i → t∈F path i ∧ (renGridDelete i x,z)∈B path i t := by
    intro path x z i t ht
    by_cases hp : path.length+1≤h
    · have hlt : path.length<h := by omega
      have hp' : path.length≤h := by omega
      have hF : t∈T i ∧ (renNearBox (renNearOrigin o β h ((x,z)::path)) (renNearSide β h R (path.length+1)) ∩
          renNearTube (a t) (v t) w).Nonempty := by
        dsimp [F,renNearActualFamilies] at ht
        rw [if_pos hp,Finset.mem_filter] at ht
        exact ht
      constructor
      · dsimp [F,renNearActualFamilies]
        rw [if_pos hp',Finset.mem_filter]
        refine ⟨hF.1,?_⟩
        obtain ⟨y,hy,hyt⟩ := hF.2
        exact ⟨y,renNearBox_child_subset o hβ hR path hlt (x,z) hy,hyt⟩
      · dsimp [B]
        apply renNearProjectedBins_mem _ _ _ _ _ _ (x,z)
        rw [← renNearBox_child_eq o β h path (x,z)]
        exact hF.2
    · dsimp [F,renNearActualFamilies] at ht
      rw [if_neg hp] at ht
      exact False.elim (Finset.not_mem_empty _ ht)
  calc
    _ ≤ (renGridStepFactor n (13^(n+1+l)))^h*renGridWeight (F []) :=
      renGridLeafHits_bound F B _ hB hc h []
    _ ≤ _ := by
      apply mul_le_mul_left'
      unfold renGridWeight
      exact Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow
        (by exact_mod_cast Finset.card_le_card (renNearActualFamilies_subset _ _ _ _ _ _ _ [] i)) (by positivity)

end
end Falconer
