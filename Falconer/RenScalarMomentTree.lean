import Falconer.RenScalarMomentUniformStep

namespace Falconer
noncomputable section
open Set Finset Filter MeasureTheory
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000

universe u

/-- An actual binary product tree. Every leaf is an original index;
there are exactly 2^k independent original factors at depth k. -/
def renProductTreeIndex (ι : Type u) : ℕ → Type u
  | 0 => ι
  | k+1 => renProductTreeIndex ι k × renProductTreeIndex ι k

instance renProductTreeFintype {ι : Type u} [Fintype ι] (k : ℕ) : Fintype (renProductTreeIndex ι k) := by
  induction k with
  | zero => exact ‹Fintype ι›
  | succ k ih =>
    change Fintype (renProductTreeIndex ι k × renProductTreeIndex ι k)
    exact @instFintypeProd _ _ ih ih

def renProductTreeWeight {ι : Type u} (w : ι→ℝ) :
    (k : ℕ) → renProductTreeIndex ι k→ℝ
  | 0 => w
  | k+1 => renPairWeight (renProductTreeWeight w k)

def renProductTreeValue {ι : Type u} (x : ι→ℝ) :
    (k : ℕ) → renProductTreeIndex ι k→ℝ
  | 0 => x
  | k+1 => renPairProd (renProductTreeValue x k)

def renProductTreeFloor (a : ℝ) : ℕ→ℝ
  | 0 => a
  | k+1 => renProductTreeFloor a k * renProductTreeFloor a k

def renProductTreeFrostCost (a κ F₀ : ℝ) : ℕ→ℝ
  | 0 => F₀
  | k+1 => renProductTreeFrostCost a κ F₀ k * (renProductTreeFloor a k)^(-κ)

def renProductTreeMomentOrder : ℕ→ℕ
  | 0 => 1
  | k+1 => 2*renProductTreeMomentOrder k ^2+renProductTreeMomentOrder k

theorem renProductTreeMomentOrder_pos (k : ℕ) : 0<renProductTreeMomentOrder k := by
  induction k with
  | zero => simp [renProductTreeMomentOrder]
  | succ k ih => rw [renProductTreeMomentOrder]; omega

theorem renProductTreeFloor_pos {a : ℝ} (ha : 0<a) (k : ℕ) : 0<renProductTreeFloor a k := by
  induction k with
  | zero => exact ha
  | succ k ih => exact mul_pos ih ih

theorem renProductTreeFloor_le_one {a : ℝ} (ha : 0<a) (ha1 : a≤1) (k : ℕ) :
    renProductTreeFloor a k≤1 := by
  induction k with
  | zero => exact ha1
  | succ k ih =>
    change renProductTreeFloor a k * renProductTreeFloor a k≤1
    exact (mul_le_mul ih ih (renProductTreeFloor_pos ha k).le (by norm_num)).trans_eq (by norm_num)

theorem renProductTreeFrostCost_pos {a κ F₀ : ℝ} (ha : 0<a) (hF₀ : 0<F₀) (k : ℕ) :
    0<renProductTreeFrostCost a κ F₀ k := by
  induction k with
  | zero => exact hF₀
  | succ k ih =>
    exact mul_pos ih (Real.rpow_pos_of_pos (renProductTreeFloor_pos ha k) _)

theorem renProductTree_law {ι : Type u} [Fintype ι] (w x : ι→ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    {h ζ κ a F₀ : ℝ} (hh : 0<h) (ha : 0<a) (ha1 : a≤1) (hF₀ : 0<F₀)
    (hx : ∀i,a≤x i ∧ x i≤1)
    (hf : ∀s≥h,∀c,renFiniteBallMass w x s c≤F₀*h^(-ζ)*s^κ) (k : ℕ) :
    let W:=renProductTreeWeight w k
    let X:=renProductTreeValue x k
    let A:=renProductTreeFloor a k
    let F:=renProductTreeFrostCost a κ F₀ k
    (∀i,0≤W i) ∧ (∑i,W i=1) ∧
    (∀i,A≤X i ∧ X i≤1) ∧
    (∀s≥h,∀c,renFiniteBallMass W X s c≤F*h^(-ζ)*s^κ) := by
  induction k with
  | zero => exact ⟨hw,ht,hx,hf⟩
  | succ k ih =>
    let W:=renProductTreeWeight w k
    let X:=renProductTreeValue x k
    let A:=renProductTreeFloor a k
    let F:=renProductTreeFrostCost a κ F₀ k
    obtain ⟨hW,hWt,hX,hF⟩ := ih
    have hA := renProductTreeFloor_pos ha k
    have hA1 := renProductTreeFloor_le_one ha ha1 k
    have hFp := renProductTreeFrostCost_pos (κ:=κ) ha hF₀ k
    change (∀i,0≤renPairWeight W i) ∧ (∑i,renPairWeight W i=1) ∧
      (∀i,A*A≤renPairProd X i ∧ renPairProd X i≤1) ∧
      (∀s≥h,∀c,renFiniteBallMass (renPairWeight W) (renPairProd X) s c≤F*A^(-κ)*h^(-ζ)*s^κ)
    refine ⟨renPairWeight_nonneg W hW,renPairWeight_total W hWt,renPairProd_support X hA.le hX,?_⟩
    intro s hs c
    have H := renFiniteBallMass_pairProd_frostman W X hW hWt hh hA hA1
      (show 0≤F*h^(-ζ) by positivity) hX hF s hs c
    exact H.trans_eq (by ring)

/-- Fixed finite iteration of actual product-law moments, with no
dependence of the growth exponent ζ on the iteration length. -/
theorem renScalarMoment_tree_iteration {κ β ζ a F₀ : ℝ}
    (hζ : 0<ζ) (ha : 0<a) (ha1 : a≤1) (hF₀ : 0<F₀)
    (hflat : renLiUniformFlatten.{u,u} κ β ζ) (k : ℕ) :
    ∃ C : ℝ,1≤C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (ι : Type u) [Fintype ι] (w x : ι→ℝ),
      (∀i,0≤w i) → (∑i,w i=1) → (∀i,a≤x i ∧ x i≤1) →
      (let h:=renDyadicWeightFloor n
       let T:=h⁻¹
       (∀s≥h,∀c,renFiniteBallMass w x s c≤F₀*h^(-ζ)*s^κ) →
       renScalarMoment (renProductTreeWeight w k) (renProductTreeValue x k) (renProductTreeMomentOrder k) T≤
         C*(h^(ζ*(k:ℝ)-1)+h^(-β))) := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,Filter.Eventually.of_forall ?_⟩
    intro n ι _ w x hw ht hx h T hf
    have hh := renDyadicWeightFloor_pos n
    have H := renScalarMoment_le_bandwidth w x hw ht 1 (show 0≤h⁻¹ by positivity)
    have H' : renScalarMoment w x 1 h⁻¹≤h⁻¹+h^(-β) := H.trans (le_add_of_nonneg_right (by positivity))
    simpa [renProductTreeWeight,renProductTreeValue,renProductTreeMomentOrder,Real.rpow_neg_one,T] using H'
  | succ k ih =>
    obtain ⟨C,hC,Hc⟩ := ih
    let A:=renProductTreeFloor a k
    let F:=renProductTreeFrostCost a κ F₀ k
    let r:=renProductTreeMomentOrder k
    obtain ⟨D,hD,Hd⟩ := renScalarMoment_uniform_step hζ (renProductTreeFloor_pos ha k)
      (renProductTreeFloor_le_one ha ha1 k) (renProductTreeFrostCost_pos (κ:=κ) ha hF₀ k) hflat r (renProductTreeMomentOrder_pos k)
    refine ⟨D*(C+1),by nlinarith only [hC,hD,mul_nonneg (sub_nonneg.mpr hD) (show 0≤C by linarith)],?_⟩
    filter_upwards [Hc,Hd] with n Hc Hd
    intro ι _ w x hw ht hx h T hf
    let W:=renProductTreeWeight w k
    let X:=renProductTreeValue x k
    have hh := renDyadicWeightFloor_pos n
    have hh1 := renLiDyadic_floor_le_one n
    have hH := renProductTree_law w x hw ht hh ha ha1 hF₀ hx hf k
    obtain ⟨hW,hWt,hX,hF⟩ := hH
    have H₁ := Hc ι w x hw ht hx hf
    have H₂ := Hd _ W X hW hWt hX hF
    change renScalarMoment (renPairWeight W) (renPairProd X) (2*r^2+r) T≤
      D*(C+1)*(h^(ζ*((k+1:ℕ):ℝ)-1)+h^(-β))
    apply H₂.trans
    have he : h^ζ*h^(ζ*(k:ℝ)-1)=h^(ζ*((k+1:ℕ):ℝ)-1) := by
      rw [←Real.rpow_add hh]; congr 1; push_cast; ring
    have hζ1 : h^ζ≤1 := Real.rpow_le_one hh.le hh1 hζ.le
    have H₃ : h^ζ*h^(-β)≤h^(-β) := by simpa using mul_le_mul_of_nonneg_right hζ1 (Real.rpow_nonneg hh.le _)
    have H₄ : h^ζ*renScalarMoment W X r T ≤ C*(h^(ζ*((k+1:ℕ):ℝ)-1)+h^(-β)) := by
      calc
        _ ≤ h^ζ*(C*(h^(ζ*(k:ℝ)-1)+h^(-β))) := mul_le_mul_of_nonneg_left H₁ (by positivity)
        _ = C*(h^ζ*h^(ζ*(k:ℝ)-1)+h^ζ*h^(-β)) := by ring
        _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_left (add_le_add_left H₃ _) (by linarith)
    calc
      _ ≤ D*(C*(h^(ζ*((k+1:ℕ):ℝ)-1)+h^(-β))+h^(-β)) := mul_le_mul_of_nonneg_left (add_le_add_right H₄ _) (by linarith)
      _ ≤ _ := by
        rw [mul_assoc D (C+1)]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        nlinarith only [Real.rpow_nonneg hh.le (ζ*((k+1:ℕ):ℝ)-1)]

/-- Stop at a finite, scale-independent depth with moment energy
at most C h^-β. The original product law itself is unchanged. -/
theorem renScalarMoment_tree_small {κ β ζ a F₀ : ℝ}
    (hβ : 0<β) (hζ : 0<ζ) (ha : 0<a) (ha1 : a≤1) (hF₀ : 0<F₀)
    (hflat : renLiUniformFlatten.{u,u} κ β ζ) :
    ∃ k : ℕ, ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (ι : Type u) [Fintype ι] (w x : ι→ℝ),
      (∀i,0≤w i) → (∑i,w i=1) → (∀i,a≤x i ∧ x i≤1) →
      (let h:=renDyadicWeightFloor n
       (∀s≥h,∀c,renFiniteBallMass w x s c≤F₀*h^(-ζ)*s^κ) →
       renScalarMoment (renProductTreeWeight w k) (renProductTreeValue x k) (renProductTreeMomentOrder k) h⁻¹≤
         C*h^(-β)) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (1/ζ)
  have hk' : 0≤ζ*(k:ℝ)-1 := by
    have H := (div_le_iff₀ hζ).mp hk
    linarith
  obtain ⟨C,hC,H⟩ := renScalarMoment_tree_iteration hζ ha ha1 hF₀ hflat k
  refine ⟨k,2*C,by linarith,?_⟩
  filter_upwards [H] with n H
  intro ι _ w x hw ht hx h hf
  have hh := renDyadicWeightFloor_pos n
  have hh1 := renLiDyadic_floor_le_one n
  have H' := H ι w x hw ht hx hf
  change renScalarMoment (renProductTreeWeight w k) (renProductTreeValue x k) (renProductTreeMomentOrder k) h⁻¹≤C*(h^(ζ*(k:ℝ)-1)+h^(-β)) at H'
  have hsmall : h^(ζ*(k:ℝ)-1)≤1 := Real.rpow_le_one hh.le hh1 hk'
  have hlarge : 1≤h^(-β) := by
    rw [Real.rpow_neg hh.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hh _)).mpr (Real.rpow_le_one hh.le hh1 hβ.le)
  exact H'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right (hsmall.trans hlarge) _) (by linarith)).trans_eq (by ring))

end
end Falconer
