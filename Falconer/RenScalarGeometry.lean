import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Tactic

/-! Actual thick-translate arithmetic for Ren's scalar closure.
The same original points and their error bounds witness all inclusions. -/
open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

abbrev RenScalarSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def renScalarApprox {d : ℕ} (δ : ℝ) (X : Set (RenScalarSpace d))
    (a : ℝ) (T : Finset (RenScalarSpace d)) : Prop :=
  ∀ y ∈ X, ∃ t ∈ T, ∃ u ∈ X, ∃ v ∈ X,
    ∀ i, |a * y i - (t i + u i - v i)| ≤ 2 * δ

def renScalarCore {d : ℕ} (δ H : ℝ) (X A : Set (RenScalarSpace d))
    (T : Finset (RenScalarSpace d)) : Prop :=
  ∀ z ∈ A, ∃ t ∈ T, ∃ x₁ ∈ X, ∃ x₂ ∈ X, ∃ x₃ ∈ X,
    ∃ y₁ ∈ X, ∃ y₂ ∈ X,
      ∀ i, |z i - (t i + x₁ i + x₂ i + x₃ i - y₁ i - y₂ i)| ≤ H * δ

def renScalarTrans {d : ℕ} (f : RenScalarSpace d → RenScalarSpace d → RenScalarSpace d)
    (Ta Tb : Finset (RenScalarSpace d)) : Finset (RenScalarSpace d) := by
  classical exact (Ta.product Tb).image (fun p => f p.1 p.2)

theorem renScalarTrans_mem {d : ℕ} (f : RenScalarSpace d → RenScalarSpace d → RenScalarSpace d)
    (Ta Tb : Finset (RenScalarSpace d)) {a b : RenScalarSpace d}
    (ha : a ∈ Ta) (hb : b ∈ Tb) : f a b ∈ renScalarTrans f Ta Tb := by
  classical
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem renScalarTrans_card {d : ℕ} (f : RenScalarSpace d → RenScalarSpace d → RenScalarSpace d)
    (Ta Tb : Finset (RenScalarSpace d)) :
    (renScalarTrans f Ta Tb).card ≤ Ta.card * Tb.card := by
  classical
  unfold renScalarTrans
  exact Finset.card_image_le.trans (Finset.card_product ..).le

private theorem renScalarAbs_sub_le (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

theorem renScalarCore_add {d : ℕ} {δ a b : ℝ} {X : Set (RenScalarSpace d)}
    {Ta Tb : Finset (RenScalarSpace d)}
    (ha : renScalarApprox δ X a Ta) (hb : renScalarApprox δ X b Tb) :
    renScalarCore δ 4 X (X + (a+b) • X) (renScalarTrans (·+·) Ta Tb) := by
  rintro z ⟨x,hx,z',⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨ta,hta,u,hu,v,hv,hea⟩ := ha y hy
  obtain ⟨tb,htb,p,hp,q,hq,heb⟩ := hb y hy
  refine ⟨ta+tb,renScalarTrans_mem _ _ _ hta htb,x,hx,u,hu,p,hp,v,hv,q,hq,?_⟩
  intro i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show x i + (a+b)*y i - (ta i + tb i + x i + u i + p i - v i - q i) =
    (a*y i-(ta i+u i-v i))+(b*y i-(tb i+p i-q i)) by ring]
  exact (abs_add_le _ _).trans (by linarith [hea i,heb i])

theorem renScalarCore_sub {d : ℕ} {δ a b : ℝ} {X : Set (RenScalarSpace d)}
    {Ta Tb : Finset (RenScalarSpace d)}
    (ha : renScalarApprox δ X a Ta) (hb : renScalarApprox δ X b Tb) :
    renScalarCore δ 4 X (X + (a-b) • X) (renScalarTrans (·-·) Ta Tb) := by
  rintro z ⟨x,hx,z',⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨ta,hta,u,hu,v,hv,hea⟩ := ha y hy
  obtain ⟨tb,htb,p,hp,q,hq,heb⟩ := hb y hy
  refine ⟨ta-tb,renScalarTrans_mem _ _ _ hta htb,x,hx,u,hu,q,hq,v,hv,p,hp,?_⟩
  intro i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show x i + (a-b)*y i - (ta i - tb i + x i + u i + q i - v i - p i) =
    (a*y i-(ta i+u i-v i))-(b*y i-(tb i+p i-q i)) by ring]
  exact (renScalarAbs_sub_le _ _).trans (by linarith [hea i,heb i])

def renScalarProdTrans {d : ℕ} (a : ℝ)
    (Ta Tb : Finset (RenScalarSpace d)) : Finset (RenScalarSpace d) :=
  renScalarTrans (fun t s => a • t + s) Tb (renScalarTrans (·-·) Ta Ta)

theorem renScalarProdTrans_card {d : ℕ} (a : ℝ)
    (Ta Tb : Finset (RenScalarSpace d)) :
    (renScalarProdTrans a Ta Tb).card ≤ Tb.card * (Ta.card * Ta.card) := by
  unfold renScalarProdTrans
  apply (renScalarTrans_card ..).trans
  exact Nat.mul_le_mul_left _ (renScalarTrans_card ..)

theorem renScalarCore_mul {d : ℕ} {δ a b : ℝ} {X : Set (RenScalarSpace d)}
    {Ta Tb : Finset (RenScalarSpace d)}
    (ha : renScalarApprox δ X a Ta) (hb : renScalarApprox δ X b Tb) :
    renScalarCore δ (2 * |a| + 4) X (X + (a*b) • X)
      (renScalarProdTrans a Ta Tb) := by
  rintro z ⟨x,hx,z',⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨tb,htb,u,hu,v,hv,heb⟩ := hb y hy
  obtain ⟨ta,hta,p,hp,q,hq,heau⟩ := ha u hu
  obtain ⟨ta',hta',r,hr,s,hs,heav⟩ := ha v hv
  have hm : a • tb + (ta-ta') ∈ renScalarProdTrans a Ta Tb :=
    renScalarTrans_mem _ _ _ htb (renScalarTrans_mem _ _ _ hta hta')
  refine ⟨a • tb+(ta-ta'),hm,x,hx,p,hp,s,hs,q,hq,r,hr,?_⟩
  intro i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show x i + (a*b)*y i - (a*tb i + (ta i-ta' i)+x i+p i+s i-q i-r i) =
    a*(b*y i-(tb i+u i-v i))+(a*u i-(ta i+p i-q i))-(a*v i-(ta' i+r i-s i)) by ring]
  calc
    _ ≤ |a*(b*y i-(tb i+u i-v i))+(a*u i-(ta i+p i-q i))| +
        |a*v i-(ta' i+r i-s i)| := renScalarAbs_sub_le _ _
    _ ≤ |a*(b*y i-(tb i+u i-v i))| + |a*u i-(ta i+p i-q i)| +
        |a*v i-(ta' i+r i-s i)| := add_le_add_right (abs_add_le _ _) _
    _ ≤ (2 * |a| + 4) * δ := by
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_left (heb i) (abs_nonneg a)
      nlinarith [heau i, heav i]

theorem renScalarCore_perturb {d : ℕ} {δ a b M : ℝ} {X : Set (RenScalarSpace d)}
    {Ta : Finset (RenScalarSpace d)} (hX : ∀ x∈X, ∀ i, |x i| ≤ M)
    (hδ : 0 < δ) (hshift : |b-a| * M ≤ δ)
    (ha : renScalarApprox δ X a Ta) :
    renScalarCore δ 3 X (X + b • X) Ta := by
  rintro z ⟨x,hx,z',⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨t,ht,u,hu,v,hv,hea⟩ := ha y hy
  refine ⟨t,ht,x,hx,u,hu,x,hx,v,hv,x,hx,?_⟩
  intro i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show x i + b*y i - (t i+x i+u i+x i-v i-x i) =
    (a*y i-(t i+u i-v i))+(b-a)*y i by ring]
  calc
    _ ≤ |a*y i-(t i+u i-v i)| + |(b-a)*y i| := abs_add_le _ _
    _ ≤ 3 * δ := by
      rw [abs_mul]
      have h := (mul_le_mul_of_nonneg_left (hX y hy i) (abs_nonneg (b-a))).trans hshift
      linarith [hea i]

end
end Falconer
