import Falconer.RenBSGBallTheorem
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Algebra.Order.Floor.Semiring

/-! The finite integer-cell core entropy estimate used in Ren's scalar
closure. All sums of cells are genuine finite Minkowski sums, not pointwise
scalar dilations. Thickening and translations preserve actual finite covers. -/

open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

def renCoreCellSum {d : ℕ} (P : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (3 • P) - (2 • P)

theorem renCoreCellSum_mem {d : ℕ} (P : Finset (Fin d → ℤ))
    {a b c f g : Fin d → ℤ} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hf : f ∈ P) (hg : g ∈ P) : a+b+c-f-g ∈ renCoreCellSum P := by
  rw [renCoreCellSum, show (3 : ℕ) • P = P+P+P by simp [succ_nsmul,add_assoc],
    show (2 : ℕ) • P = P+P by simp [two_nsmul], sub_sub]
  exact Finset.mem_sub.mpr ⟨a+b+c,Finset.mem_add.mpr
    ⟨a+b,Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩,
      f+g,Finset.mem_add.mpr ⟨f,hf,g,hg,rfl⟩,rfl⟩

theorem renCoreCellSum_card {d : ℕ} (P : Finset (Fin d → ℤ))
    (hP : P.Nonempty) {k : ℝ} (hk : 0 ≤ k)
    (hsmall : ((P+P).card:ℝ) ≤ k * P.card) :
    ((renCoreCellSum P).card:ℝ) ≤ k^5 * P.card := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hP P 3 2
  have h' : ((renCoreCellSum P).card:ℝ) ≤
      (((P+P).card:ℝ)/P.card)^5 * P.card := by
    simpa [renCoreCellSum,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast] using (NNRat.cast_le (K := ℝ)).mpr h
  have hp : (0:ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
  exact h'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr hsmall) 5) hp.le)

/-- A finite translated address offset box; the deliberate extra endpoint
accounts for all five lattice representatives and the outer floor. -/
def renCoreAddrBox {d : ℕ} (H : ℕ) (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (2*H+7))).image
    fun j i => a i + (j i : ℤ) - (H+3:ℕ)

theorem renCoreAddrBox_card {d : ℕ} (H : ℕ) (a : Fin d → ℤ) :
    (renCoreAddrBox H a).card ≤ (2*H+7)^d := by
  unfold renCoreAddrBox
  exact Finset.card_image_le.trans_eq (by simp [Fintype.card_fun])

theorem renCoreAddrBox_mem {d : ℕ} (H : ℕ) (a b : Fin d → ℤ)
    (h : ∀ i, a i - (H+3:ℕ) ≤ b i ∧ b i ≤ a i + (H+3:ℕ)) :
    b ∈ renCoreAddrBox H a := by
  classical
  let j : Fin d → Fin (2*H+7) := fun i => ⟨(b i - a i + (H+3:ℕ)).toNat,by
    have hi := h i
    omega⟩
  apply Finset.mem_image.mpr
  refine ⟨j,Finset.mem_univ _,?_⟩
  funext i
  change a i + (((b i-a i+(H+3:ℕ)).toNat:ℕ):ℤ)-(H+3:ℕ) = b i
  rw [Int.toNat_of_nonneg (by have hi := h i; omega)]
  omega

theorem renCore_floor_bound (δ : ℝ) (hδ : 0 < δ) (H : ℕ)
    (z t a b c f g : ℝ)
    (h : |z - (t+a+b+c-f-g)| ≤ (H:ℝ)*δ) :
    let k := ⌊t/δ⌋ + ⌊a/δ⌋ + ⌊b/δ⌋ + ⌊c/δ⌋ - ⌊f/δ⌋ - ⌊g/δ⌋
    k - (H+3:ℕ) ≤ ⌊z/δ⌋ ∧ ⌊z/δ⌋ ≤ k+(H+3:ℕ) := by
  dsimp
  have ht₁ := Int.floor_le (t/δ)
  have ht₂ := Int.lt_floor_add_one (t/δ)
  have ha₁ := Int.floor_le (a/δ)
  have ha₂ := Int.lt_floor_add_one (a/δ)
  have hb₁ := Int.floor_le (b/δ)
  have hb₂ := Int.lt_floor_add_one (b/δ)
  have hc₁ := Int.floor_le (c/δ)
  have hc₂ := Int.lt_floor_add_one (c/δ)
  have hf₁ := Int.floor_le (f/δ)
  have hf₂ := Int.lt_floor_add_one (f/δ)
  have hg₁ := Int.floor_le (g/δ)
  have hg₂ := Int.lt_floor_add_one (g/δ)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h₁' := (le_div_iff₀ hδ).mpr (show -(H:ℝ)*δ ≤ (z-(t+a+b+c-f-g)) by linarith)
  have h₂' := (div_le_iff₀ hδ).mpr (show (z-(t+a+b+c-f-g)) ≤ (H:ℝ)*δ by linarith)
  have h₁'' : -(H:ℝ) ≤ z/δ-(t/δ+a/δ+b/δ+c/δ-f/δ-g/δ) := by
    simpa only [sub_div,add_div] using h₁'
  have h₂'' : z/δ-(t/δ+a/δ+b/δ+c/δ-f/δ-g/δ) ≤ (H:ℝ) := by
    simpa only [sub_div,add_div] using h₂'
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith
  · apply Int.floor_le_iff.mpr
    push_cast
    linarith

/-- Integer occupied addresses of the sum control the full cell sumset,
including all original points and all possible carries. -/
theorem renCoreCell_add_card {d : ℕ} (δ : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (P S : Finset (Fin d → ℤ))
    (hP : ∀ a, a ∈ P ↔ ∃ x ∈ X, renBSGAddr δ (fun i => x i) = a)
    (hS : ∀ a, a ∈ S ↔ ∃ x ∈ X+X, renBSGAddr δ (fun i => x i) = a) :
    (P+P).card ≤ S.card*2^d := by
  apply (Finset.card_le_card (show P+P ⊆ renBSGPredCarry S from ?_)).trans
    (renBSGPredCarry_card S)
  intro u hu
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hu
  obtain ⟨x,hx,hxa⟩ := (hP a).mp ha
  obtain ⟨y,hy,hyb⟩ := (hP b).mp hb
  apply renBSGCellEdge_sum_mem δ ((fun x : EuclideanSpace ℝ (Fin d) => (fun i => x i)) '' X)
    ((fun x : EuclideanSpace ℝ (Fin d) => (fun i => x i)) '' X)
    (fun _ _ => True) S
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
    exact (hS _).mpr ⟨x+y,Set.mem_add.mpr ⟨x,hx,y,hy,rfl⟩,rfl⟩
  · exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,trivial,hxa,hyb⟩

/-- Explicit translated and thickened Euclidean ball cover of the actual
three-plus two-minus core. The translated centers are arbitrary; the bound
is linear in their cardinality. -/
theorem renCoreEntropy_cover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X A : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ)
    (hXb : ∀ x ∈ X, ∀ i, |x i| ≤ M) (hX : X.Nonempty)
    (K : ℝ) (hK : 1 ≤ K)
    (hD : (renBSGBallNum δ (X+X):ℝ) ≤ K * renBSGBallNum δ X)
    (H : ℕ) (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ z ∈ A, ∃ t∈T,∃ x1∈X,∃ x2∈X,∃ x3∈X,∃ y1∈X,∃ y2∈X,
      ∀ i, |z i - (t i+x1 i+x2 i+x3 i-y1 i-y2 i)| ≤ (H:ℝ)*δ) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), renBSGFiniteBallCover δ A C ∧
      (C.card:ℝ) ≤ (T.card:ℝ)*((2:ℝ)^d*(3:ℝ)^d*(d+1:ℝ)^d*K)^5*
        ((3:ℝ)^d*(2*(H:ℝ)+7)^d*(d+1:ℝ)^d)*renBSGBallNum δ X := by
  classical
  let F : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun x i => x i
  obtain ⟨P,hP⟩ := renBSGAddr_finset hδ (F '' X) M (by
    rintro x ⟨y,hy,rfl⟩ i
    exact hXb y hy i)
  have hp (a) : a ∈ P ↔ ∃ x ∈ X, renBSGAddr δ (F x) = a := by
    rw [hP]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hr⟩
      exact ⟨x,hx,hr⟩
    · rintro ⟨x,hx,hr⟩
      exact ⟨F x,⟨x,hx,rfl⟩,hr⟩
  obtain ⟨S,hS⟩ := renBSGAddr_finset hδ (F '' (X+X)) (M+M) (by
    rintro x ⟨y,hy,rfl⟩ i
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hy
    exact (abs_add_le (u i) (v i)).trans (add_le_add (hXb u hu i) (hXb v hv i)))
  have hs (a) : a ∈ S ↔ ∃ x ∈ X+X, renBSGAddr δ (F x) = a := by
    rw [hS]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hr⟩
      exact ⟨x,hx,hr⟩
    · rintro ⟨x,hx,hr⟩
      exact ⟨F x,⟨x,hx,rfl⟩,hr⟩
  have hPne : P.Nonempty := by
    obtain ⟨x,hx⟩ := hX
    exact ⟨_,(hp _).mpr ⟨x,hx,rfl⟩⟩
  have hpComp := renBSG_euc_ball_num_compare hδ X P hp
  have hsComp := renBSG_euc_ball_num_compare hδ (X+X) S hs
  let k : ℝ := (2:ℝ)^d*(3:ℝ)^d*(d+1:ℝ)^d*K
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsmall : ((P+P).card:ℝ) ≤ k*P.card := by
    calc
      _ ≤ (S.card:ℝ)*(2:ℝ)^d := by exact_mod_cast renCoreCell_add_card δ X P S hp hs
      _ ≤ ((renBSGBallNum δ (X+X):ℝ)*(3:ℝ)^d)*(2:ℝ)^d := by
        gcongr
        exact_mod_cast hsComp.2
      _ ≤ (K*(renBSGBallNum δ X)*(3:ℝ)^d)*(2:ℝ)^d := by gcongr
      _ ≤ (K*((P.card:ℝ)*(d+1:ℝ)^d)*(3:ℝ)^d)*(2:ℝ)^d := by
        gcongr
        exact_mod_cast hpComp.1
      _ = k*P.card := by dsimp [k]; ring
  have hcore := renCoreCellSum_card P hPne hk hsmall
  let B := (T.product (renCoreCellSum P)).biUnion fun p =>
    renCoreAddrBox H (renBSGAddr δ (F p.1)+p.2)
  have hB : ∀ z ∈ A, renBSGAddr δ (F z) ∈ B := by
    intro z hz
    obtain ⟨t,ht,a,ha,b,hb,c,hc,f,hf,g,hg,hzg⟩ := hA z hz
    let q := renBSGAddr δ (F a)+renBSGAddr δ (F b)+renBSGAddr δ (F c)-
      renBSGAddr δ (F f)-renBSGAddr δ (F g)
    have hq : q ∈ renCoreCellSum P := renCoreCellSum_mem _ ((hp _).mpr ⟨a,ha,rfl⟩)
      ((hp _).mpr ⟨b,hb,rfl⟩) ((hp _).mpr ⟨c,hc,rfl⟩)
      ((hp _).mpr ⟨f,hf,rfl⟩) ((hp _).mpr ⟨g,hg,rfl⟩)
    apply Finset.mem_biUnion.mpr
    refine ⟨(t,q),Finset.mem_product.mpr ⟨ht,hq⟩,?_⟩
    apply renCoreAddrBox_mem
    intro i
    have h := renCore_floor_bound δ hδ H (z i) (t i) (a i) (b i) (c i) (f i) (g i) (hzg i)
    simp only [q,renBSGAddr,F,Pi.add_apply,Pi.sub_apply]
    convert h using 1 <;> congr 1 <;> omega
  have hBcard : B.card ≤ T.card * (renCoreCellSum P).card * (2*H+7)^d := by
    calc
      _ ≤ ∑ p ∈ T.product (renCoreCellSum P),
          (renCoreAddrBox H (renBSGAddr δ (F p.1)+p.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ T.product (renCoreCellSum P), (2*H+7)^d :=
        Finset.sum_le_sum fun _ _ => renCoreAddrBox_card _ _
      _ = _ := by simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  obtain ⟨C,hCcard,hCv⟩ := renBSGAddr_eucBall_centers hδ A B hB
  refine ⟨C,hCv,?_⟩
  calc
    _ ≤ (B.card:ℝ)*(d+1:ℝ)^d := by exact_mod_cast hCcard
    _ ≤ ((T.card:ℝ)*(renCoreCellSum P).card*(2*(H:ℝ)+7)^d)*(d+1:ℝ)^d := by
      gcongr
      exact_mod_cast hBcard
    _ ≤ ((T.card:ℝ)*(k^5*P.card)*(2*(H:ℝ)+7)^d)*(d+1:ℝ)^d := by gcongr
    _ ≤ ((T.card:ℝ)*(k^5*((renBSGBallNum δ X:ℝ)*(3:ℝ)^d))*(2*(H:ℝ)+7)^d)*(d+1:ℝ)^d := by
      gcongr
      exact_mod_cast hpComp.2
    _ = _ := by dsimp [k]; ring

end
end Falconer
