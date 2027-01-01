import Falconer.RenSliceTransfer

/-! The other arithmetic tool in Ren §3.3: one small mixed sum
controls the genuine X+X cover. Exact occupied cells and finite
Plünnecke–Ruzsa give explicit dimension constants. -/
open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

theorem renSlice_sum_addr_compare {d : ℕ} (δ : ℝ)
    (A B : Set (RenScalarSpace d)) (P Q S : Finset (Fin d → ℤ))
    (hP : ∀ a, a ∈ P ↔ ∃ x∈A, renBSGAddr δ (fun i => x i) = a)
    (hQ : ∀ a, a ∈ Q ↔ ∃ x∈B, renBSGAddr δ (fun i => x i) = a)
    (hS : ∀ a, a ∈ S ↔ ∃ x∈A+B, renBSGAddr δ (fun i => x i) = a) :
    (P+Q).card ≤ S.card*2^d ∧ S.card ≤ (P+Q).card*2^d := by
  classical
  constructor
  · apply (card_le_card (show P+Q ⊆ renBSGPredCarry S from ?_)).trans (renBSGPredCarry_card S)
    intro a ha
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp ha
    obtain ⟨x,hx,hxu⟩ := (hP u).mp hu
    obtain ⟨y,hy,hyv⟩ := (hQ v).mp hv
    obtain ⟨b,hb⟩ := renBSGAddr_add_carry δ (fun i => x i) (fun i => y i)
    change renBSGAddr δ (fun i => (x+y) i) = _ at hb
    rw [hxu,hyv] at hb
    refine Finset.mem_image.mpr ⟨(renBSGAddr δ (fun i => (x+y) i),b),
      Finset.mem_product.mpr ⟨(hS _).mpr ⟨x+y,Set.add_mem_add hx hy,rfl⟩,Finset.mem_univ _⟩,?_⟩
    change renBSGAddr δ (fun i => (x+y) i) - renBSGCarry b = u+v
    rw [hb,add_sub_cancel_right]
  · apply (card_le_card (show S ⊆ renBSGSuccCarry (P+Q) from ?_)).trans (renBSGSuccCarry_card _)
    intro a ha
    obtain ⟨z,⟨x,hx,y,hy,rfl⟩,rfl⟩ := (hS a).mp ha
    obtain ⟨b,hb⟩ := renBSGAddr_add_carry δ (fun i => x i) (fun i => y i)
    refine Finset.mem_image.mpr ⟨(renBSGAddr δ (fun i => x i)+renBSGAddr δ (fun i => y i),b),
      Finset.mem_product.mpr ⟨Finset.mem_add.mpr
        ⟨_,(hP _).mpr ⟨x,hx,rfl⟩,_,(hQ _).mpr ⟨y,hy,rfl⟩,rfl⟩,Finset.mem_univ _⟩,hb.symm⟩

private theorem renSlice_pluennecke_double {d : ℕ} (P Q : Finset (Fin d → ℤ))
    (hQ : Q.Nonempty) : (Q.card:ℝ)*(P+P).card ≤ ((P+Q).card:ℝ)^2 := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hQ P 2 0
  have h' : ((P+P).card:ℝ) ≤ (((P+Q).card:ℝ)/Q.card)^2 * Q.card := by
    simpa [two_nsmul,add_comm,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div,NNRat.cast_natCast]
      using (NNRat.cast_le (K:=ℝ)).mpr h
  have hp : (0:ℝ) < Q.card := by exact_mod_cast card_pos.mpr hQ
  calc
    _ ≤ (Q.card:ℝ)*((((P+Q).card:ℝ)/Q.card)^2 * Q.card) := mul_le_mul_of_nonneg_left h' hp.le
    _ = _ := by field_simp [hp.ne']; ring

/-- Genuine Euclidean X+X cover controlled by the X+Y cover and the
nonempty Y's cover, at exactly the original δ. -/
theorem renSlice_mixed_doubling {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X Y : Set (RenScalarSpace d)) (hX : renSliceBounded X)
    (hY : renSliceBounded Y) (hYn : Y.Nonempty) :
    (renBSGBallNum δ Y:ℝ)*renBSGBallNum δ (X+X) ≤
      renSliceRuzsaCost d * (renBSGBallNum δ (X+Y):ℝ)^2 := by
  obtain ⟨P,hP⟩ := renSlice_occupied hδ hX
  obtain ⟨Q,hQ⟩ := renSlice_occupied hδ hY
  obtain ⟨S,hS⟩ := renSlice_occupied hδ (renSliceBounded_add hX hY)
  obtain ⟨T,hT⟩ := renSlice_occupied hδ (renSliceBounded_add hX hX)
  obtain ⟨y,hy⟩ := hYn
  have hQn : Q.Nonempty := ⟨_,(hQ _).mpr ⟨y,hy,rfl⟩⟩
  have h₀ := (renSlice_sum_addr_compare δ X Y P Q S hP hQ hS).1
  have h₁ := (renSlice_sum_addr_compare δ X X P P T hP hP hT).2
  have h₀' : ((P+Q).card:ℝ) ≤ S.card*2^d := by exact_mod_cast h₀
  have h₁' : (T.card:ℝ) ≤ (P+P).card*2^d := by exact_mod_cast h₁
  have hy' : (renBSGBallNum δ Y:ℝ) ≤ Q.card*((d+1)^d : ℕ) := by
    exact_mod_cast (renBSG_euc_ball_num_compare hδ Y Q hQ).1
  have hxx' : (renBSGBallNum δ (X+X):ℝ) ≤ T.card*((d+1)^d : ℕ) := by
    exact_mod_cast (renBSG_euc_ball_num_compare hδ _ T hT).1
  have hxy' : (S.card:ℝ) ≤ renBSGBallNum δ (X+Y)*((3:ℕ)^d:ℕ) := by
    exact_mod_cast (renBSG_euc_ball_num_compare hδ _ S hS).2
  have hpl := renSlice_pluennecke_double P Q hQn
  calc
    _ ≤ (Q.card*((d+1)^d : ℕ):ℝ)*(T.card*((d+1)^d : ℕ)) :=
      mul_le_mul hy' hxx' (by positivity) (by positivity)
    _ ≤ (Q.card*((d+1)^d : ℕ):ℝ)*(((P+P).card * 2^d)*((d+1)^d : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁' (by positivity)) (by positivity)
    _ = ((d+1)^d : ℕ)^2 * 2^d * ((Q.card:ℝ)*(P+P).card) := by ring
    _ ≤ ((d+1)^d : ℕ)^2 * 2^d * (((P+Q).card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hpl (by positivity)
    _ ≤ ((d+1)^d : ℕ)^2 * 2^d * (((S.card:ℝ)*2^d)^2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀' 2) (by positivity)
    _ ≤ ((d+1)^d : ℕ)^2 * 2^d * (((renBSGBallNum δ (X+Y):ℝ)*((3:ℕ)^d:ℕ)*2^d)^2) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hxy' (by positivity)) 2) (by positivity)
    _ = _ := by unfold renSliceRuzsaCost; rw [show 3*d = d+d+d by omega,pow_add,pow_add]; ring

end
end Falconer
