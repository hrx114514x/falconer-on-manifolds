import Falconer.RenScalarWeightedDensity
import Falconer.RenProductStrongNumericSlack

namespace Falconer
noncomputable section
open Classical Finset Set
variable {ι : Type*} [DecidableEq ι]

def renSliceMobiusRatio (a b z : ℝ) : ℝ := (z-a)/(b-z)

theorem renSliceMobiusRatio_sub (a b x y : ℝ) (hx : x≠b) (hy : y≠b) :
    renSliceMobiusRatio a b x-renSliceMobiusRatio a b y=(b-a)*(x-y)/((b-x)*(b-y)) := by
  unfold renSliceMobiusRatio
  field_simp [sub_ne_zero.mpr (Ne.symm hx),sub_ne_zero.mpr (Ne.symm hy)]
  ring

/-- Möbius slice ratio and its reciprocal are bounded directly by
the retained original separation from both endpoints. -/
theorem renSliceMobiusRatio_bounds (a b z B s : ℝ) (hB : 0<B) (hs : 0<s)
    (ha : |a|≤B) (hb : |b|≤B) (hz : |z|≤B)
    (hza : s≤|z-a|) (hzb : s≤|b-z|) :
    renSliceMobiusRatio a b z≠0 ∧
      |renSliceMobiusRatio a b z|≤2*B/s ∧ |(renSliceMobiusRatio a b z)⁻¹|≤2*B/s := by
  have hA : z-a≠0 := abs_pos.mp (hs.trans_le hza)
  have hB' : b-z≠0 := abs_pos.mp (hs.trans_le hzb)
  have hAb : |z-a|≤2*B := (abs_sub _ _).trans (by linarith)
  have hBb : |b-z|≤2*B := (abs_sub _ _).trans (by linarith)
  unfold renSliceMobiusRatio
  refine ⟨div_ne_zero hA hB',?_,?_⟩
  · rw [abs_div]
    exact (div_le_div_of_nonneg_right hAb (abs_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) hs hzb)
  · rw [inv_div,abs_div]
    exact (div_le_div_of_nonneg_right hBb (abs_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) hs hza)

/-- Inverse Lipschitz estimate for the exact normalized original
Möbius coefficients. It does not replace the finite scalar law. -/
theorem renSliceMobius_normalized_inverse_lip
    (a b z₀ x y B s ℓ : ℝ) (hB : 0<B) (hs : 0<s) (hℓ : 0<ℓ)
    (ha : |a|≤B) (hb : |b|≤B) (hz₀ : |z₀|≤B) (hx : |x|≤B) (hy : |y|≤B)
    (hsep : ℓ≤|b-a|) (hz₀a : s≤|z₀-a|) (hz₀b : s≤|b-z₀|)
    (hxb : s≤|b-x|) (hyb : s≤|b-y|) :
    |x-y|≤(2*B)^3/(s*ℓ)*
      |renSliceMobiusRatio a b x/renSliceMobiusRatio a b z₀-renSliceMobiusRatio a b y/renSliceMobiusRatio a b z₀| := by
  let f := renSliceMobiusRatio a b
  have hf := renSliceMobiusRatio_bounds a b z₀ B s hB hs ha hb hz₀ hz₀a hz₀b
  have hxb' : b-x≠0 := abs_pos.mp (hs.trans_le hxb)
  have hyb' : b-y≠0 := abs_pos.mp (hs.trans_le hyb)
  have hba : b-a≠0 := abs_pos.mp (hℓ.trans_le hsep)
  have hden : 0 < |b-x| * |b-y| := mul_pos (abs_pos.mpr hxb') (abs_pos.mpr hyb')
  have hden' : 0 < |f z₀| := abs_pos.mpr hf.1
  have hxb0 : |b-x|≤2*B := (abs_sub _ _).trans (by linarith)
  have hyb0 : |b-y|≤2*B := (abs_sub _ _).trans (by linarith)
  have he : |f x/f z₀-f y/f z₀|=|b-a| * |x-y|/(|b-x| * |b-y|)/|f z₀| := by
    rw [←sub_div,abs_div]
    have hh := renSliceMobiusRatio_sub a b x y (Ne.symm (sub_ne_zero.mp hxb')) (Ne.symm (sub_ne_zero.mp hyb'))
    change f x-f y=_ at hh
    rw [hh,abs_div,abs_mul,abs_mul]
  have hcoef : (|b-x| * |b-y|)*|f z₀|/|b-a|≤(2*B)^3/(s*ℓ) := by
    have h1 : |b-x| * |b-y|≤(2*B)*(2*B) := mul_le_mul hxb0 hyb0 (abs_nonneg _) (by positivity)
    have h2 : |b-x| * |b-y| * |f z₀|≤(2*B)*(2*B)*(2*B/s) :=
      mul_le_mul h1 hf.2.1 (abs_nonneg _) (by positivity)
    calc
      _ ≤ (2*B)*(2*B)*(2*B/s)/|b-a| := div_le_div_of_nonneg_right h2 (abs_nonneg _)
      _ ≤ (2*B)*(2*B)*(2*B/s)/ℓ := div_le_div_of_nonneg_left (by positivity) hℓ hsep
      _ = _ := by field_simp; ring
  change |x-y|≤_*|f x/f z₀-f y/f z₀|
  calc
    _ = ((|b-x| * |b-y|)*|f z₀|/|b-a|)*|f x/f z₀-f y/f z₀| := by
      rw [he]
      field_simp [hden.ne',hden'.ne',(abs_pos.mpr hba).ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

/-- Exact original finite law on a subset, pushed forward through an
injective inverse-Lipschitz map. The relative Frostman bound pays only
the actual retained mass and the enlargement of the original ball. -/
theorem renSlice_finite_ratio_profile
    (Y I : Finset ι) (hI : I⊆Y) (hIn : I.Nonempty)
    (x g : ι→ℝ) (δ τ K ρ H : ℝ) (hδ : 0<δ) (hτ : 0≤τ)
    (hK : 1≤K) (hρ : 0<ρ) (hH : 1≤H)
    (hMass : ρ*(Y.card:ℝ)≤I.card)
    (hProf : ∀ c r,δ≤r → r≤1 → ((Y.filter fun i=>|x i-c|≤r).card:ℝ)≤K*Y.card*r^τ)
    (hInv : ∀ i∈I,∀ j∈I,|x i-x j|≤H*|g i-g j|)
    (hGinj : Set.InjOn g I) :
    let A := I.image g
    ∀ c r,δ≤r → r≤1 →
      renSliceScalarMass A (fun _=>(A.card:ℝ)⁻¹) c r≤(K/ρ)*(2*H)^τ*r^τ := by
  dsimp only
  let A := I.image g
  have hA : A.card=I.card := Finset.card_image_of_injOn hGinj
  have hI0 : 0<(I.card:ℝ) := by exact_mod_cast hIn.card_pos
  have hK0 : 0≤K := by linarith
  have hH0 : 0≤H := by linarith
  intro c r hr hr1
  let A' := A.filter fun z=>|z-c|≤r
  let I' := I.filter fun i=>|g i-c|≤r
  have he : A'=I'.image g := by
    ext z
    simp only [A',I',Finset.mem_filter,Finset.mem_image,A]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,h⟩
      exact ⟨i,⟨hi,h⟩,rfl⟩
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,h⟩
  have hA' : A'.card=I'.card := by
    rw [he]
    exact Finset.card_image_of_injOn (fun i hi j hj h=>hGinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)
  have hMassEq : renSliceScalarMass A (fun _=>(A.card:ℝ)⁻¹) c r=(I'.card:ℝ)/(I.card:ℝ) := by
    unfold renSliceScalarMass
    change (∑ _z∈A',(A.card:ℝ)⁻¹)=_
    rw [Finset.sum_const,nsmul_eq_mul,hA,hA',div_eq_mul_inv]
  rw [hMassEq]
  have hr0 : 0≤r := hδ.le.trans hr
  have hHr : δ≤2*H*r := hr.trans (by nlinarith [mul_le_mul_of_nonneg_right hH hr0])
  have hcount : (I'.card:ℝ)≤K*Y.card*(2*H*r)^τ := by
    by_cases hE : I'.Nonempty
    · obtain ⟨i₀,hi₀⟩ := hE
      have hsub : I'⊆Y.filter (fun i=>|x i-x i₀|≤2*H*r) := by
        intro i hi
        obtain ⟨hiI,hiR⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi₀I,hi₀R⟩ := Finset.mem_filter.mp hi₀
        refine Finset.mem_filter.mpr ⟨hI hiI,?_⟩
        have h := abs_sub (g i-c) (g i₀-c)
        rw [show g i-c-(g i₀-c)=g i-g i₀ by ring] at h
        exact (hInv i hiI i₀ hi₀I).trans ((mul_le_mul_of_nonneg_left (h.trans (add_le_add hiR hi₀R)) hH0).trans_eq (by ring))
      by_cases hsmall : 2*H*r≤1
      · exact (by exact_mod_cast Finset.card_le_card hsub : (I'.card:ℝ)≤(Y.filter fun i=>|x i-x i₀|≤2*H*r).card).trans
          (hProf _ _ hHr hsmall)
      · have h1 : 1≤K*(2*H*r)^τ := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (not_le.mp hsmall).le hτ)
        have hh : (I'.card:ℝ)≤Y.card := by exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans hI)
        exact hh.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Y.card))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE,Finset.card_empty,Nat.cast_zero]
      positivity
  apply (div_le_iff₀ hI0).mpr
  calc
    _ ≤ K*Y.card*(2*H*r)^τ := hcount
    _ = (K/ρ)*(2*H)^τ*r^τ*(ρ*(Y.card:ℝ)) := by rw [Real.mul_rpow (by positivity) hr0]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (by positivity)

end
end Falconer
