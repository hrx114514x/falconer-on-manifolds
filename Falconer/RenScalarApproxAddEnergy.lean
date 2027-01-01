import Falconer.RenScalarAtomCollision
import Falconer.RenScalarAddEnergyPopular

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

def renLabelRep (z : ι→ℤ) (k : ℤ) :=
  (Finset.univ.filter (fun i=>z i=k)).card

def renLabelEnergy (z : ι→ℤ) : ℝ :=
  ∑k∈Finset.univ.image z,(renLabelRep z k:ℝ)^2

theorem renInt_half_collision_iff (a b : ℤ) :
    |(a:ℝ)-(b:ℝ)-0|≤1/2 ↔ a=b := by
  constructor
  · intro H
    rw [sub_zero,abs_le] at H
    have hu : a-b<1 := by exact_mod_cast (show (a:ℝ)-(b:ℝ)<(1:ℝ) by linarith [H.2])
    have hl : -1<a-b := by exact_mod_cast (show (-1:ℝ)<(a:ℝ)-(b:ℝ) by linarith [H.1])
    omega
  · rintro rfl
    norm_num

theorem renLabelEnergy_collision (z : ι→ℤ) :
    renCollisionMass (fun _ : ι=>1) (fun i=>(z i:ℝ)) (1/2) 0=renLabelEnergy z := by
  unfold renCollisionMass renLabelEnergy
  simp only [one_mul,renInt_half_collision_iff]
  have H (i : ι) : (∑j : ι,if z i=z j then (1:ℝ) else 0)=renLabelRep z (z i) := by
    unfold renLabelRep
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : z i=z j <;> simp [h,eq_comm]
  simp_rw [H]
  have HH : (∑i : ι,(renLabelRep z (z i):ℝ)) =
      ∑k∈Finset.univ.image z,∑i∈Finset.univ.filter (fun i=>z i=k),(renLabelRep z (z i):ℝ) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun i _=>mem_image_of_mem z (mem_univ i)) _
  rw [HH]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑i∈Finset.univ.filter (fun i=>z i=k),(renLabelRep z k:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by simp [renLabelRep,pow_two,nsmul_eq_mul]

/-- Exact integer-label energy controls all bounded-width approximate
collisions, using the original unnormalized counting law. -/
theorem renLabelEnergy_approx (z : ι→ℤ) {C : ℝ} (hC : 0≤C) :
    renCollisionMass (fun _ : ι=>1) (fun i=>(z i:ℝ)) C 0 ≤
      ((2*⌈2*C⌉+3).toNat:ℝ)*renLabelEnergy z := by
  have H := renCollisionMass_shift_bound (fun _ : ι=>1) (fun i=>(z i:ℝ)) (fun _=>zero_le_one)
    (h:=1/2) (by norm_num) (C:=2*C) (by positivity) 0
  rw [renLabelEnergy_collision,show 2*C*(1/2)=C by ring] at H
  exact H

/-- Floor rounding of two genuine original endpoint sums produces
one integer sum label; errors are bounded uniformly by two cells. -/
theorem renFloor_addPair_collision {h C a b a' b' : ℝ} (hh : 0<h)
    (H : |a+b-(a'+b')|≤C*h) :
    |((⌊a/h⌋+⌊b/h⌋:ℤ):ℝ)-((⌊a'/h⌋+⌊b'/h⌋:ℤ):ℝ)|≤C+2 := by
  have ha := Int.floor_le (a/h)
  have ha' := Int.lt_floor_add_one (a/h)
  have hb := Int.floor_le (b/h)
  have hb' := Int.lt_floor_add_one (b/h)
  have hc := Int.floor_le (a'/h)
  have hc' := Int.lt_floor_add_one (a'/h)
  have hd := Int.floor_le (b'/h)
  have hd' := Int.lt_floor_add_one (b'/h)
  have H' : |a/h+b/h-(a'/h+b'/h)|≤C := by
    rw [←add_div,←add_div,←sub_div,abs_div,abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr H
  push_cast
  rw [abs_le] at H' ⊢
  constructor <;> linarith [H'.1,H'.2]

theorem renFloor_addPair_approx_energy {κ : Type*} [Fintype κ]
    (a b : κ→ℝ) {h C : ℝ} (hh : 0<h) (hC : 0≤C) :
    renCollisionMass (fun _ : κ=>1) (fun i=>a i+b i) (C*h) 0 ≤
      ((2*⌈2*(C+2)⌉+3).toNat:ℝ)*renLabelEnergy (fun i=>⌊a i/h⌋+⌊b i/h⌋) := by
  let z := fun i=>⌊a i/h⌋+⌊b i/h⌋
  apply le_trans _ (renLabelEnergy_approx z (C:=C+2) (by linarith))
  unfold renCollisionMass
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [one_mul,sub_zero]
  by_cases H : |a i+b i-(a j+b j)|≤C*h
  · have H' : |(z i:ℝ)-(z j:ℝ)|≤C+2 := by
      simpa [z] using (renFloor_addPair_collision hh (by simpa using H))
    simp [H,H']
  · simp [H]
    split <;> norm_num

theorem renFloor_injective_of_separated (x : ι→ℝ) {h : ℝ} (hh : 0<h)
    (hsep : ∀i j,i≠j→h≤|x i-x j|) :
    Function.Injective (fun i=>⌊x i/h⌋ : ι→ℤ) := by
  intro i j he
  by_contra hne
  have H := TranslatedBinCollision.same_bin_distance hh
    (show x i∈TranslatedBinCollision.bin h ⌊x i/h⌋ from rfl)
    (show x j∈TranslatedBinCollision.bin h ⌊x i/h⌋ from he.symm)
  exact (not_lt_of_ge (hsep i j hne)) H

end
end Falconer
