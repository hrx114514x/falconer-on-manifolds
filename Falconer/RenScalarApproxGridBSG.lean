import Falconer.RenScalarApproxAddEnergy

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem renLabelEnergy_pair_eq (a : ι→ℤ) (b : κ→ℤ)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    renLabelEnergy (fun p : ι×κ=>a p.1+b p.2) =
      renAddEnergy (Finset.univ.image a) (Finset.univ.image b) := by
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  let z := fun p : ι×κ=>a p.1+b p.2
  let e : (ι×κ) ↪ (ℤ×ℤ) := ⟨fun p=>(a p.1,b p.2),fun p q he=>
    Prod.ext (ha (congrArg Prod.fst he)) (hb (congrArg Prod.snd he))⟩
  have hmap : (Finset.univ : Finset (ι×κ)).map e=A.product B := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,_,hq⟩ := Finset.mem_map.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨q.1,Finset.mem_univ _,congrArg Prod.fst hq⟩,
        Finset.mem_image.mpr ⟨q.2,Finset.mem_univ _,congrArg Prod.snd hq⟩⟩
    · intro hp
      obtain ⟨hpA,hpB⟩ := Finset.mem_product.mp hp
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hpA
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hpB
      exact Finset.mem_map.mpr ⟨(i,j),Finset.mem_univ _,Prod.ext hi hj⟩
  have hlabel : Finset.univ.image z=renAddLabels A B := by
    unfold renAddLabels
    rw [←hmap,Finset.map_eq_image,Finset.image_image]
    rfl
  have hrep (k : ℤ) : renLabelRep z k=renAddRep A B k := by
    unfold renLabelRep renAddRep
    rw [←Finset.card_map (f:=e)]
    congr 1
    rw [←hmap]
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp hq).2⟩
    · intro hp
      obtain ⟨hp',hq⟩ := Finset.mem_filter.mp hp
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp'
      exact Finset.mem_map.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  change renLabelEnergy z=renAddEnergy A B
  unfold renLabelEnergy renAddEnergy
  rw [hlabel]
  apply Finset.sum_congr rfl
  intro k _
  rw [hrep k]

/-- Physical separated original samples give exact injective floor
labels, preserving approximate additive energy up to a controlled
width factor. This is an actual real-to-integer BSG adapter. -/
theorem renApproxAddEnergy_to_grid (x : ι→ℝ) (y : κ→ℝ) {h C : ℝ}
    (hh : 0<h) (hC : 0≤C)
    (hx : ∀i j,i≠j→h≤|x i-x j|)
    (hy : ∀i j,i≠j→h≤|y i-y j|) :
    renCollisionMass (fun _ : ι×κ=>1) (fun p=>x p.1+y p.2) (C*h) 0 ≤
      ((2*⌈2*(C+2)⌉+3).toNat:ℝ)*
        renAddEnergy (Finset.univ.image (fun i=>⌊x i/h⌋)) (Finset.univ.image (fun j=>⌊y j/h⌋)) := by
  have H := renFloor_addPair_approx_energy (fun p : ι×κ=>x p.1) (fun p=>y p.2) hh hC
  rw [renLabelEnergy_pair_eq _ _ (renFloor_injective_of_separated x hh hx)
    (renFloor_injective_of_separated y hh hy)] at H
  exact H

/-- Unconditional BSG engine for original approximate sum collisions
of separated real endpoints. The exact floor images have their true
cardinality; all selected integer labels trace to original points. -/
theorem renApproxAddEnergy_grid_BSG (x : ι→ℝ) (y : κ→ℝ) [Nonempty ι] [Nonempty κ] {h C K : ℝ}
    (hh : 0<h) (hC : 0≤C) (hK : 1≤K)
    (hx : ∀i j,i≠j→h≤|x i-x j|)
    (hy : ∀i j,i≠j→h≤|y i-y j|)
    (hE : (((Fintype.card ι:ℝ)*Fintype.card κ)^(3/2:ℝ))/K ≤
      renCollisionMass (fun _ : ι×κ=>1) (fun p=>x p.1+y p.2) (C*h) 0) :
    let A := Finset.univ.image (fun i=>⌊x i/h⌋)
    let B := Finset.univ.image (fun j=>⌊y j/h⌋)
    let D : ℝ := ((2*⌈2*(C+2)⌉+3).toNat:ℝ)
    ∃ A'⊆A, ∃ B'⊆B,
      (A.card:ℝ)/(16*(2*K*D)^2)≤A'.card ∧
      (B.card:ℝ)/(16*(2*K*D)^2)≤B'.card ∧
      (((A'.product B').image fun p=>p.1+p.2).card:ℝ)≤
        4096*(2*K*D)^8*Real.sqrt ((A.card:ℝ)*B.card) := by
  dsimp only
  let A := Finset.univ.image (fun i=>⌊x i/h⌋)
  let B := Finset.univ.image (fun j=>⌊y j/h⌋)
  let D : ℝ := ((2*⌈2*(C+2)⌉+3).toNat:ℝ)
  have hD : 1≤D := by
    dsimp [D]
    have H : (0:ℤ)≤⌈2*(C+2)⌉ := Int.ceil_nonneg (by linarith)
    exact_mod_cast (show 1≤(2*⌈2*(C+2)⌉+3).toNat by omega)
  have hAcard : A.card=Fintype.card ι := by
    unfold A
    rw [Finset.card_image_of_injective _ (renFloor_injective_of_separated x hh hx),Finset.card_univ]
  have hBcard : B.card=Fintype.card κ := by
    unfold B
    rw [Finset.card_image_of_injective _ (renFloor_injective_of_separated y hh hy),Finset.card_univ]
  have hA : A.Nonempty := by exact Finset.univ_nonempty.image _
  have hB : B.Nonempty := by exact Finset.univ_nonempty.image _
  have H := hE.trans (renApproxAddEnergy_to_grid x y hh hC hx hy)
  change _ ≤ D*renAddEnergy A B at H
  rw [←hAcard,←hBcard] at H
  have hKD : 1≤K*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hD)]
  have H' : ((A.card:ℝ)*B.card)^(3/2:ℝ)/(K*D)≤renAddEnergy A B := by
    rw [←div_div]
    apply (div_le_iff₀ (by linarith : 0<D)).mpr
    exact H.trans_eq (mul_comm _ _)
  obtain ⟨A',ha',B',hb',hA',hB',hS⟩ := renAddEnergy_BSG A B hKD hA hB H'
  change ∃ A'⊆A, ∃ B'⊆B,
      (A.card:ℝ)/(16*(2*K*D)^2)≤A'.card ∧
      (B.card:ℝ)/(16*(2*K*D)^2)≤B'.card ∧
      (((A'.product B').image fun p=>p.1+p.2).card:ℝ)≤
        4096*(2*K*D)^8*Real.sqrt ((A.card:ℝ)*B.card)
  rw [mul_assoc 2 K D]
  exact ⟨A',ha',B',hb',hA',hB',hS⟩

end
end Falconer
