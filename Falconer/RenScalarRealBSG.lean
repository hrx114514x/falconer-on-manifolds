import Falconer.RenScalarApproxGridBSG
import Falconer.RenBSGBallTheorem

namespace Falconer
noncomputable section
open Finset Set Metric
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem renFloor_pullback_image (x : ι→ℝ) (h : ℝ) (A : Finset ℤ)
    (hA : A⊆Finset.univ.image (fun i=>⌊x i/h⌋)) :
    (Finset.univ.filter (fun i=>⌊x i/h⌋∈A)).image (fun i=>⌊x i/h⌋)=A := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hA ha)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩

theorem renFloor_pullback_card (x : ι→ℝ) {h : ℝ} (hh : 0<h)
    (hx : ∀i j,i≠j→h≤|x i-x j|)
    (A : Finset ℤ) (hA : A⊆Finset.univ.image (fun i=>⌊x i/h⌋)) :
    (Finset.univ.filter (fun i=>⌊x i/h⌋∈A)).card=A.card := by
  calc
    _ = ((Finset.univ.filter (fun i=>⌊x i/h⌋∈A)).image (fun i=>⌊x i/h⌋)).card :=
      (Finset.card_image_of_injective _ (renFloor_injective_of_separated x hh hx)).symm
    _ = _ := congrArg Finset.card (renFloor_pullback_image x h A hA)

/-- An integer sumset gives a genuine covering of the original real
sumset, with no new endpoint samples. Width is at most two floor cells. -/
theorem renFloor_pullback_sumcover (x : ι→ℝ) (y : κ→ℝ)
    {h r : ℝ} (hh : 0<h) (hr : 2*h≤r) (A B : Finset ℤ) :
    let I := Finset.univ.filter (fun i=>⌊x i/h⌋∈A)
    let J := Finset.univ.filter (fun j=>⌊y j/h⌋∈B)
    renBSGBallNum r ((I.image x:Set ℝ)+(J.image y:Set ℝ)) ≤
      ((A.product B).image (fun p=>p.1+p.2)).card := by
  dsimp only
  let I := Finset.univ.filter (fun i=>⌊x i/h⌋∈A)
  let J := Finset.univ.filter (fun j=>⌊y j/h⌋∈B)
  let P := ((A.product B).image fun p=>p.1+p.2).image (fun k : ℤ=>h*(k:ℝ))
  have hP : renBSGFiniteBallCover r ((I.image x:Set ℝ)+(J.image y:Set ℝ)) P := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    let k : ℤ := ⌊x i/h⌋+⌊y j/h⌋
    refine ⟨h*(k:ℝ),mem_image.mpr ⟨k,mem_image.mpr ⟨(⌊x i/h⌋,⌊y j/h⌋),
      mem_product.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩,rfl⟩,rfl⟩,?_⟩
    have ha0 := (le_div_iff₀ hh).mp (Int.floor_le (x i/h))
    have ha1 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x i/h))
    have hb0 := (le_div_iff₀ hh).mp (Int.floor_le (y j/h))
    have hb1 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (y j/h))
    rw [Real.dist_eq]
    dsimp [k]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  apply (renBSGBallNum_le r _ P hP).trans
  unfold P
  exact Finset.card_image_le

/-- High approximate additive energy of separated original reals
produces large subsets of original index sets and a genuine small
covering number of their real sumset. -/
theorem renApproxAddEnergy_realBSG (x : ι→ℝ) (y : κ→ℝ) [Nonempty ι] [Nonempty κ]
    {h r C K : ℝ} (hh : 0<h) (hr : 2*h≤r) (hC : 0≤C) (hK : 1≤K)
    (hx : ∀i j,i≠j→h≤|x i-x j|)
    (hy : ∀i j,i≠j→h≤|y i-y j|)
    (hE : (((Fintype.card ι:ℝ)*Fintype.card κ)^(3/2:ℝ))/K ≤
      renCollisionMass (fun _ : ι×κ=>1) (fun p=>x p.1+y p.2) (C*h) 0) :
    let D : ℝ := ((2*⌈2*(C+2)⌉+3).toNat:ℝ)
    ∃ I : Finset ι, ∃ J : Finset κ,
      (Fintype.card ι:ℝ)/(16*(2*K*D)^2)≤I.card ∧
      (Fintype.card κ:ℝ)/(16*(2*K*D)^2)≤J.card ∧
      (renBSGBallNum r ((I.image x:Set ℝ)+(J.image y:Set ℝ)):ℝ)≤
        4096*(2*K*D)^8*Real.sqrt ((Fintype.card ι:ℝ)*Fintype.card κ) := by
  dsimp only
  let A := Finset.univ.image (fun i=>⌊x i/h⌋)
  let B := Finset.univ.image (fun j=>⌊y j/h⌋)
  let D : ℝ := ((2*⌈2*(C+2)⌉+3).toNat:ℝ)
  have hAcard : A.card=Fintype.card ι := by
    unfold A
    rw [Finset.card_image_of_injective _ (renFloor_injective_of_separated x hh hx),Finset.card_univ]
  have hBcard : B.card=Fintype.card κ := by
    unfold B
    rw [Finset.card_image_of_injective _ (renFloor_injective_of_separated y hh hy),Finset.card_univ]
  obtain ⟨A',hA',B',hB',ha,hb,hS⟩ := renApproxAddEnergy_grid_BSG x y hh hC hK hx hy hE
  let I := Finset.univ.filter (fun i=>⌊x i/h⌋∈A')
  let J := Finset.univ.filter (fun j=>⌊y j/h⌋∈B')
  refine ⟨I,J,?_,?_,?_⟩
  · change (Fintype.card ι:ℝ)/(16*(2*K*D)^2)≤_
    rw [renFloor_pullback_card x hh hx A' hA',←hAcard]
    exact ha
  · change (Fintype.card κ:ℝ)/(16*(2*K*D)^2)≤_
    rw [renFloor_pullback_card y hh hy B' hB',←hBcard]
    exact hb
  · have H := renFloor_pullback_sumcover x y hh hr A' B'
    have H' : (renBSGBallNum r ((I.image x:Set ℝ)+(J.image y:Set ℝ)):ℝ)≤
        ((A'.product B').image (fun p=>p.1+p.2)).card := by exact_mod_cast H
    change _ ≤ 4096*(2*K*D)^8*Real.sqrt ((Fintype.card ι:ℝ)*Fintype.card κ)
    rw [←hAcard,←hBcard]
    exact H'.trans hS

end
end Falconer
