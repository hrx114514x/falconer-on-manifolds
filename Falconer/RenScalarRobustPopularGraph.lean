import Falconer.RenScalarRealBSG
import Falconer.RenScalarDyadicGood

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 1000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The high-energy popular graph, before BSG, consists of genuine
original endpoint pairs. Its projection has an actual real covering
number, not merely an integer label count. This is the precise
finite graph input for robust (all-large-subsets) projection theorems. -/
theorem renApproxAddEnergy_real_popularGraph (x : ι→ℝ) (y : κ→ℝ) [Nonempty ι] [Nonempty κ]
    {h r C K : ℝ} (hh : 0<h) (hr : 2*h≤r) (hC : 0≤C) (hK : 1≤K)
    (hx : ∀i j,i≠j→h≤|x i-x j|)
    (hy : ∀i j,i≠j→h≤|y i-y j|)
    (hE : (((Fintype.card ι:ℝ)*Fintype.card κ)^(3/2:ℝ))/K ≤
      renCollisionMass (fun _ : ι×κ=>1) (fun p=>x p.1+y p.2) (C*h) 0) :
    let D : ℝ := ((2*⌈2*(C+2)⌉+3).toNat:ℝ)
    ∃ G : Finset (ι×κ),
      (Fintype.card ι:ℝ)*Fintype.card κ/(2*K*D)≤G.card ∧
      (renBSGBallNum r (G.image (fun p=>x p.1+y p.2):Set ℝ):ℝ)≤
        2*K*D*Real.sqrt ((Fintype.card ι:ℝ)*Fintype.card κ) := by
  dsimp only
  let a := fun i : ι=>⌊x i/h⌋
  let b := fun j : κ=>⌊y j/h⌋
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  let D : ℝ := ((2*⌈2*(C+2)⌉+3).toNat:ℝ)
  have hD : 1≤D := by
    dsimp [D]
    have H : (0:ℤ)≤⌈2*(C+2)⌉ := Int.ceil_nonneg (by linarith)
    exact_mod_cast (show 1≤(2*⌈2*(C+2)⌉+3).toNat by omega)
  have ha := renFloor_injective_of_separated x hh hx
  have hb := renFloor_injective_of_separated y hh hy
  have hAcard : A.card=Fintype.card ι := by
    unfold A a
    rw [Finset.card_image_of_injective _ ha,Finset.card_univ]
  have hBcard : B.card=Fintype.card κ := by
    unfold B b
    rw [Finset.card_image_of_injective _ hb,Finset.card_univ]
  have hA : A.Nonempty := Finset.univ_nonempty.image _
  have hB : B.Nonempty := Finset.univ_nonempty.image _
  have H := hE.trans (renApproxAddEnergy_to_grid x y hh hC hx hy)
  change _ ≤ D*renAddEnergy A B at H
  rw [←hAcard,←hBcard] at H
  have hKD : 1≤K*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hD)]
  have H' : ((A.card:ℝ)*B.card)^(3/2:ℝ)/(K*D)≤renAddEnergy A B := by
    rw [←div_div]
    apply (div_le_iff₀ (by linarith : 0<D)).mpr
    exact H.trans_eq (mul_comm _ _)
  obtain ⟨P,hPedge,hPcard⟩ := renAddEnergy_popular A B hKD hA hB H'
  let G := Finset.univ.filter (fun p : ι×κ=>a p.1+b p.2∈P)
  let E := bsgEdges A B (fun i j=>i+j∈P)
  have hGimage : G.image (fun p=>(a p.1,b p.2))=E := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨q.1,mem_univ _,rfl⟩,
        mem_image.mpr ⟨q.2,mem_univ _,rfl⟩⟩,(mem_filter.mp hq).2⟩
    · intro hp
      obtain ⟨hpAB,hpP⟩ := mem_filter.mp hp
      obtain ⟨hpA,hpB⟩ := mem_product.mp hpAB
      obtain ⟨i,_,hi⟩ := mem_image.mp hpA
      obtain ⟨j,_,hj⟩ := mem_image.mp hpB
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,by change a i+b j∈P; rwa [hi,hj]⟩,Prod.ext hi hj⟩
  have hGcard : G.card=E.card := calc
    _ = (G.image (fun p=>(a p.1,b p.2))).card :=
      (Finset.card_image_of_injective _ (fun _ _ he=>Prod.ext
        (ha (congrArg Prod.fst he)) (hb (congrArg Prod.snd he)))).symm
    _ = _ := by rw [hGimage]
  refine ⟨G,?_,?_⟩
  · rw [←hAcard,←hBcard,hGcard,mul_assoc]
    exact hPedge
  · let S := G.image (fun p=>x p.1+y p.2)
    let Q := P.image (fun k : ℤ=>h*(k:ℝ))
    have hCov : renBSGFiniteBallCover r (S:Set ℝ) Q := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      let k := a p.1+b p.2
      have hk : k∈P := (mem_filter.mp hp).2
      refine ⟨h*(k:ℝ),mem_image.mpr ⟨k,hk,rfl⟩,?_⟩
      have ha0 := (le_div_iff₀ hh).mp (Int.floor_le (x p.1/h))
      have ha1 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x p.1/h))
      have hb0 := (le_div_iff₀ hh).mp (Int.floor_le (y p.2/h))
      have hb1 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (y p.2/h))
      rw [Real.dist_eq]
      dsimp [k,a,b]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have H : (renBSGBallNum r (S:Set ℝ):ℝ)≤P.card := by
      exact_mod_cast (renBSGBallNum_le r _ Q hCov).trans Finset.card_image_le
    rw [←hAcard,←hBcard,mul_assoc]
    exact H.trans (by simpa only [mul_assoc] using hPcard)

end
end Falconer
