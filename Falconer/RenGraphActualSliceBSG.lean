import Falconer.RenGraphScaledEndpointPair
import Falconer.RenBSGDiscreteTheorem

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
namespace RenGraphNetTube

/-- Ren 3.7 Claim 1 on the exact separated-pair original tube labels:
a small restricted third slice and high original edge density yield
two actual endpoint-cell subsets with a small FULL scaled sumset,
while retaining quantitatively many original tubes between them.
Both losses are explicit lattice occupancy and verified BSG costs. -/
theorem product_slice_actual_BSG
    (U : RenGraphNetTube d) (δ a b l K : ℝ) (hδ : 0<δ)
    (hl : l≠0) (hl' : 1-l≠0) (hK : 1≤K)
    (T F : Finset (RenGraphNetTube d)) (hF : F⊆T)
    (hInj : Set.InjOn (fun t=>(U.productSliceAddr δ a t,U.productSliceAddr δ b t)) T) :
    let X := T.image (U.productSliceAddr δ a)
    let Y := T.image (U.productSliceAddr δ b)
    let Z := F.image (U.productSliceAddr δ (l*a+(1-l)*b))
    let M : ℝ := ((2*⌈1/|l|⌉₊+1)^(d-1)*(2*⌈1/|1-l|⌉₊+1)^(d-1):ℕ)
    let H : ℝ := ((2*⌈|l|+|1-l|+2⌉₊+1)^(d-1):ℕ)
    (X.card:ℝ)*Y.card/K≤F.card/M →
    H*Z.card≤K*Real.sqrt ((F.card:ℝ)/M) →
    ∃ X'⊆X,∃ Y'⊆Y,∃ F'⊆F,
      (F.card:ℝ)/M/(16*((2:ℝ)^d*K)^2)≤F'.card ∧
      (∀ t∈F',U.productSliceAddr δ a t∈X' ∧ U.productSliceAddr δ b t∈Y') ∧
      (((X'.product Y').image (fun p=>renBSGAddr δ (fun i=>l*(δ*(p.1 i:ℝ))+(1-l)*(δ*(p.2 i:ℝ))))).card:ℝ)≤
        (2:ℝ)^d*4096*((2:ℝ)^d*K)^8*Real.sqrt ((X.card:ℝ)*Y.card) := by
  dsimp only
  let X := T.image (U.productSliceAddr δ a)
  let Y := T.image (U.productSliceAddr δ b)
  let Z := F.image (U.productSliceAddr δ (l*a+(1-l)*b))
  let M : ℝ := ((2*⌈1/|l|⌉₊+1)^(d-1)*(2*⌈1/|1-l|⌉₊+1)^(d-1):ℕ)
  let H : ℝ := ((2*⌈|l|+|1-l|+2⌉₊+1)^(d-1):ℕ)
  intro hDensity hSum
  let f := fun z : Fin d→ℤ=>fun i=>l*(δ*(z i:ℝ))
  let g := fun z : Fin d→ℤ=>fun i=>(1-l)*(δ*(z i:ℝ))
  let A := f '' (X:Set (Fin d→ℤ))
  let B := g '' (Y:Set (Fin d→ℤ))
  let R := fun x y : Fin d→ℝ=>∃ t∈F,x=f (U.productSliceAddr δ a t) ∧ y=g (U.productSliceAddr δ b t)
  let P := X.image (renScaledEndpointAddr δ l)
  let Q := Y.image (renScaledEndpointAddr δ (1-l))
  let S := F.image (fun t=>renBSGAddr δ (U.productSliceMixedCorner δ a b l t))
  let π := fun t=>(renScaledEndpointAddr δ l (U.productSliceAddr δ a t),renScaledEndpointAddr δ (1-l) (U.productSliceAddr δ b t))
  have hP : renBSGAddr δ '' A=(P:Set (Fin d→ℤ)) := by
    ext p
    simp [A,P,f,renScaledEndpointAddr,Set.image_image]
  have hQ : renBSGAddr δ '' B=(Q:Set (Fin d→ℤ)) := by
    ext p
    simp [B,Q,g,renScaledEndpointAddr,Set.image_image]
  have hxT (t : RenGraphNetTube d) (ht : t∈F) : U.productSliceAddr δ a t∈X := Finset.mem_image_of_mem _ (hF ht)
  have hyT (t : RenGraphNetTube d) (ht : t∈F) : U.productSliceAddr δ b t∈Y := Finset.mem_image_of_mem _ (hF ht)
  have hE : renBSGCellGraph δ A B R P Q=F.image π := by
    ext p
    rw [renBSGCellGraph_mem]
    constructor
    · rintro ⟨_,x,hx,y,hy,hr,hpx,hpy⟩
      obtain ⟨t,ht,rfl,rfl⟩ := hr
      exact Finset.mem_image.mpr ⟨t,ht,Prod.ext hpx hpy⟩
    · rintro h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      refine ⟨⟨Finset.mem_image_of_mem _ (hxT t ht),Finset.mem_image_of_mem _ (hyT t ht)⟩,
        f (U.productSliceAddr δ a t),⟨_,hxT t ht,rfl⟩,g (U.productSliceAddr δ b t),⟨_,hyT t ht,rfl⟩,
        ⟨t,ht,rfl,rfl⟩,rfl,rfl⟩
  have hM : 0<M := by unfold M; positivity
  have hπ : (F.card:ℝ)≤M*(F.image π).card := by
    dsimp [M,π]
    exact_mod_cast product_two_slice_scaled_pair_count U δ a b l (1-l) hδ hl hl' F
      (fun t ht s hs h=>hInj (hF ht) (hF hs) h)
  have hπ' : (F.card:ℝ)/M≤(F.image π).card := (div_le_iff₀ hM).mpr (by linarith [mul_comm M ((F.image π).card:ℝ)])
  have hPQ : (F.image π).card≤P.card*Q.card := by
    rw [←Finset.card_product]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hxT t ht),Finset.mem_image_of_mem _ (hyT t ht)⟩
  have hPQ' : (F.card:ℝ)/M≤(P.card:ℝ)*Q.card := hπ'.trans (by exact_mod_cast hPQ)
  have hPQup : (P.card:ℝ)*Q.card≤(X.card:ℝ)*Y.card := by
    exact_mod_cast Nat.mul_le_mul (show P.card≤X.card from Finset.card_image_le) (show Q.card≤Y.card from Finset.card_image_le)
  have hedge : (P.card:ℝ)*Q.card/K≤(renBSGCellGraph δ A B R P Q).card := by
    rw [hE]
    exact ((div_le_div_of_nonneg_right hPQup (by linarith : 0≤K)).trans hDensity).trans hπ'
  have hSc : (S.card:ℝ)≤H*Z.card := by
    dsimp [S,H,Z]
    exact_mod_cast productSliceRestrictedMixedCount U δ a b l hδ F
  have hSsmall : (S.card:ℝ)≤K*Real.sqrt ((P.card:ℝ)*Q.card) :=
    hSc.trans (hSum.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPQ') (by linarith)))
  have hS : ∀ x∈A,∀ y∈B,R x y → renBSGAddr δ (x+y)∈S := by
    intro x hx y hy hr
    obtain ⟨t,ht,rfl,rfl⟩ := hr
    exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  obtain ⟨P',hP',Q',hQ',_,_,_,_,hE',S',hS'c,hS'set⟩ :=
    renBSG_discrete_occupied δ A B R P Q S hP hQ hK hedge hSsmall hS
  let X' := X.filter fun z=>renScaledEndpointAddr δ l z∈P'
  let Y' := Y.filter fun z=>renScaledEndpointAddr δ (1-l) z∈Q'
  let F' := F.filter fun t=>U.productSliceAddr δ a t∈X' ∧ U.productSliceAddr δ b t∈Y'
  have hE'sub : renBSGCellGraph δ (renBSGLift δ A P') (renBSGLift δ B Q') R P' Q'⊆F'.image π := by
    intro p hp
    obtain ⟨⟨hpP,hpQ⟩,x,hx,y,hy,hr,hpx,hpy⟩ := (renBSGCellGraph_mem δ (renBSGLift δ A P') (renBSGLift δ B Q') R P' Q' p).mp hp
    obtain ⟨t,ht,rfl,rfl⟩ := hr
    have hx' : U.productSliceAddr δ a t∈X' := Finset.mem_filter.mpr ⟨hxT t ht,by rwa [←hpx] at hpP⟩
    have hy' : U.productSliceAddr δ b t∈Y' := Finset.mem_filter.mpr ⟨hyT t ht,by rwa [←hpy] at hpQ⟩
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hx',hy'⟩,Prod.ext hpx hpy⟩
  have hF' : (F.card:ℝ)/M/(16*((2:ℝ)^d*K)^2)≤F'.card := by
    calc
      _ ≤ (P.card:ℝ)*Q.card/(16*((2:ℝ)^d*K)^2) := div_le_div_of_nonneg_right hPQ' (by positivity)
      _ ≤ _ := hE'
      _ ≤ ((F'.image π).card:ℝ) := by exact_mod_cast Finset.card_le_card hE'sub
      _ ≤ _ := by exact_mod_cast Finset.card_image_le
  refine ⟨X',Finset.filter_subset _ _,Y',Finset.filter_subset _ _,F',Finset.filter_subset _ _,hF',
    fun t ht=>(Finset.mem_filter.mp ht).2,?_⟩
  have hFull : (X'.product Y').image (fun p=>renBSGAddr δ (fun i=>l*(δ*(p.1 i:ℝ))+(1-l)*(δ*(p.2 i:ℝ))))⊆S' := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpx,hpy⟩ := Finset.mem_product.mp hp
    have hx : f p.1∈renBSGLift δ A P' := ⟨⟨_,(Finset.mem_filter.mp hpx).1,rfl⟩,(Finset.mem_filter.mp hpx).2⟩
    have hy : g p.2∈renBSGLift δ B Q' := ⟨⟨_,(Finset.mem_filter.mp hpy).1,rfl⟩,(Finset.mem_filter.mp hpy).2⟩
    rw [←Finset.mem_coe,hS'set]
    exact ⟨f p.1,hx,g p.2,hy,rfl⟩
  exact ((by exact_mod_cast Finset.card_le_card hFull : (_:ℝ)≤(S'.card:ℝ)).trans hS'c).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPQup) (by positivity))

end RenGraphNetTube
end
end Falconer
