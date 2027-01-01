import Falconer.RenGraphRestrictedSliceMixed
import Falconer.RenGraphSharpPairPacking

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}

/-- A nonzero real dilation can merge only a fixed integer box of
canonical transverse endpoint addresses into any one occupied cell. -/
def renScaledEndpointAddr (δ l : ℝ) (z : Fin d→ℤ) : Fin d→ℤ :=
  renBSGAddr δ (fun i=>l*(δ*(z i:ℝ)))

theorem ren_scaled_endpoint_fibre_card
    (δ l : ℝ) (hδ : 0<δ) (hl : l≠0) (k : Fin d)
    (A : Finset (Fin d→ℤ)) (hA : ∀ z∈A,z k=0)
    (p : Fin d→ℤ) (hp : ∀ z∈A,renScaledEndpointAddr δ l z=p) :
    A.card≤(2*⌈1/|l|⌉₊+1)^(d-1) := by
  by_cases h : A.Nonempty
  · obtain ⟨z₀,hz₀⟩ := h
    apply RenGraphNetTube.index_box_card_fixed_chart k A z₀ ⌈1/|l|⌉₊
    · intro z hz
      exact (hA z hz).trans (hA z₀ hz₀).symm
    · intro z hz i
      let f := fun z : Fin d→ℤ=>fun i=>l*(δ*(z i:ℝ))
      have h1 := ((renBSGAddr_cell hδ (f z) p).mp (hp z hz)) i
      have h2 := ((renBSGAddr_cell hδ (f z₀) p).mp (hp z₀ hz₀)) i
      have hh : |f z i-f z₀ i|≤δ := by rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
      rw [show f z i-f z₀ i=δ*(l*((z i:ℝ)-(z₀ i:ℝ))) by dsimp [f]; ring,
        abs_mul,abs_mul,abs_of_pos hδ] at hh
      have hh' : |l| * |(z i:ℝ)-(z₀ i:ℝ)|≤1 := by
        apply le_of_mul_le_mul_left _ hδ
        simpa [mul_assoc] using hh
      exact ((le_div_iff₀ (abs_pos.mpr hl)).mpr (by linarith [mul_comm |l| |(z i:ℝ)-(z₀ i:ℝ)|])).trans (Nat.le_ceil _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact Nat.zero_le _

namespace RenGraphNetTube

/-- Scaling both original endpoint addresses by two nonzero
coefficients preserves the actual separated-pair population up to
the exact product of two one-endpoint lattice multiplicities. -/
theorem product_two_slice_scaled_pair_count
    (U : RenGraphNetTube d) (δ a b l μ : ℝ) (hδ : 0<δ) (hl : l≠0) (hμ : μ≠0)
    (S : Finset (RenGraphNetTube d))
    (hInj : Set.InjOn (fun t=>(U.productSliceAddr δ a t,U.productSliceAddr δ b t)) S) :
    S.card≤((2*⌈1/|l|⌉₊+1)^(d-1)*(2*⌈1/|μ|⌉₊+1)^(d-1))*
      (S.image (fun t=>(renScaledEndpointAddr δ l (U.productSliceAddr δ a t),
        renScaledEndpointAddr δ μ (U.productSliceAddr δ b t)))).card := by
  let f := fun t=>(U.productSliceAddr δ a t,U.productSliceAddr δ b t)
  let g := fun t=>(renScaledEndpointAddr δ l (U.productSliceAddr δ a t),
        renScaledEndpointAddr δ μ (U.productSliceAddr δ b t))
  let L₁ := (2*⌈1/|l|⌉₊+1)^(d-1)
  let L₂ := (2*⌈1/|μ|⌉₊+1)^(d-1)
  have hzero (t : RenGraphNetTube d) (c : ℝ) : U.productSliceAddr δ c t U.chart=0 := by simp [productSliceAddr,productSliceValue,renBSGAddr]
  have hFib (z : (Fin d→ℤ)×(Fin d→ℤ)) (hz : z∈S.image g) :
      (S.filter fun t=>g t=z).card≤L₁*L₂ := by
    let F := S.filter fun t=>g t=z
    let A := F.image fun t=>U.productSliceAddr δ a t
    let B := F.image fun t=>U.productSliceAddr δ b t
    have hA : A.card≤L₁ := ren_scaled_endpoint_fibre_card δ l hδ hl U.chart A
      (fun x hx=>by obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx; exact hzero t a)
      z.1 (fun x hx=>by obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx; exact congrArg Prod.fst (Finset.mem_filter.mp ht).2)
    have hB : B.card≤L₂ := ren_scaled_endpoint_fibre_card δ μ hδ hμ U.chart B
      (fun x hx=>by obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx; exact hzero t b)
      z.2 (fun x hx=>by obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx; exact congrArg Prod.snd (Finset.mem_filter.mp ht).2)
    have hsub : F.image f⊆A.product B := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
    have hcard : (F.image f).card=F.card := Finset.card_image_of_injOn (fun u hu v hv h=>
      hInj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 h)
    rw [←hcard]
    exact (Finset.card_le_card hsub).trans ((Finset.card_product A B).le.trans (Nat.mul_le_mul hA hB))
  change S.card≤(L₁*L₂)*(S.image g).card
  calc
    _ = ∑ z∈S.image g,(S.filter fun t=>g t=z).card := Finset.card_eq_sum_card_image g S
    _ ≤ ∑ _z∈S.image g,L₁*L₂ := Finset.sum_le_sum hFib
    _ = _ := by simp [Nat.mul_comm]

end RenGraphNetTube
end
end Falconer
