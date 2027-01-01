import Falconer.RenGraphCoherentMixedMaster
import Falconer.RenGraphIntermediateFailurePrep
import Falconer.RenIntermediatePaymentsValid
import Falconer.RenSliceMobiusFiniteLaw

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped Pointwise
variable {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- Entire actual failure-to-coherent-family reduction in Ren 3.7
with the fixed normalized payment formulas. All bad-projection,
tube, endpoint and scalar labels are the original graph labels.
No arithmetic growth theorem is used here. -/
theorem renGraph_intermediate_coherent_from_failure
    (d j : ℕ) (τ B x δ q : ℝ) (hd : 0<d) (hτ : 0<τ) (hB : 1≤B) (hx : 2≤x)
    (hδ : 0<δ)
    (U : RenGraphNetTube d) (o : Fin d→ℝ)
    (Y : Finset ℤ) (T : Finset (RenGraphNetTube d))
    (hY : Y.Nonempty) (hT : T.Nonempty)
    (hGeom : ∀ t∈T,t.canonical ∧t.chart=U.chart ∧∀ i,|t.sl δ i|≤1)
    (hYb : ∀ y∈Y,|o U.chart+δ*(y:ℝ)|≤B)
    (hYp : ∀ c r,δ≤r → r≤1 →
      ((Y.filter fun y:ℤ=>|o U.chart+δ*(y:ℝ)-c|≤r).card:ℝ)≤x*Y.card*r^τ)
    (hTsize : (δ^(-q))^2/x≤(T.card:ℝ)) :
    let p := renIntermediatePayments d j τ B x
    let a := fun y:ℤ=>o U.chart+δ*(y:ℝ)
    let π := fun y t=>U.productSliceAddr δ (a y) t
    let u := δ^(-q)
    δ≤p.sep → 4*δ≤p.sep →
    (∀ F⊆T,F.Nonempty → (1/x)*(Y.card:ℝ)<
      ((Y.filter fun y:ℤ=>y∈renProjectionBad F π (1/x) ⌊u*x⌋₊).card:ℝ)) →
    ∃ y₁∈Y,∃ y₂∈Y,p.sep < |a y₂-a y₁| ∧
      ∃ I⊆Y,(p.ρ^2/(4*x))*(Y.card:ℝ)≤I.card ∧
        (∀ y∈I,p.sep < |a y-a y₁| ∧ p.sep < |a y-a y₂|) ∧
      ∃ y₀∈I,∃ X Y' : Finset (Fin d→ℤ),∃ S₀⊆T,
        u^2/p.C₁≤(S₀.card:ℝ) ∧ (T.card:ℝ)≤u^2*p.Pair*x^4 ∧
        u/(p.C₁*x)≤(X.card:ℝ) ∧ u/(p.C₁*x)≤(Y'.card:ℝ) ∧
        (∀ t∈S₀,π y₁ t∈X ∧π y₂ t∈Y') ∧
        (∀ z∈X,∃ t∈T,π y₁ t=z) ∧ (∀ z∈Y',∃ t∈T,π y₂ t=z) ∧
        ∀ y∈I,(renBSGBallNum δ (renEndpointCorners δ X+
          renSliceMobiusRatio (a y₁) (a y₂) (a y) • renEndpointCorners δ Y'):ℝ)≤u*p.C₄ := by
  dsimp only
  let p := renIntermediatePayments d j τ B x
  let a := fun y:ℤ=>o U.chart+δ*(y:ℝ)
  let π := fun y t=>U.productSliceAddr δ (a y) t
  let u := δ^(-q)
  let L := u*x
  let α := 1/x
  have hp := renIntermediatePayments_valid d j τ B x hd hτ hB hx
  have hx0 : 0<x := by linarith
  have hu : 0<u := Real.rpow_pos_of_pos hδ _
  have hL : 0<L := mul_pos hu hx0
  have hα : 0<α := by unfold α; positivity
  have hLfloor : (⌊L⌋₊:ℝ)≤L := Nat.floor_le hL.le
  have hPair : 0<p.Pair := by linarith [hp.Pair_ge_one]
  have hC₀ : 0<p.C₀ := by linarith [hp.C0_ge_one]
  have hC₁ : 0<p.C₁ := by linarith [hp.C1_ge_one]
  have hM : 0<p.M := by linarith [hp.M_ge_one]
  have hK : 0<p.K := by linarith [hp.K_ge_one]
  have hD : 0<renSliceDilationCost d p.H := by unfold renSliceDilationCost; positivity
  intro hsepδ hsep4 hFail
  have hBall (c : ℝ) : ((Y.filter fun y:ℤ=>|a y-c|≤p.sep).card:ℝ)≤(α/4)*Y.card := by
    calc
      _ ≤ x*Y.card*p.sep^τ := hYp c _ hsepδ hp.sep_le_one
      _ = (x*p.sep^τ)*Y.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp.ball_small (Nat.cast_nonneg _)
  obtain ⟨y₁,hy₁,y₂,hy₂,hsep',S,hS,hSc,hSn,hInj,hX,hY',I₁,hI₁,hI₁c,hI₁n,hI₁sep,hBad⟩ :=
    renGraph_intermediate_failure_prepare U δ p.sep α α hδ hp.sep_pos hp.sep_le_one hsep4 hα hα o Y T hY hT
      hGeom ⌊L⌋₊ hBall hFail
  let X := S.image (π y₁)
  let Y' := S.image (π y₂)
  have hXL : (X.card:ℝ)≤L := (by exact_mod_cast hX : (X.card:ℝ)≤(⌊L⌋₊:ℝ)).trans hLfloor
  have hYL : (Y'.card:ℝ)≤L := (by exact_mod_cast hY' : (Y'.card:ℝ)≤(⌊L⌋₊:ℝ)).trans hLfloor
  have hSprod : (S.card:ℝ)≤(X.card:ℝ)*Y'.card := by
    have hc := Finset.card_image_of_injOn hInj
    have hsub : S.image (fun t=>(π y₁ t,π y₂ t))⊆X.product Y' := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
    exact_mod_cast (show S.card≤X.card*Y'.card by rw [←hc,←Finset.card_product]; exact Finset.card_le_card hsub)
  have hSupper : (S.card:ℝ)≤L^2 := hSprod.trans ((mul_le_mul hXL hYL (Nat.cast_nonneg _) hL.le).trans_eq (by ring))
  have hTupper : (T.card:ℝ)≤u^2*p.Pair*x^4 := by
    apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hα))
    calc
      _ ≤ p.Pair*S.card := hSc
      _ ≤ p.Pair*L^2 := mul_le_mul_of_nonneg_left hSupper hPair.le
      _ = _ := by unfold L α; field_simp <;> ring
  let N₀ := u^2/p.C₀
  have hN₀ : 0<N₀ := by unfold N₀; positivity
  have hSlo : N₀≤(S.card:ℝ) := by
    apply (le_of_mul_le_mul_left _ hPair)
    calc
      _ = α^2*(u^2/x) := by
        have hC₀def : p.C₀=x^3*p.Pair := rfl
        unfold N₀ α
        rw [hC₀def]
        field_simp <;> ring
      _ ≤ α^2*(T.card:ℝ) := mul_le_mul_of_nonneg_left hTsize (sq_nonneg _)
      _ ≤ _ := hSc
  let l := fun y:ℤ=>(a y₂-a y)/(a y₂-a y₁)
  have hba : a y₂-a y₁≠0 := abs_pos.mp (hp.sep_pos.trans hsep')
  have hba' : p.sep≤|a y₂-a y₁| := hsep'.le
  have hB0 : 0<B := by linarith
  have hHbound : 2*B/p.sep≤(p.H:ℝ) := (div_le_div_of_nonneg_right (by linarith) hp.sep_pos.le).trans hp.H_large
  have hl (y : ℤ) (hy : y∈I₁) : l y≠0 ∧ (1-l y)≠0 ∧ |l y|≤p.H ∧ |1-l y|≤p.H ∧
      |(l y)⁻¹|≤p.H ∧ |(1-l y)⁻¹|≤p.H ∧ |(1-l y)/l y|≤p.H ∧ |((1-l y)/l y)⁻¹|≤p.H := by
    have hyY := hI₁ hy
    obtain ⟨hya,hyb⟩ := hI₁sep y hy
    have hyb' : p.sep≤|a y₂-a y| := by rw [abs_sub_comm]; exact hyb.le
    have h₁ : a y₂-a y≠0 := abs_pos.mp (hp.sep_pos.trans_le hyb')
    have h₂ : a y-a y₁≠0 := abs_pos.mp (hp.sep_pos.trans hya)
    have hl₁ : 1-l y=(a y-a y₁)/(a y₂-a y₁) := by unfold l; field_simp <;> ring
    have hl₂ : (1-l y)/l y=renSliceMobiusRatio (a y₁) (a y₂) (a y) := by
      rw [hl₁]; unfold l renSliceMobiusRatio; field_simp
    have hba0 : |a y₂-a y₁|≤2*B := (abs_sub _ _).trans (by linarith [hYb y₁ hy₁,hYb y₂ hy₂])
    have hya0 : |a y-a y₁|≤2*B := (abs_sub _ _).trans (by linarith [hYb y hyY,hYb y₁ hy₁])
    have hyb0 : |a y₂-a y|≤2*B := (abs_sub _ _).trans (by linarith [hYb y hyY,hYb y₂ hy₂])
    have hratio := renSliceMobiusRatio_bounds (a y₁) (a y₂) (a y) B p.sep hB0 hp.sep_pos
      (hYb y₁ hy₁) (hYb y₂ hy₂) (hYb y hyY) hya.le hyb'
    have hdiv (r s : ℝ) (hr : |r|≤2*B) (hs : p.sep≤|s|) : |r/s|≤p.H := by
      rw [abs_div]
      exact ((div_le_div_of_nonneg_right hr (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hp.sep_pos hs)).trans hHbound
    exact ⟨div_ne_zero h₁ hba,by rw [hl₁]; exact div_ne_zero h₂ hba,
      hdiv _ _ hyb0 hba',by rw [hl₁]; exact hdiv _ _ hya0 hba',
      by unfold l; rw [inv_div]; exact hdiv _ _ hba0 hyb',
      by rw [hl₁,inv_div]; exact hdiv _ _ hba0 hya.le,
      by rw [hl₂]; exact hratio.2.1.trans hHbound,
      by rw [hl₂]; exact hratio.2.2.trans hHbound⟩
  have hParam (y : ℤ) : l y*a y₁+(1-l y)*a y₂=a y := by unfold l; field_simp <;> ring
  have hBad' (y : ℤ) (hy : y∈I₁) : ∃ F⊆S,α*(S.card:ℝ)≤F.card ∧
      ((F.image (U.productSliceAddr δ (l y*a y₁+(1-l y)*a y₂))).card:ℝ)≤L := by
    obtain ⟨F,hF,hFc,hFi⟩ := hBad y hy
    rw [hParam]
    exact ⟨F,hF,hFc,(by exact_mod_cast hFi : ((F.image (π y)).card:ℝ)≤(⌊L⌋₊:ℝ)).trans hLfloor⟩
  let L₀ := u/p.C₂
  have hL₀ : 0<L₀ := div_pos hu hp.C2_pos
  have hnDensity : L^2/p.K≤α*N₀/p.M := by
    have hC₀def : p.C₀=x^3*p.Pair := rfl
    calc
      _ ≤ L^2/(x^3*p.C₀*p.M) := div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) hp.K_density
      _ = _ := by unfold L α N₀; field_simp <;> ring
  have hnSum : p.W*L≤p.K*Real.sqrt (α*N₀/p.M) := by
    have he : α*N₀/p.M=u^2/(x*p.C₀*p.M) := by unfold α N₀; field_simp <;> ring
    rw [he,Real.sqrt_div (sq_nonneg u),Real.sqrt_sq hu.le]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (Real.sqrt_pos.2 (by positivity : 0<x*p.C₀*p.M))).mpr
    calc
      _ = u*(p.W*x*Real.sqrt (x*p.C₀*p.M)) := by unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp.K_sum hu.le |>.trans_eq (mul_comm _ _)
  have hEMin : α*N₀/p.M/(16*((2:ℝ)^d*p.K)^2)=u^2/p.C₁ := by
    have hC₁def : p.C₁=x*p.C₀*p.M*(16*((2:ℝ)^d*p.K)^2) := rfl
    rw [hC₁def]
    unfold α N₀
    field_simp <;> ring
  have hnRho : p.ρ*L^2≤α*N₀/p.M/(16*((2:ℝ)^d*p.K)^2) := by
    rw [hEMin,show p.ρ=1/(p.C₁*x^2) by rfl]
    unfold L
    exact (show 1/(p.C₁*x^2)*(u*x)^2=u^2/p.C₁ by field_simp [hC₁.ne',hx0.ne'] <;> ring).le
  have hnAnchor : (3:ℝ)^d*renSliceDilationCost d p.H*L₀*L≤(p.ρ^2/2)*N₀ := by
    have hC₂def : p.C₂=2*p.C₀*x*(3:ℝ)^d*renSliceDilationCost d p.H/p.ρ^2 := rfl
    unfold L₀ L N₀
    rw [hC₂def]
    apply le_of_eq
    field_simp [hp.rho_pos.ne',hC₀.ne',hD.ne',hx0.ne'] <;> ring
  obtain ⟨y₀,hy₀,I,hI,hy₀I,hIc,X₀,hX₀,Y₀,hY₀,S₀,hS₀,hS₀c,hEnd,hUniform⟩ :=
    RenGraphNetTube.product_slice_coherent_mixed U δ (a y₁) (a y₂) hδ S I₁ hI₁n hInj l p.H hl
      N₀ L α p.K p.ρ L₀ hN₀ hL hα hp.K_ge_one hp.rho_pos.le hp.rho_le_one hL₀ hSlo hXL hYL hBad'
      hnDensity hnSum hnRho hnAnchor
  have hS₀min : u^2/p.C₁≤(S₀.card:ℝ) := hEMin ▸ hS₀c
  have hS₀prod : (S₀.card:ℝ)≤(X₀.card:ℝ)*Y₀.card := by
    have hc := Finset.card_image_of_injOn (show Set.InjOn (fun t=>(π y₁ t,π y₂ t)) (S₀:Set _) from
      fun t ht s hs h=>hInj (hS₀ ht) (hS₀ hs) h)
    have hsub : S₀.image (fun t=>(π y₁ t,π y₂ t))⊆X₀.product Y₀ := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr (hEnd t ht)
    exact_mod_cast (show S₀.card≤X₀.card*Y₀.card by rw [←hc,←Finset.card_product]; exact Finset.card_le_card hsub)
  have hX₀L : (X₀.card:ℝ)≤L := (by exact_mod_cast Finset.card_le_card hX₀ : (X₀.card:ℝ)≤X.card).trans hXL
  have hY₀L : (Y₀.card:ℝ)≤L := (by exact_mod_cast Finset.card_le_card hY₀ : (Y₀.card:ℝ)≤Y'.card).trans hYL
  have hX₀lo : u/(p.C₁*x)≤(X₀.card:ℝ) := by
    apply (mul_le_mul_right hL).mp
    calc
      _ = u^2/p.C₁ := by unfold L; field_simp <;> ring
      _ ≤ _ := hS₀min.trans (hS₀prod.trans (mul_le_mul_of_nonneg_left hY₀L (Nat.cast_nonneg _)))
  have hY₀lo : u/(p.C₁*x)≤(Y₀.card:ℝ) := by
    apply (mul_le_mul_right hL).mp
    calc
      _ = u^2/p.C₁ := by unfold L; field_simp <;> ring
      _ ≤ _ := hS₀min.trans (hS₀prod.trans ((mul_le_mul_of_nonneg_right hX₀L (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)))
  have hIc' : (p.ρ^2/(4*x))*(Y.card:ℝ)≤I.card := by
    calc
      _ = (p.ρ^2/2)*((α/2)*(Y.card:ℝ)) := by unfold α; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hI₁c (by positivity)).trans hIc
  have hUcost : renSliceDilationCost d p.H*((2:ℝ)^d*4096*((2:ℝ)^d*p.K)^8*L)*((d:ℝ)+1)^d=u*p.C₃ := by
    change _=u*(renSliceDilationCost d p.H*((2:ℝ)^d*4096*((2:ℝ)^d*p.K)^8)*((d:ℝ)+1)^d*x)
    unfold L
    ring
  have hUniformCost : renSliceRuzsaCost d^8*(renSliceDilationCost d p.H)^3*renSliceDilationCost d 0^4*
      (u*p.C₃)^9/L₀^8=u*p.C₄ := by
    change _=u*(renSliceRuzsaCost d^8*(renSliceDilationCost d p.H)^3*renSliceDilationCost d 0^4*p.C₃^9*p.C₂^8)
    unfold L₀
    field_simp <;> ring
  refine ⟨y₁,hy₁,y₂,hy₂,hsep',I,hI.trans hI₁,hIc',fun y hy=>hI₁sep y (hI hy),
    y₀,hy₀I,X₀,Y₀,S₀,hS₀.trans hS,hS₀min,hTupper,hX₀lo,hY₀lo,hEnd,?_,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (hX₀ hz)
    exact ⟨t,hS ht,he⟩
  · intro z hz
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (hY₀ hz)
    exact ⟨t,hS ht,he⟩
  · intro y hy
    have hh := hUniform y hy
    have hl₂ : (1-l y)/l y=renSliceMobiusRatio (a y₁) (a y₂) (a y) := by
      have h := hl y (hI hy)
      unfold l renSliceMobiusRatio
      field_simp <;> ring
    rw [hl₂,hUcost,hUniformCost] at hh
    exact hh

end
end Falconer
