import Falconer.RenGraphActualSliceBSG
import Falconer.RenEndpointUniformMixed

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped Pointwise
variable {d : ℕ} {ι : Type*} [DecidableEq ι]
namespace RenGraphNetTube

set_option maxHeartbeats 1600000 in
/-- Actual coherent mixed family after all original per-slice BSG
selections. The only hypotheses are the verified two-endpoint
original bad-slice preparation and explicit numerical payments. -/
theorem product_slice_coherent_mixed
    (U : RenGraphNetTube d) (δ a b : ℝ) (hδ : 0<δ)
    (S : Finset (RenGraphNetTube d)) (I : Finset ι) (hI : I.Nonempty)
    (hInj : Set.InjOn (fun t=>(U.productSliceAddr δ a t,U.productSliceAddr δ b t)) S)
    (l : ι→ℝ) (H : ℕ)
    (hl : ∀ i∈I,l i≠0 ∧ (1-l i)≠0 ∧ |l i|≤H ∧ |1-l i|≤H ∧
      |(l i)⁻¹|≤H ∧ |(1-l i)⁻¹|≤H ∧ |(1-l i)/l i|≤H ∧ |((1-l i)/l i)⁻¹|≤H)
    (N₀ L α K ρ L₀ : ℝ) (hN₀ : 0<N₀) (hL : 0<L) (hα : 0<α) (hK : 1≤K)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (hL₀ : 0<L₀)
    (hS : N₀≤(S.card:ℝ))
    (hX : ((S.image (U.productSliceAddr δ a)).card:ℝ)≤L)
    (hY : ((S.image (U.productSliceAddr δ b)).card:ℝ)≤L)
    (hBad : ∀ i∈I,∃ F⊆S,α*(S.card:ℝ)≤F.card ∧
      ((F.image (U.productSliceAddr δ (l i*a+(1-l i)*b))).card:ℝ)≤L) :
    let X := S.image (U.productSliceAddr δ a)
    let Y := S.image (U.productSliceAddr δ b)
    let M : ℝ := ((2*H+1)^(d-1)*(2*H+1)^(d-1):ℕ)
    let W : ℝ := ((2*(2*H+2)+1)^(d-1):ℕ)
    let D := renSliceDilationCost d H
    let K' := (2:ℝ)^d*K
    let Gmin := α*N₀/M
    let EMin := Gmin/(16*K'^2)
    let Vmax := (2:ℝ)^d*4096*K'^8*L
    let Umax := D*Vmax*((d:ℝ)+1)^d
    L^2/K≤Gmin →
    W*L≤K*Real.sqrt Gmin →
    ρ*L^2≤EMin →
    (3:ℝ)^d*D*L₀*L≤(ρ^2/2)*N₀ →
    ∃ i₀∈I,∃ I'⊆I,i₀∈I' ∧ (ρ^2/2)*(I.card:ℝ)≤I'.card ∧
      ∃ X₀⊆X,∃ Y₀⊆Y,∃ S₀⊆S,EMin≤(S₀.card:ℝ) ∧
        (∀ t∈S₀,U.productSliceAddr δ a t∈X₀ ∧ U.productSliceAddr δ b t∈Y₀) ∧
        ∀ i∈I',(renBSGBallNum δ (renEndpointCorners δ X₀+((1-l i)/l i) • renEndpointCorners δ Y₀):ℝ)≤
          renSliceRuzsaCost d^8*D^3*renSliceDilationCost d 0^4*Umax^9/L₀^8 := by
  dsimp only
  let X := S.image (U.productSliceAddr δ a)
  let Y := S.image (U.productSliceAddr δ b)
  let M : ℝ := ((2*H+1)^(d-1)*(2*H+1)^(d-1):ℕ)
  let W : ℝ := ((2*(2*H+2)+1)^(d-1):ℕ)
  let D := renSliceDilationCost d H
  let K' := (2:ℝ)^d*K
  let Gmin := α*N₀/M
  let EMin := Gmin/(16*K'^2)
  let Vmax := (2:ℝ)^d*4096*K'^8*L
  let Umax := D*Vmax*((d:ℝ)+1)^d
  intro hDensity hSum hRho hAnchor
  have hK0 : 0<K := by linarith
  have hM : 0<M := by unfold M; positivity
  have hW : 0≤W := by unfold W; positivity
  have hD : 0≤D := renSliceDilationCost_nonneg _ _
  have hD1 : 1≤D := by unfold D renSliceDilationCost; exact_mod_cast (by positivity : 0<(2*(H+1)+7)^d*(d+1)^d)
  have hGmin : 0<Gmin := by unfold Gmin; positivity
  have hK' : 0<K' := by unfold K'; positivity
  have hEMin : 0<EMin := by unfold EMin; positivity
  have hVmax : 0≤Vmax := by unfold Vmax; positivity
  have hUmax : 0≤Umax := by unfold Umax; positivity
  have hSn : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hN₀.trans_le hS)
  have hXn : X.Nonempty := hSn.image _
  have hYn : Y.Nonempty := hSn.image _
  have hXY : (S.card:ℝ)≤(X.card:ℝ)*Y.card := by
    have hinj := Finset.card_image_of_injOn hInj
    have hs : S.image (fun t=>(U.productSliceAddr δ a t,U.productSliceAddr δ b t))⊆X.product Y := by
      intro p hp
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
    exact_mod_cast (show S.card≤X.card*Y.card by rw [←hinj,←Finset.card_product]; exact Finset.card_le_card hs)
  have hXlo : N₀/L≤(X.card:ℝ) := (div_le_iff₀ hL).mpr
    (hS.trans (hXY.trans (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _))))
  have hYlo : N₀/L≤(Y.card:ℝ) := (div_le_iff₀ hL).mpr
    (hS.trans (hXY.trans ((mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))))
  have hLocal (i : ι) (hi : i∈I) :
      ∃ X'⊆X,∃ Y'⊆Y,∃ S'⊆S, EMin≤(S'.card:ℝ) ∧
        (∀ t∈S',U.productSliceAddr δ a t∈X' ∧ U.productSliceAddr δ b t∈Y') ∧
        ((((X'.product Y').image (fun p=>renBSGAddr δ (fun j=>l i*(δ*(p.1 j:ℝ))+(1-l i)*(δ*(p.2 j:ℝ))))).card:ℝ)≤Vmax) := by
    obtain ⟨F,hF,hFsize,hFimg⟩ := hBad i hi
    obtain ⟨hl₀,hl₁,hla,hmu,hli,hmi,_,_⟩ := hl i hi
    let Mi : ℝ := ((2*⌈1/|l i|⌉₊+1)^(d-1)*(2*⌈1/|1-l i|⌉₊+1)^(d-1):ℕ)
    let Wi : ℝ := ((2*⌈|l i|+|1-l i|+2⌉₊+1)^(d-1):ℕ)
    have hMi : 0<Mi := by unfold Mi; positivity
    have hMiM : Mi≤M := by
      have h₁ : ⌈1/|l i|⌉₊≤H := Nat.ceil_le.mpr (by simpa [one_div,abs_inv] using hli)
      have h₂ : ⌈1/|1-l i|⌉₊≤H := Nat.ceil_le.mpr (by simpa [one_div,abs_inv] using hmi)
      have hA : (2*⌈1/|l i|⌉₊+1)^(d-1)≤(2*H+1)^(d-1) := Nat.pow_le_pow_left (show 2*⌈1/|l i|⌉₊+1≤2*H+1 by omega) _
      have hB : (2*⌈1/|1-l i|⌉₊+1)^(d-1)≤(2*H+1)^(d-1) := Nat.pow_le_pow_left (show 2*⌈1/|1-l i|⌉₊+1≤2*H+1 by omega) _
      unfold Mi M
      exact_mod_cast Nat.mul_le_mul hA hB
    have hWiW : Wi≤W := by
      have h₁ : ⌈|l i|+|1-l i|+2⌉₊≤2*H+2 := Nat.ceil_le.mpr (by push_cast; linarith)
      unfold Wi W
      exact_mod_cast (Nat.pow_le_pow_left (by omega) (d-1) :
        (2*⌈|l i|+|1-l i|+2⌉₊+1)^(d-1)≤(2*(2*H+2)+1)^(d-1))
    have hGi : Gmin≤(F.card:ℝ)/Mi := by
      exact (div_le_div_of_nonneg_left (by positivity : 0≤α*N₀) hMi hMiM).trans
        (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hS hα.le).trans hFsize) hMi.le)
    have hLdens : (X.card:ℝ)*Y.card/K≤(F.card:ℝ)/Mi :=
      ((div_le_div_of_nonneg_right ((mul_le_mul hX hY (Nat.cast_nonneg _) hL.le).trans_eq (by ring)) hK0.le).trans hDensity).trans hGi
    have hLsum : Wi*((F.image (U.productSliceAddr δ (l i*a+(1-l i)*b))).card:ℝ)≤K*Real.sqrt ((F.card:ℝ)/Mi) :=
      ((mul_le_mul hWiW hFimg (Nat.cast_nonneg _) hW).trans hSum).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGi) hK0.le)
    obtain ⟨X',hX',Y',hY',F',hF',hF'c,hEnd,hMixed⟩ := product_slice_actual_BSG U δ a b (l i) K hδ hl₀ hl₁ hK S F hF hInj hLdens hLsum
    refine ⟨X',hX',Y',hY',F',hF'.trans hF,?_,hEnd,?_⟩
    · exact (div_le_div_of_nonneg_right hGi (by positivity : 0≤16*K'^2)).trans hF'c
    · exact hMixed.trans (by
        have hXYup : (X.card:ℝ)*Y.card≤L*L := mul_le_mul hX hY (Nat.cast_nonneg _) hL.le
        have hSqrt := Real.sqrt_le_sqrt hXYup
        rw [←pow_two,Real.sqrt_sq hL.le] at hSqrt
        exact mul_le_mul_of_nonneg_left hSqrt (by positivity))
  have hLocal' (i : ι) : ∃ X' Y' S', i∈I → X'⊆X ∧ Y'⊆Y ∧ S'⊆S ∧ EMin≤(S'.card:ℝ) ∧
      (∀ t∈S',U.productSliceAddr δ a t∈X' ∧ U.productSliceAddr δ b t∈Y') ∧
        ((((X'.product Y').image (fun p=>renBSGAddr δ (fun j=>l i*(δ*(p.1 j:ℝ))+(1-l i)*(δ*(p.2 j:ℝ))))).card:ℝ)≤Vmax) := by
    by_cases hi : i∈I
    · obtain ⟨X',hX',Y',hY',S',hS',hE,hEnd,hRaw⟩ := hLocal i hi
      exact ⟨X',Y',S',fun _=>⟨hX',hY',hS',hE,hEnd,hRaw⟩⟩
    · exact ⟨∅,∅,∅,fun h=>False.elim (hi h)⟩
  choose Xs Ys Ss hAll using hLocal'
  have hProd (i : ι) (hi : i∈I) : ρ*(X.card:ℝ)*Y.card≤(Xs i).card*(Ys i).card := by
    obtain ⟨hXi,hYi,hSi,hSic,hEnd,_⟩ := hAll i hi
    have hInj' := Finset.card_image_of_injOn (show Set.InjOn (fun t=>(U.productSliceAddr δ a t,U.productSliceAddr δ b t)) (Ss i:Set _) from
      fun t ht s hs h=>hInj (hSi ht) (hSi hs) h)
    have hsub : (Ss i).image (fun t=>(U.productSliceAddr δ a t,U.productSliceAddr δ b t))⊆(Xs i).product (Ys i) := by
      intro p hp
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr (hEnd t ht)
    have hc : ((Ss i).card:ℝ)≤(Xs i).card*(Ys i).card := by
      exact_mod_cast (show (Ss i).card≤(Xs i).card*(Ys i).card by rw [←hInj',←Finset.card_product]; exact Finset.card_le_card hsub)
    rw [mul_assoc]
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul hX hY (Nat.cast_nonneg _) hL.le) hρ).trans_eq (by ring)).trans (hRho.trans (hSic.trans hc))
  have hAnchorY : (3:ℝ)^d*D*L₀≤(ρ^2/2)*(Y.card:ℝ) := by
    apply (mul_le_mul_right hL).mp
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hYlo) (by positivity : 0≤ρ^2/2)
    exact hAnchor.trans (by simpa only [mul_assoc] using hh)
  have hAnchorX : (3:ℝ)^d*L₀≤(ρ^2/2)*(X.card:ℝ) := by
    apply (mul_le_mul_right hL).mp
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hXlo) (by positivity : 0≤ρ^2/2)
    calc
      _ = ((3:ℝ)^d*L₀*L)*1 := by ring
      _ ≤ ((3:ℝ)^d*L₀*L)*D := mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = (3:ℝ)^d*D*L₀*L := by ring
      _ ≤ _ := hAnchor
      _ ≤ _ := by simpa only [mul_assoc] using hh
  obtain ⟨i₀,hi₀,I',hI',hi₀',hI'card,hUniform⟩ := renEndpoint_uniform_mixed_from_BSG δ hδ I hI X Y hXn hYn Xs Ys l
    ρ L₀ Umax Vmax hρ hρ1 hL₀ hUmax hVmax (fun i hi=>(hAll i hi).1) (fun i hi=>(hAll i hi).2.1)
    hProd H (fun i hi=>⟨(hl i hi).1,(hl i hi).2.2.2.2.1,div_ne_zero (hl i hi).2.1 (hl i hi).1,
      (hl i hi).2.2.2.2.2.2.1,(hl i hi).2.2.2.2.2.2.2⟩) hAnchorX hAnchorY le_rfl
    (fun i hi=>(hAll i hi).2.2.2.2.2)
  obtain ⟨hX₀,hY₀,hS₀,hS₀c,hEnd,_⟩ := hAll i₀ hi₀
  exact ⟨i₀,hi₀,I',hI',hi₀',hI'card,Xs i₀,hX₀,Ys i₀,hY₀,Ss i₀,hS₀,hS₀c,hEnd,hUniform⟩

end RenGraphNetTube
end
end Falconer
