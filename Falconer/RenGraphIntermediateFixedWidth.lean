import Falconer.RenGraphCoherentFailureMaster
import Falconer.RenIntermediatePaymentsFixedWidth
import Falconer.RenEndpointRatioInit
import Falconer.RenGraphRatioBandInterval
import Falconer.RenGraphSliceIntervalPrimalFixedWidth
import Falconer.RenScalarHeWeightedMixedFixedWidth
import Falconer.RenStrongSliceFromIntermediate

namespace Falconer
noncomputable section
open Classical Finset Filter Set
open scoped Topology Pointwise
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3000000 in
/-- Entire actual finite intermediate Ren slicing theorem (3.7) from
the independent real He fat-interval statement. All actual tube
selection, vector BSG, finite overlap, original Möbius scalar law,
numeric losses, and final primal contradiction are verified within
this implication. The single remaining scalar input is
renRealHeFatInterval, not an incidence/slicing statement. -/
theorem renGraph_intermediate_fixed_width_from_He
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0<d) (hk : k+2≤d)
    (q τ κ : ℝ) (hq : 0<q) (hqk : q<(k:ℝ)+1)
    (hτ : 0<τ) (hκ : 0<κ) (hκ1 : κ≤1)
    (hHe : renRealHeFatInterval (τ/2)) :
    ∃ ε : ℝ,0<ε ∧ ε≤q ∧ ∀ B Bt : ℝ,1≤B → 0≤Bt → ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      renGraphIntermediateAffineSliceAt b δ k τ κ B Bt δ (δ^(-ε)) (δ^(-ε))
        (δ^(-2*q+ε)) (δ^ε) ⌊δ^(-q-ε)⌋₊ (δ^ε) := by
  obtain ⟨σ,hσ,Hprimal⟩ := renGraph_affine_slice_interval_impossible_fixed_width b k hd hk q κ
    hq.le hqk hκ hκ1
  obtain ⟨e,he,j,HGrowth⟩ := renSliceScalar_weighted_mixed_fixed_width
    (α:=τ/2) (τ:=σ/4) (by positivity) (by positivity) hHe
  let v := min e (min (σ/4) (1/4))
  have hv : 0<v := lt_min he (lt_min (by positivity) (by norm_num))
  have hve : v≤e := min_le_left _ _
  have hvσ : v≤σ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hv1 : v≤1/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε,hε,hετ,hεq,HAbsorb⟩ := renIntermediateFinalCosts_absorb_fixed_width d j τ v q hd hτ hv hq
  refine ⟨ε,hε,hεq,?_⟩
  intro B Bt hB hBt
  obtain ⟨Np,hPrimal⟩ := Hprimal (B+1) Bt (by linarith) hBt
  let M := B+Bt+1
  have hM : 1≤M := by unfold M; linarith
  have hGrowth := HGrowth 1 M (by norm_num) hM
  obtain ⟨Na,hAbsorb⟩ := HAbsorb B hB
  obtain ⟨Ng,hNg⟩ := Filter.eventually_atTop.mp hGrowth
  obtain ⟨Nr,hNr⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (max Ng (B+Bt+1)))
  obtain ⟨Ns,hNs⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero (1-v) (by linarith)).eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))
  let N := max (max Np Na) (max Nr Ns)
  refine ⟨N,?_⟩
  intro n hn
  dsimp only
  let δ := renDepthRadius n
  let R := (2:ℝ)^n
  let x := δ^(-ε)
  let u := δ^(-q)
  let p := renIntermediatePayments d j τ B x
  have hδ : 0<δ := renDepthRadius_pos n
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hR : 0<R := by unfold R; positivity
  have hδe : δ=R⁻¹ := by unfold δ R renDepthRadius; rw [inv_pow]
  have hRp (s : ℝ) : R^s=δ^(-s) := by rw [hδe,Real.inv_rpow hR.le,Real.rpow_neg hR.le,inv_inv]
  have hNp : Np≤n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hNa : Na≤n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hNr' : Nr≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hNs' : Ns≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hx,hPay⟩ := hAbsorb n hNa
  have hp := renIntermediatePayments_valid d j τ B x hd hτ hB hx
  have hx0 : 0<x := by linarith
  have hC₁pos : 0<p.C₁ := by linarith [hp.C1_ge_one]
  have hu : 0<u := Real.rpow_pos_of_pos hδ _
  have hC₁ : p.C₁≤δ^(-v) := hPay 0
  have hCprofile : p.Cprofile≤δ^(-v) := hPay 1
  have hCplate : p.Cplate≤δ^(-v) := hPay 2
  have hCfinal : p.Cfinal≤δ^(-v) := hPay 3
  have hCinterval : p.Cinterval≤δ^(-v) := hPay 4
  have hCsep : p.Csep≤δ^(-v) := hPay 5
  have hCH : (p.H:ℝ)^2≤δ^(-v) := hPay 6
  have hxInv : 1/x=δ^ε := by unfold x; rw [Real.rpow_neg hδ.le,one_div,inv_inv]
  have hLcut : u*x=δ^(-q-ε) := by unfold u x; rw [←Real.rpow_add hδ]; congr 1 <;> ring
  have hTnorm : u^2/x=δ^(-2*q+ε) := by
    unfold u
    rw [div_eq_mul_inv,show x⁻¹=δ^ε from (one_div x).symm.trans hxInv,pow_two,←Real.rpow_add hδ,←Real.rpow_add hδ]
    congr 1 <;> ring
  have hSepLower : 2*δ^v≤p.sep := by
    change 2/p.sep≤δ^(-v) at hCsep
    have hh := (div_le_iff₀ hp.sep_pos).mp hCsep
    apply (le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hδ (-v)))
    calc
      _ = 2*(δ^(-v)*δ^v) := by ring
      _ = 2 := by rw [←Real.rpow_add hδ,show -v+v=0 by ring,Real.rpow_zero,mul_one]
      _ ≤ δ^(-v)*p.sep := hh
  have hδpow : δ^(1-v)≤1/2 := (hNs n hNs').le
  have hSep4 : 4*δ≤p.sep := by
    calc
      _ = 4*(δ^v*δ^(1-v)) := by rw [←Real.rpow_add hδ,show v+(1-v)=1 by ring,Real.rpow_one]
      _ ≤ 4*(δ^v*(1/2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδpow (Real.rpow_nonneg hδ.le _)) (by norm_num)
      _ = 2*δ^v := by ring
      _ ≤ _ := hSepLower
  have hSepδ : δ≤p.sep := (by linarith [hδ.le] : δ≤4*δ).trans hSep4
  intro U o Y T hY hYb hYprof hTsize hGeom hPlate
  by_contra! hFail
  let a := fun y:ℤ=>o U.chart+δ*(y:ℝ)
  let π := fun y t=>U.productSliceAddr δ (a y) t
  have hTn : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast (Real.rpow_pos_of_pos hδ _).trans_le hTsize)
  have hFail' (F : Finset (RenGraphNetTube d)) (hF : F⊆T) (hFn : F.Nonempty) :
      (1/x)*(Y.card:ℝ)<((Y.filter fun y:ℤ=>y∈renProjectionBad F π (1/x) ⌊u*x⌋₊).card:ℝ) := by
    rw [hxInv,hLcut]
    exact hFail F hF hFn
  obtain ⟨y₁,hy₁,y₂,hy₂,hSep,I,hI,hMass,hIsep,y₀,hy₀,X,Y',S₀,hS₀,hS₀c,hTupper,hXc,hYc,hEnd,hXorig,hYorig,hUniform⟩ :=
    renGraph_intermediate_coherent_from_failure d j τ B x δ q hd hτ hB hx hδ U o Y T hY hTn
      (fun t ht=>⟨(hGeom t ht).1,(hGeom t ht).2.1,(hGeom t ht).2.2.1⟩) hYb hYprof
      (by rw [hTnorm]; exact hTsize) hSepδ hSep4 hFail'
  let ratio := fun y:ℤ=>renSliceMobiusRatio (a y₁) (a y₂) (a y)
  let g := fun y:ℤ=>ratio y/ratio y₀
  let A := I.image g
  let X₀ := renEndpointCorners δ X
  let Y₀ := renEndpointCorners δ Y'
  let D := renSliceDilationCost d p.H
  let Clow := p.C₁*x*(3:ℝ)^d*D
  let Lgood := u/Clow
  let Ugood := u*p.C₄
  let b₀ := ratio y₀
  have hB0 : 0<B := by linarith
  have hRlarge := hNr n hNr'
  have hRNg : Ng≤R := (le_max_left _ _).trans hRlarge
  have hRB : B+Bt+1≤R := (le_max_right _ _).trans hRlarge
  have hHbound : 2*B/p.sep≤(p.H:ℝ) := (div_le_div_of_nonneg_right (by linarith) hp.sep_pos.le).trans hp.H_large
  have hRatio (y : ℤ) (hy : y∈I) : ratio y≠0 ∧ |ratio y|≤p.H ∧ |(ratio y)⁻¹|≤p.H := by
    obtain ⟨h1,h2⟩ := hIsep y hy
    have h := renSliceMobiusRatio_bounds (a y₁) (a y₂) (a y) B p.sep hB0 hp.sep_pos
      (hYb y₁ hy₁) (hYb y₂ hy₂) (hYb y (hI hy)) h1.le (by rw [abs_sub_comm]; exact h2.le)
    exact ⟨h.1,h.2.1.trans hHbound,h.2.2.trans hHbound⟩
  have hG (y : ℤ) (hy : y∈I) : |g y|≤(p.H:ℝ)^2 := by
    unfold g
    rw [div_eq_mul_inv,abs_mul,pow_two]
    exact mul_le_mul (hRatio y hy).2.1 (hRatio y₀ hy₀).2.2 (abs_nonneg _) (Nat.cast_nonneg _)
  let Hinv := max 1 ((2*B)^3/(p.sep*p.sep))
  have hHinv : 1≤Hinv := le_max_left _ _
  have hInv (y : ℤ) (hy : y∈I) (z : ℤ) (hz : z∈I) : |a y-a z|≤Hinv*|g y-g z| := by
    obtain ⟨h₀a,h₀b⟩ := hIsep y₀ hy₀
    obtain ⟨hya,hyb⟩ := hIsep y hy
    obtain ⟨hza,hzb⟩ := hIsep z hz
    exact (renSliceMobius_normalized_inverse_lip (a y₁) (a y₂) (a y₀) (a y) (a z) B p.sep p.sep
      hB0 hp.sep_pos hp.sep_pos (hYb y₁ hy₁) (hYb y₂ hy₂) (hYb y₀ (hI hy₀)) (hYb y (hI hy)) (hYb z (hI hz))
      hSep.le h₀a.le (by rw [abs_sub_comm]; exact h₀b.le)
      (by rw [abs_sub_comm]; exact hyb.le) (by rw [abs_sub_comm]; exact hzb.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hGinj : Set.InjOn g I := by
    intro y hy z hz h
    have hh := hInv y hy z hz
    rw [h,sub_self,abs_zero,mul_zero] at hh
    have heq : a y-a z=0 := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    have hA : (y:ℝ)=(z:ℝ) := by
      unfold a at heq
      exact mul_left_cancel₀ hδ.ne' (by linarith)
    exact_mod_cast hA
  have hMass0 : 0<p.ρ^2/(4*x) := by have := hp.rho_pos; positivity
  have hLaw := renSlice_finite_ratio_profile Y I hI ⟨y₀,hy₀⟩ a g δ τ x (p.ρ^2/(4*x)) Hinv
    hδ hτ.le (by linarith) hMass0 hHinv hMass hYprof hInv hGinj
  have hA0 : 0<(A.card:ℝ) := by exact_mod_cast ((show I.Nonempty from ⟨y₀,hy₀⟩).image g).card_pos
  have hLaw' (c r : ℝ) (hr : δ≤r) (hr1 : r≤1) :
      renSliceScalarMass A (fun _=>(A.card:ℝ)⁻¹) c r≤R^e*r^(2*(τ/2)) := by
    have hh := hLaw c r hr hr1
    have hCoef : (x/(p.ρ^2/(4*x)))*(2*Hinv)^τ=p.Cprofile := by
      change _=x*(4*x/p.ρ^2)*(2*Hinv)^τ
      field_simp [hp.rho_pos.ne',hx0.ne'] <;> ring
    rw [hCoef] at hh
    rw [hRp,show 2*(τ/2)=τ by ring]
    exact hh.trans (mul_le_mul_of_nonneg_right (hCprofile.trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))) (Real.rpow_nonneg (hδ.le.trans hr) _))
  have hAweight : ∑ z∈A,(A.card:ℝ)⁻¹=1 := by simp [Finset.sum_const,nsmul_eq_mul,hA0.ne']
  have hAbound (z : ℝ) (hz : z∈A) : |z|≤R^e := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [hRp]
    exact (hG y hy).trans (hCH.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)))
  have hClow : 0<Clow := by unfold Clow D renSliceDilationCost; have := hp.C1_ge_one; positivity
  have hLgood : 0<Lgood := by unfold Lgood; positivity
  have hD1 : 1≤D := by unfold D renSliceDilationCost; exact_mod_cast (by positivity : 0<(2*(p.H+1)+7)^d*(d+1)^d)
  have hD0 : 0<D := by linarith
  have hXlow : (3:ℝ)^d*Lgood≤(X.card:ℝ) := by
    calc
      _ ≤ ((3:ℝ)^d*D)*Lgood := mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hD1 (by positivity : 0≤(3:ℝ)^d)) hLgood.le
      _ = u/(p.C₁*x) := by unfold Lgood Clow; field_simp <;> ring
      _ ≤ _ := hXc
  have hYlow : (3:ℝ)^d*D*Lgood≤(Y'.card:ℝ) := by
    calc
      _ = u/(p.C₁*x) := by unfold Lgood Clow; field_simp <;> ring
      _ ≤ _ := hYc
  have hXn : X₀.Nonempty := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by exact_mod_cast (div_pos hu (by positivity : 0<p.C₁*x)).trans_le hXc)
    exact ⟨renBSGToEuc (fun i=>δ*(z i:ℝ)),⟨z,hz,rfl⟩⟩
  have hYn : Y'.Nonempty := Finset.card_pos.mp (by exact_mod_cast (div_pos hu (by positivity : 0<p.C₁*x)).trans_le hYc)
  have hXcoord (z : RenScalarSpace d) (hz : z∈X₀) (i : Fin d) : |z i|≤M := by
    obtain ⟨c,hc,rfl⟩ := hz
    obtain ⟨t,ht,he⟩ := hXorig c hc
    rw [←he]
    change |U.productSliceCorner δ (a y₁) t i|≤M
    have hclose := RenGraphNetTube.productSliceCorner_close U t δ (a y₁) hδ i
    have hval : |U.productSliceValue δ (a y₁) t i|≤B+Bt := by
      by_cases hi : i=U.chart
      · simp [RenGraphNetTube.productSliceValue,hi]; linarith
      · simp only [RenGraphNetTube.productSliceValue,if_neg hi]
        have hmul := mul_le_mul ((hGeom t ht).2.2.1 i) (hYb y₁ hy₁) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
        exact (abs_add_le _ _).trans (by rw [abs_mul]; linarith [hmul,(hGeom t ht).2.2.2 i])
    have hh := abs_add_le (U.productSliceCorner δ (a y₁) t i-U.productSliceValue δ (a y₁) t i)
      (U.productSliceValue δ (a y₁) t i)
    rw [sub_add_cancel] at hh
    unfold M
    linarith only [hh,hclose,hval,hδ1]
  have hRuzsa : 0≤renSliceRuzsaCost d := renSliceCost_nonneg _
  have hD' : 0≤renSliceDilationCost d (p.H^2) := renSliceDilationCost_nonneg _ _
  have hCgoodDef : p.Cgood=1+(p.H:ℝ)^2+renSliceRuzsaCost d*p.C₄^2*Clow^2+
      renSliceRuzsaCost d^3*renSliceDilationCost d (p.H^2)*p.C₄^4*Clow^4 := rfl
  have hKHK : ((p.H^2:ℕ):ℝ)≤p.Cgood := by
    rw [hCgoodDef,Nat.cast_pow]
    linarith only [show 0≤renSliceRuzsaCost d*p.C₄^2*Clow^2 by positivity,
      show 0≤renSliceRuzsaCost d^3*renSliceDilationCost d (p.H^2)*p.C₄^4*Clow^4 by positivity]
  have hKdouble : renSliceRuzsaCost d*Ugood^2≤p.Cgood*Lgood^2 := by
    apply (le_of_mul_le_mul_right _ (sq_pos_of_pos hClow))
    unfold Lgood Ugood
    rw [show p.Cgood*(u/Clow)^2*Clow^2=p.Cgood*u^2 by field_simp [hClow.ne'] <;> ring]
    calc
      _ = u^2*(renSliceRuzsaCost d*p.C₄^2*Clow^2) := by ring
      _ ≤ u^2*p.Cgood := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
        rw [hCgoodDef]
        have hh : 0≤renSliceRuzsaCost d^3*renSliceDilationCost d (p.H^2)*p.C₄^4*Clow^4 := by positivity
        linarith only [sq_nonneg (p.H:ℝ),hh]
      _ = _ := by ring
  have hKratio : renSliceRuzsaCost d^3*renSliceDilationCost d (p.H^2)*Ugood^4≤p.Cgood*Lgood^4 := by
    apply (le_of_mul_le_mul_right _ (pow_pos hClow 4))
    unfold Lgood Ugood
    rw [show p.Cgood*(u/Clow)^4*Clow^4=p.Cgood*u^4 by field_simp [hClow.ne'] <;> ring]
    calc
      _ = u^4*(renSliceRuzsaCost d^3*renSliceDilationCost d (p.H^2)*p.C₄^4*Clow^4) := by ring
      _ ≤ u^4*p.Cgood := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hCgoodDef]
        have hh : 0≤renSliceRuzsaCost d*p.C₄^2*Clow^2 := by positivity
        linarith only [sq_nonneg (p.H:ℝ),hh]
      _ = _ := by ring
  obtain ⟨hGoodOne,hGood⟩ := renEndpoint_ratio_good_from_uniform δ hδ I y₀ hy₀ X Y' hYn ratio p.H (p.H^2)
    Lgood Ugood p.Cgood hLgood hp.Cgood_ge_one (fun y hy=>⟨(hRatio y hy).1,(hRatio y hy).2.2,by simpa [Nat.cast_pow] using hG y hy⟩)
    hKHK hXlow hYlow hUniform hKdouble hKratio
  have hGoodA (z : ℝ) (hz : z∈A) : renScalarGood δ X₀ p.Cgood z := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hGood y hy
  let Vband := renSliceRuzsaCost d^2*renSliceDilationCost d 2^2*(renGeneratedIntervalBudget d j p.Cgood)^2*Ugood
  have hBand (w : ℝ) (hw : |w-1|≤δ^(σ/4)) :
      (renBSGBallNum δ (X₀+(w*b₀) • Y₀):ℝ)≤Vband := by
    have hh := hNg R hRNg A (fun _=>(A.card:ℝ)⁻¹) (fun _ _=>by positivity) hAweight hAbound
      (fun c r hr hr1=>by simpa only [one_mul] using hLaw' c r (by rw [hδe]; exact hr) hr1)
      d X₀ Y₀ p.Cgood b₀ hp.Cgood_ge_one hXn
      (fun z hz i=>by simpa using hXcoord z hz i)
      (renEndpointCorners_bounded δ Y') (by simpa [←hδe] using hGoodOne)
      (fun z hz=>by simpa [←hδe] using hGoodA z hz) w (by rw [hRp,neg_neg]; exact hw)
    rw [←hδe] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hUniform y₀ hy₀) (by positivity))
  let r₀ := δ^(σ/2)
  have hr₀ : 0<r₀ := Real.rpow_pos_of_pos hδ _
  have hr₀1 : r₀≤1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hr₀s : r₀≤p.sep/2 := by
    have hh : (2/p.sep)*r₀≤1 := (mul_le_mul_of_nonneg_right (show 2/p.sep≤δ^(-v) from hCsep) hr₀.le).trans
      (by unfold r₀; rw [←Real.rpow_add hδ]; exact renDepthRadius_rpow_le_one n _ (by linarith))
    have hh' : 2*r₀/p.sep≤1 := by convert hh using 1 <;> ring
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith [(div_le_iff₀ hp.sep_pos).mp hh'])
  have hrRatio : 4*B*r₀/p.sep^2≤δ^(σ/4) := by
    calc
      _ = p.Cinterval*r₀ := by change _=(4*B/p.sep^2)*r₀; ring
      _ ≤ δ^(-v)*r₀ := mul_le_mul_of_nonneg_right hCinterval hr₀.le
      _ = δ^(-v+σ/2) := by unfold r₀; rw [←Real.rpow_add hδ]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hHband : 2*((2*B+1)/p.sep)+1≤(p.H:ℝ) := by
    have hbig : 8*(B+1)/p.sep≤(p.H:ℝ) := hp.H_large
    apply le_trans _ hbig
    apply (le_of_mul_le_mul_right _ (show 0<p.sep from hp.sep_pos))
    field_simp [show p.sep≠0 from hp.sep_pos.ne']
    linarith only [hp.sep_le_one,hB]
  have hDist : p.sep≤|a y₂-a y₁| := hSep.le
  obtain ⟨hLeft,hRight,hSlice⟩ := RenGraphNetTube.productSliceInterval_from_ratio_band U δ (a y₁) (a y₂) (a y₀)
    B p.sep p.sep (δ^(σ/4)) r₀ Vband hδ hB0 hp.sep_pos hp.sep_pos (hYb y₁ hy₁) (hYb y₂ hy₂)
    (hYb y₀ (hI hy₀)) hDist (hIsep y₀ hy₀).1.le (by rw [abs_sub_comm]; exact (hIsep y₀ hy₀).2.le)
    hr₀.le hr₀1 hr₀s hrRatio S₀ X Y' (fun t ht=>(hEnd t ht).1) (fun t ht=>(hEnd t ht).2)
    p.H hHband hBand
  have hS₀size : δ^(-2*q+σ)≤(S₀.card:ℝ) := by
    have hInv : δ^v≤p.C₁⁻¹ := by rw [Real.rpow_neg hδ.le] at hC₁; exact (le_inv_comm₀ (Real.rpow_pos_of_pos hδ _) (by linarith [hp.C1_ge_one])).mpr hC₁
    calc
      _ ≤ δ^(-2*q+v) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ = u^2*δ^v := by unfold u; rw [pow_two,←Real.rpow_add hδ,←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ u^2*p.C₁⁻¹ := mul_le_mul_of_nonneg_left hInv (sq_nonneg u)
      _ ≤ _ := by simpa [div_eq_mul_inv] using hS₀c
  have hS₀plate (c : E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k+1) (r : ℝ) (hr : δ≤r) :
      ((renPlateTubeBand S₀ (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        δ Wᗮ.orthogonalProjection c r).card:ℝ)≤δ^(-σ)*S₀.card*r^κ := by
    let P₀ := renPlateTubeBand S₀ (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        δ Wᗮ.orthogonalProjection c r
    let P := renPlateTubeBand T (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        δ Wᗮ.orthogonalProjection c r
    have hsub : P₀⊆P := fun t ht=>Finset.mem_filter.mpr ⟨hS₀ (Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
    have hRel : x*(T.card:ℝ)≤p.Cplate*S₀.card := by
      have hC₁p : 0<p.C₁ := by linarith [hp.C1_ge_one]
      have hS := (div_le_iff₀ hC₁p).mp hS₀c
      calc
        _ ≤ x*(u^2*p.Pair*x^4) := mul_le_mul_of_nonneg_left hTupper hx0.le
        _ = (p.Pair*x^5)*u^2 := by ring
        _ ≤ (p.Pair*x^5)*(S₀.card*p.C₁) := mul_le_mul_of_nonneg_left hS (by have := hp.Pair_ge_one; positivity)
        _ = _ := by change _=(p.Pair*p.C₁*x^5)*(S₀.card:ℝ); ring
    have hCσ : p.Cplate≤δ^(-σ) := hCplate.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
    exact (show (P₀.card:ℝ)≤P.card by exact_mod_cast Finset.card_le_card hsub).trans ((hPlate c W hW r hr).trans
      (mul_le_mul_of_nonneg_right (hRel.trans (mul_le_mul_of_nonneg_right hCσ (Nat.cast_nonneg _)))
        (Real.rpow_nonneg (hδ.le.trans hr) _)))
  have hSlice' (z : ℝ) (hz : z∈Set.Icc (a y₀-r₀) (a y₀+r₀)) :
      ((S₀.image (U.productSliceAddr δ z)).card:ℝ)≤δ^(-q-σ) := by
    calc
      _ ≤ (3:ℝ)^d*D^2*Vband := hSlice z hz
      _ = u*p.Cfinal := by
        change _=u*((3:ℝ)^d*D^2*renSliceRuzsaCost d^2*renSliceDilationCost d 2^2*
          (renGeneratedIntervalBudget d j p.Cgood)^2*p.C₄)
        unfold Vband Ugood
        ring
      _ ≤ u*δ^(-σ) := mul_le_mul_of_nonneg_left (hCfinal.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))) hu.le
      _ = _ := by unfold u; rw [←Real.rpow_add hδ]; congr 1 <;> ring
  have hLen : δ^σ≤(a y₀+r₀)-(a y₀-r₀) := by
    have hh : δ^σ≤r₀ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show σ/2≤σ by linarith)
    linarith
  exact hPrimal n hNp U S₀ (a y₀-r₀) (a y₀+r₀) (fun t ht=>hGeom t (hS₀ ht))
    hS₀size hS₀plate hLeft hRight hLen hSlice'

end
end Falconer
