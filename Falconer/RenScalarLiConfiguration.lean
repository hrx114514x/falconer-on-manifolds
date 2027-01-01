import Falconer.RenScalarDyadicBSG
import Falconer.RenScalarClassBalance
import Falconer.RenScalarClassFrostman
import Falconer.RenScalarUniformMixed
import Falconer.RenScalarRealRatio
import Falconer.RenScalarFiniteIndexLaw
import Falconer.RenScalarLiGrowthHook

namespace Falconer
noncomputable section
open Finset Set Metric MeasureTheory
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι ω : Type*} [Fintype ι] [Fintype ω]

theorem renRestrictedIndexBallMass (u a : ω→ℝ) (hu : ∀i,0≤u i)
    (T : Finset ω) {M r C : ℝ} (hM : 0<M)
    (hball : ∀c,renFiniteBallMass u a r c≤C) (c : ℝ) :
    renFiniteBallMass (fun i : ↥T=>u i/M) (fun i=>a i) r c≤C/M := by
  unfold renFiniteBallMass
  have he : (∑i : ↥T,if |a i-c|≤r then u i/M else 0)=
      (∑i : ↥T,if |a i-c|≤r then u i else 0)/M := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  rw [he]
  apply div_le_div_of_nonneg_right _ hM.le
  change (∑i∈T.attach,if |a (i:ω)-c|≤r then u (i:ω) else 0)≤C
  have Hattach := Finset.sum_attach T (fun i=>if |a i-c|≤r then u i else 0)
  rw [Hattach]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _=>by split; exact hu i; exact le_rfl)).trans (hball c)

/-- Numerical constants of the finite collision-to-Li configuration;
all are independent of the actual number of occupied labels except
the explicit dyadic cutoff J. -/
def renLiCollisionLambda (η : ℝ) (J : ℕ) := η/(22*(J+1:ℝ)^4)
def renLiCollisionRho (η b : ℝ) (J : ℕ) :=
  1/(16*(2*(16/renLiCollisionLambda η J)*((2*⌈2*(2/b+2)⌉+3).toNat:ℝ))^2)
def renLiCollisionD (b : ℝ) : ℝ := ((2*⌈b⁻¹⌉+3).toNat:ℝ)
def renLiCollisionL (η b E : ℝ) (J : ℕ) :=
  ((renLiCollisionRho η b J)^2)^2/2 *
    (renLiCollisionLambda η J)^2/(4*(renLiCollisionD b)^3*E)
def renLiCollisionU (η b E : ℝ) (J : ℕ) :=
  4096*(2*(16/renLiCollisionLambda η J)*((2*⌈2*(2/b+2)⌉+3).toNat:ℝ))^8 *
    Real.sqrt ((50/(renLiCollisionLambda η J*E))*
      (10*renLiCollisionD b/(renLiCollisionLambda η J*E)))
def renLiCollisionW (H : ℕ) (η b E : ℝ) (J : ℕ) :=
  renSliceRuzsaCost 1^8 * renSliceDilationCost 1 H^3 * renSliceDilationCost 1 1^4 *
    (renLiCollisionU η b E J)^9/(renLiCollisionL η b E J)^8

/-- A genuine finite weighted averaged affine collision above η times
self-collision produces the exact real Li sum-product configuration,
under explicit numeric budgets. Multiplier labels are already localized
to one narrow relative bin; arbitrary multipliers are reduced to this
case by the separate original-weight bin selection theorem. -/
theorem renLiCollision_configuration
    (w x : ι→ℝ) (u a : ω→ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (hu : ∀j,0≤u j) (hut : ∑j,u j≤1)
    (J : ℕ) {h η b B r₀ ε κ σ F K : ℝ}
    (hh : 0<h) (hη : 0<η) (hη1 : η≤1) (hb : 0<b) (hb1 : b≤1)
    (hB : 1≤B) (hr₀ : 0<r₀) (hr₀1 : r₀<1) (hκ : 0<κ) (hF : 0<F) (hK : 2≤K)
    (H : ℕ) (ha : ∀j,b≤|a j| ∧ |a j|≤B ∧ |a j|≤H ∧ |(a j)⁻¹|≤H)
    (hlocal : ∀i j, |a i/a j-1|<r₀)
    (hx : ∀i,|x i|≤h^(-ε))
    (hsep : ∀i j,i≠j→h≤|x i-x j|)
    (hFrostX : ∀r≥h,∀c,renFiniteBallMass w x r c≤F*r^κ)
    (hFrostA : ∀r≥h,∀c,renFiniteBallMass u a r c≤F*r^κ)
    (hE : 0<renCollisionMass w x h 0)
    (hTail : ((Fintype.card ι:ℝ)*renDyadicWeightFloor J)^2 <
      renLiCollisionLambda η J*renCollisionMass w x h 0)
    (Hbad : η*renCollisionMass w x h 0 ≤
      ∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (a j)) h 0)
    (hFrostXbudget : h^ε*F ≤
      renLiCollisionRho η b J*renLiCollisionLambda η J/(2*renLiCollisionD b))
    (hFrostAbudget : h^ε*F*B^κ ≤
      (renLiCollisionRho η b J^2)^2/2*(η/(110*(J+1:ℝ)^4)))
    (hSize : 50/(renLiCollisionLambda η J*renCollisionMass w x h 0)≤h^(-(1-σ)-ε))
    (hKdouble : renSliceRuzsaCost 1*(renLiCollisionW H η b (renCollisionMass w x h 0) J)^2 ≤
      K*(renLiCollisionL η b (renCollisionMass w x h 0) J)^2)
    (hKratio : renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*
      (renLiCollisionW H η b (renCollisionMass w x h 0) J)^4 ≤
      K*(renLiCollisionL η b (renCollisionMass w x h 0) J)^4) :
    ∃ A X : Finset ℝ, A.Nonempty ∧ X.Nonempty ∧ (1:ℝ)∈A ∧
      (∀ t∈A,|t-1|<r₀) ∧ (∀ z∈X,|z|≤h^(-ε)) ∧
      (∀ r≥h,h^ε*r^(-κ)≤(renBSGBallNum r (A:Set ℝ):ℝ)) ∧
      (∀ r≥h,h^ε*r^(-κ)≤(renBSGBallNum r (X:Set ℝ):ℝ)) ∧
      (renBSGBallNum h (X:Set ℝ):ℝ)≤h^(-(1-σ)-ε) ∧
      0<(renBSGBallNum h (X:Set ℝ):ℝ) ∧
      ∀ t∈A,(renBSGBallNum h ((X:Set ℝ)+t • (X:Set ℝ)):ℝ)≤K*renBSGBallNum h (X:Set ℝ) := by
  let E := renCollisionMass w x h 0
  let lam := renLiCollisionLambda η J
  let D := renLiCollisionD b
  let ρ := renLiCollisionRho η b J
  let q := (ρ*ρ)^2/2
  let L := renLiCollisionL η b E J
  let U := renLiCollisionU η b E J
  let W := renLiCollisionW H η b E J
  have hlam : 0<lam := by unfold lam renLiCollisionLambda; positivity
  have hlam16 : lam≤16 := by
    unfold lam renLiCollisionLambda
    have HJ : 1≤(J+1:ℝ) := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have HH := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) HJ 4
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [HH,hη1]
  have hD5 : 5≤D := by
    unfold D renLiCollisionD
    have H' : (1:ℤ)≤⌈b⁻¹⌉ := by exact_mod_cast ((one_le_inv₀ hb).mpr hb1).trans (Int.le_ceil _)
    exact_mod_cast (show 5≤(2*⌈b⁻¹⌉+3).toNat by omega)
  have hD : 0<D := by linarith
  have hDgrid : 1≤(((2*⌈2*(2/b+2)⌉+3).toNat):ℝ) := by
    have H' := Int.ceil_nonneg (show 0≤2*(2/b+2) by positivity)
    exact_mod_cast (show 1≤(2*⌈2*(2/b+2)⌉+3).toNat by omega)
  have hρ : 0<ρ := by unfold ρ renLiCollisionRho; positivity
  have hρ1 : ρ≤1 := by
    unfold ρ renLiCollisionRho
    have H' : 1≤16/renLiCollisionLambda η J := (le_div_iff₀ hlam).mpr (by linarith)
    have H'' : 1≤2*(16/renLiCollisionLambda η J)*((2*⌈2*(2/b+2)⌉+3).toNat:ℝ) := by
      nlinarith only [H',hDgrid,mul_nonneg (sub_nonneg.mpr H') (sub_nonneg.mpr hDgrid)]
    apply (div_le_one (by positivity)).mpr
    have Hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) H'' 2
    nlinarith only [Hp]
  have hqρ : q≤ρ := by
    dsimp [q]
    have Hr : ρ^2≤ρ := by nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
    have Hr' := pow_le_pow_left₀ (sq_nonneg ρ) Hr 2
    nlinarith only [Hr,Hr',hρ.le]
  have hL : 0<L := by unfold L renLiCollisionL; positivity
  have hU : 0≤U := by unfold U renLiCollisionU; positivity
  obtain ⟨label,hlabel⟩ := renDyadicWeight_partition w hw ht J
  obtain ⟨p,hp1,hp2,hTmass⟩ := renDyadicCollision_good w x u a hw ht hu hut J label hlabel hh hη hE
    (by simpa [renLiCollisionLambda,div_mul_eq_mul_div] using hTail) Hbad
  let T := Finset.univ.filter (fun j=>lam*E≤renCollisionMass (renPairMassPart w label p) (renPairAffine x (a j)) h 0)
  have hTmass' : η/(110*(J+1:ℝ)^4)≤∑j∈T,u j := by
    simpa only [T,lam,E,renLiCollisionLambda,div_mul_eq_mul_div] using hTmass
  let mass := ∑j∈T,u j
  have hmass : 0 < mass := (by positivity : 0<η/(110*(J+1:ℝ)^4)).trans_le hTmass'
  have hTn : T.Nonempty := by
    by_contra H
    have he := Finset.not_nonempty_iff_eq_empty.mp H
    unfold mass at hmass
    rw [he,Finset.sum_empty] at hmass
    exact (lt_irrefl _ hmass)
  obtain ⟨j₀,hj₀⟩ := hTn
  have Hbad₀ : lam*E≤renCollisionMass (renPairMassPart w label p) (renPairAffine x (a j₀)) h 0 :=
    (mem_filter.mp hj₀).2
  let Xidx := {i : ι // label i=p.1}
  let Yidx := {i : ι // label i=p.2}
  let M := (Fintype.card Xidx:ℝ)
  let N := (Fintype.card Yidx:ℝ)
  obtain ⟨hmassX,hmassY,hMupper,hNupper⟩ := renDyadicClass_mass_size w x hw ht J label hlabel p hp1 hp2
    hh hlam hb (ha j₀).1 hE hsep Hbad₀
  obtain ⟨hMlow,hMhi,hNlow,hNhi⟩ := renDyadicClass_size_two_sided w x hw ht J label hlabel p hp1 hp2
    hh hlam hb (ha j₀).1 hE hsep Hbad₀
  change lam^2/(4*D^2*E)≤M at hMlow
  change M≤50/(lam*E) at hMhi
  change lam^2/(100*E)≤N at hNlow
  change N≤10*D/(lam*E) at hNhi
  have hMpos : 0<M := (by positivity : 0<lam^2/(4*D^2*E)).trans_le hMlow
  have hNpos : 0<N := (by positivity : 0<lam^2/(100*E)).trans_le hNlow
  letI : Nonempty Xidx := Fintype.card_pos_iff.mp (by change (0:ℝ)<Fintype.card Xidx at hMpos; exact_mod_cast hMpos)
  letI : Nonempty Yidx := Fintype.card_pos_iff.mp (by change (0:ℝ)<Fintype.card Yidx at hNpos; exact_mod_cast hNpos)
  let xx : Xidx→ℝ := fun i=>x i
  let yy : Yidx→ℝ := fun i=>x i
  have hx' : ∀i j : Xidx,i≠j→h≤|xx i-xx j| := by
    intro i j hi
    exact hsep _ _ (fun he=>hi (Subtype.ext he))
  have hy' : ∀i j : Yidx,i≠j→h≤|yy i-yy j| := by
    intro i j hi
    exact hsep _ _ (fun he=>hi (Subtype.ext he))
  have hbs (j : ↥T) := renDyadicClass_mask_BSG w x hw ht J label hlabel p hp1 hp2 hh hlam hlam16
    hE hb hb1 (ha j).1 hsep ((mem_filter.mp j.property).2)
  choose I J' hI hJ' hsum using hbs
  let v : ↥T→ℝ := fun j=>u j/mass
  have hv : ∀j,0≤v j := fun j=>div_nonneg (hu _) hmass.le
  have hvsum : ∑j,v j=1 := by
    unfold v
    rw [←Finset.sum_div]
    change (∑j∈T.attach,u (j:ω))/mass=1
    rw [Finset.sum_attach,div_self hmass.ne']
  letI : MeasurableSpace ↥T := ⊤
  letI : MeasurableSingletonClass ↥T := ⟨fun _=>by trivial⟩
  let μ := renFiniteIndexLaw v
  letI : IsProbabilityMeasure μ := renFiniteIndexLaw_probability v hv hvsum
  have hdI (j : ↥T) : ρ*M≤(I j).card := by
    have H := hI j
    dsimp [ρ,renLiCollisionRho,M,Xidx,lam] at H ⊢
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
  have hdJ (j : ↥T) : ρ*N≤(J' j).card := by
    have H := hJ' j
    dsimp [ρ,renLiCollisionRho,N,Yidx,lam] at H ⊢
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
  have hs (j : ↥T) : (renBSGBallNum h (((I j).image xx:Set ℝ)+a j • ((J' j).image yy:Set ℝ)):ℝ)≤U := by
    apply (hsum j).trans
    unfold U renLiCollisionU
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul hMhi hNhi hNpos.le (by positivity)
  have hanchorM : D*L≤q*M := by
    have He : D*L=q*(lam^2/(4*D^2*E)) := by
      change D*((ρ^2)^2/2*lam^2/(4*D^3*E))=q*(lam^2/(4*D^2*E))
      have hqeq : (ρ^2)^2/2=q := by dsimp [q]; ring
      rw [hqeq]
      field_simp [hD.ne',hE.ne']
      ring
    rw [He]
    exact mul_le_mul_of_nonneg_left hMlow (by positivity)
  have hNlow' : lam^2/(4*D^2*E)≤N := by
    apply le_trans _ hNlow
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have Hsq : (5:ℝ)^2≤D^2 := pow_le_pow_left₀ (by norm_num) hD5 2
    exact mul_le_mul_of_nonneg_right (by linarith only [Hsq] : 100≤4*D^2) hE.le
  have hanchorN : D*L≤q*N := by
    have He : D*L=q*(lam^2/(4*D^2*E)) := by
      unfold L renLiCollisionL q D
      field_simp [hD.ne']
      ring
    rw [He]
    exact mul_le_mul_of_nonneg_left hNlow' (by positivity)
  obtain ⟨jref,G,hjref,hG,hGmass,hGsum⟩ := renRealUniformMixed xx yy μ I J' (fun j=>a j)
    (fun _=>by trivial) (fun _=>by trivial) hh hb hb1 hρ.le hρ1 hρ.le hρ1 hL hU hx' hy'
    H (fun j=>⟨(ha j).1,(ha j).2.2.1,(ha j).2.2.2⟩) hdI hdJ hanchorM hanchorN hs
  let X := (I jref).image xx
  let Y := (J' jref).image yy
  let S := Finset.univ.filter (fun j : ↥T=>j∈G)
  let A := S.image (fun j : ↥T=>a j/a jref)
  have hXn : X.Nonempty := by
    apply Finset.Nonempty.image
    exact Finset.card_pos.mp (by exact_mod_cast ((mul_pos hρ hMpos).trans_le (hdI jref)))
  have hYn : Y.Nonempty := by
    apply Finset.Nonempty.image
    exact Finset.card_pos.mp (by exact_mod_cast ((mul_pos hρ hNpos).trans_le (hdJ jref)))
  have hAone : (1:ℝ)∈A := by
    refine mem_image.mpr ⟨jref,mem_filter.mpr ⟨Finset.mem_univ _,hjref⟩,?_⟩
    exact div_self (abs_pos.mp (hb.trans_le (ha jref).1))
  have hAn : A.Nonempty := ⟨1,hAone⟩
  have hAr (t : ℝ) (ht : t∈A) : |t-1|<r₀ := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact hlocal j jref
  have hXr (z : ℝ) (hz : z∈X) : |z|≤h^(-ε) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hx i
  have hXL : L≤renBSGBallNum h (X:Set ℝ) := by
    have H' := renSeparated_cover_lower xx (I jref) hh (C:=1) (by norm_num) hx'
    norm_num [Int.toNat] at H'
    have Ht := (mul_le_mul_of_nonneg_right hD5 hL.le).trans
      (hanchorM.trans ((mul_le_mul_of_nonneg_right hqρ hMpos.le).trans ((hdI jref).trans H')))
    exact le_of_mul_le_mul_left (by simpa [X] using Ht) (by norm_num : (0:ℝ)<5)
  have hYL (j : ↥T) : L≤renBSGBallNum h (a j • (Y:Set ℝ)) := by
    have H' := renSeparated_cover_lower_scaled yy (J' jref) hh hb (ha j).1 hy'
    have Ht := hanchorN.trans ((mul_le_mul_of_nonneg_right hqρ hNpos.le).trans ((hdJ jref).trans H'))
    exact le_of_mul_le_mul_left (by simpa [Y,D,renLiCollisionD] using Ht) hD
  have hW (j : ↥T) (hj : j∈G) :
      (renBSGBallNum h ((X:Set ℝ)+a j • (Y:Set ℝ)):ℝ)≤W := hGsum j hj
  have hbase : a jref≠0 := abs_pos.mp (hb.trans_le (ha jref).1)
  have hgood (t : ℝ) (ht : t∈A) : renScalarRealGood h (X:Set ℝ) K t := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hjG := (mem_filter.mp hj).2
    have haRatio : |a j/a jref|≤(2:ℕ) := by
      have H' := abs_sub_le (a j/a jref) 1 0
      norm_num at H'
      have H'' := hlocal j jref
      norm_num
      linarith
    exact (renReal_ratio_good hh hL (by linarith) X Y hYn (a j) (a jref) hbase 2 haRatio
      (by simpa using hK) hXL (hYL j) (hYL jref) (hW j hjG) (hW jref hjref)
      hKdouble hKratio).2
  have hSizeX : (renBSGBallNum h (X:Set ℝ):ℝ)≤h^(-(1-σ)-ε) := by
    have hcov : renBSGFiniteBallCover h (X:Set ℝ) X := fun z hz=>⟨z,hz,by simpa using hh.le⟩
    have H' := renBSGBallNum_le h _ X hcov
    have H'' : (X.card:ℝ)≤M := by
      change (X.card:ℝ)≤Fintype.card Xidx
      exact_mod_cast ((Finset.card_image_le : X.card≤(I jref).card).trans (Finset.card_le_univ _))
    exact (show (renBSGBallNum h (X:Set ℝ):ℝ)≤X.card by exact_mod_cast H').trans
      (H''.trans (hMhi.trans hSize))
  have hXcover (r : ℝ) (hr : h≤r) : h^ε*r^(-κ)≤(renBSGBallNum r (X:Set ℝ):ℝ) := by
    have hr0 : 0<r := hh.trans_le hr
    have H' := renDyadicClass_subset_cover w x hw J label hlabel p.1 hp1 (I jref)
      hρ.le (show 0≤lam/D by positivity) (hdI jref) hmassX hr0.le
      (show 0≤F*r^κ by positivity) (hFrostX r hr)
    apply le_of_mul_le_mul_left _ (show 0<F*r^κ by positivity)
    -- cancel r powers directly
    have Hcancel : F*r^κ*(h^ε*r^(-κ))=h^ε*F := by
      rw [show F*r^κ*(h^ε*r^(-κ))=h^ε*F*(r^κ*r^(-κ)) by ring,←Real.rpow_add hr0,add_neg_cancel,Real.rpow_zero,mul_one]
    rw [Hcancel]
    have H'' : ρ*lam/(2*D)≤F*r^κ*(renBSGBallNum r (X:Set ℝ):ℝ) := by
      convert H' using 1 <;> dsimp [X,xx,ρ,lam,D] <;> ring
    exact hFrostXbudget.trans H''
  have hAcover (r : ℝ) (hr : h≤r) : h^ε*r^(-κ)≤(renBSGBallNum r (A:Set ℝ):ℝ) := by
    have hr0 : 0<r := hh.trans_le hr
    have hrB : h≤B*r := hr.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hB) hr0.le])
    have hcap : ∀c,renFiniteBallMass v (fun j : ↥T=>a j) (B*r) c≤F*(B*r)^κ/mass :=
      fun c=>renRestrictedIndexBallMass u a hu T hmass (hFrostA (B*r) hrB) c
    have HC := renFiniteRatio_cover_lower v (fun j : ↥T=>a j) hv S hr0.le hbase (ha jref).2.1
      (show 0≤F*(B*r)^κ/mass by positivity) hcap
    have hsumG : μ.real G=∑j∈S,v j := by
      dsimp [μ,S]
      rw [renFiniteIndexLaw_real v hv G hG,Finset.sum_filter]
      simp only [Finset.attach_eq_univ]
    rw [hsumG] at hGmass
    apply le_of_mul_le_mul_left _ (show 0<F*(B*r)^κ/mass by positivity)
    have He : F*(B*r)^κ/mass*(h^ε*r^(-κ))=h^ε*F*B^κ/mass := by
      rw [Real.mul_rpow (by linarith : 0≤B) hr0.le]
      calc
        _ = h^ε*F*B^κ/mass*(r^κ*r^(-κ)) := by ring
        _ = _ := by rw [←Real.rpow_add hr0,add_neg_cancel,Real.rpow_zero,mul_one]
    rw [He]
    have HQ : h^ε*F*B^κ/mass≤q := by
      apply (div_le_iff₀ hmass).mpr
      have H' : h^ε*F*B^κ≤q*(η/(110*(J+1:ℝ)^4)) := by simpa [q,ρ,pow_two] using hFrostAbudget
      exact H'.trans (mul_le_mul_of_nonneg_left hTmass' (by positivity : 0≤q))
    exact HQ.trans (hGmass.trans HC)
  exact ⟨A,X,hAn,hXn,hAone,hAr,hXr,hAcover,hXcover,hSizeX,hL.trans_le hXL,
    fun t ht=>(hgood t ht).2⟩

end
end Falconer
