import Falconer.RenUniformSubpower

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- The structured intervals with slope at least (q+t)/2 occupy a
definite fraction of the total depth. Short discarded intervals are
charged using the ambient branching slope bound d. This is the
numerical step in Ren §5 before multiplying the actual graph factors. -/
theorem renMultiscale_high_depth {ι : Type*} (I H B : Finset ι)
    (l s : ι→ℝ) (N d q t e : ℝ)
    (hd : 0<d) (hN : 0≤N) (hq : 0≤q) (hqt : q<t) (he : 0≤e)
    (hH : H⊆I) (hB : B⊆I)
    (hl : ∀ i∈I,0≤l i) (hs : ∀ i∈I,s i≤d)
    (hlo : ∀ i∈I, i∉H → i∉B → s i≤(q+t)/2)
    (hdepth : ∑ i∈I,l i=N)
    (havg : (t-e)*N≤∑ i∈I,l i*s i)
    (hbad : ∑ i∈B,l i≤e*N) :
    (((t-q)/2-(1+d)*e)/d)*N≤∑ i∈H,l i := by
  let a := (q+t)/2
  have ha : 0≤a := by unfold a; linarith
  have hpoint (i) (hi : i∈I) :
      l i*s i ≤ a*l i+(if i∈H then d*l i else 0)+(if i∈B then d*l i else 0) := by
    by_cases hih : i∈H
    · rw [if_pos hih]
      have hh := mul_le_mul_of_nonneg_left (hs i hi) (hl i hi)
      have hzero : 0≤(if i∈B then d*l i else 0)  := by
        split
        · exact mul_nonneg hd.le (hl i hi)
        · exact le_rfl
      linarith only [hh,hzero,mul_nonneg ha (hl i hi),show l i*d=d*l i by ring]
    · rw [if_neg hih,add_zero]
      by_cases hib : i∈B
      · rw [if_pos hib]
        have hh := mul_le_mul_of_nonneg_left (hs i hi) (hl i hi)
        linarith only [hh,mul_nonneg ha (hl i hi),show l i*d=d*l i by ring]
      · rw [if_neg hib,add_zero]
        simpa [a,mul_comm] using mul_le_mul_of_nonneg_left (hlo i hi hih hib) (hl i hi)
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.sum_filter,←Finset.sum_filter] at hsum
  have hHF : I.filter (fun i=>i∈H)=H := by ext i; simp [and_iff_right_of_imp (fun hi=>hH hi)]
  have hBF : I.filter (fun i=>i∈B)=B := by ext i; simp [and_iff_right_of_imp (fun hi=>hB hi)]
  rw [hHF,hBF,←Finset.mul_sum,←Finset.mul_sum,hdepth] at hsum
  have hb := mul_le_mul_of_nonneg_left hbad hd.le
  apply (le_of_mul_le_mul_left _ hd)
  calc
    _ = (t-e)*N-a*N-d*(e*N) := by unfold a; field_simp [hd.ne']; ring
    _ ≤ _ := by linarith only [havg,hsum,hb]

/-- Multiplication of exact scalar lower factor bounds pays the short
bad depth and a small weak-incidence loss. A positive fraction of
strictly improved regular scales gives a strict total exponent. -/
theorem renMultiscale_multiply_gain {ι : Type*} (I H B : Finset ι)
    (l R : ι→ℝ) (N q g e h : ℝ)
    (hq : 0≤q) (hg : 0≤g) (he : 0≤e) (hN : 0≤N)
    (hH : H⊆I) (hB : B⊆I) (hdisj : Disjoint H B)
    (hl : ∀ i∈I,0≤l i) (hdepth : ∑ i∈I,l i=N)
    (hbad : ∑ i∈B,l i≤e*N) (hhigh : h*N≤∑ i∈H,l i)
    (hRbad : ∀ i∈B,1≤R i)
    (hRhigh : ∀ i∈H,(2:ℝ)^((q+g)*l i)≤R i)
    (hRlow : ∀ i∈I,i∉H → i∉B → (2:ℝ)^((q-e)*l i)≤R i) :
    (2:ℝ)^((q+g*h-(q+1)*e)*N)≤∏ i∈I,R i := by
  let G := I\B
  let a := fun i : ι=>q*l i +(if i∈H then g*l i else -e*l i)
  let p := fun i : ι=>if i∈B then 0 else a i
  have hRpos (i) (hi : i∈I) : 0≤R i := by
    by_cases hb : i∈B
    · exact (zero_le_one.trans (hRbad i hb))
    · by_cases hh : i∈H
      · exact (Real.rpow_nonneg (by norm_num) _).trans (hRhigh i hh)
      · exact (Real.rpow_nonneg (by norm_num) _).trans (hRlow i hi hh hb)
  have hpR (i) (hi : i∈I) : (2:ℝ)^(p i)≤R i := by
    by_cases hb : i∈B
    · simpa [p,hb] using hRbad i hb
    · by_cases hh : i∈H
      · simpa [p,a,hb,hh,add_mul] using hRhigh i hh
      · have hh' := hRlow i hi hh hb
        rw [show (q-e)*l i=q*l i+(-e)*l i by ring] at hh'
        simpa only [p,a,if_neg hb,if_neg hh] using hh'
  have hp (i) (hi : i∈I) :
      (q-e)*l i+(if i∈H then g*l i else 0)-(if i∈B then q*l i else 0)≤p i := by
    by_cases hb : i∈B
    · have hnH : i∉H := fun hh=>(Finset.disjoint_left.mp hdisj hh hb)
      simp only [p,if_pos hb,if_neg hnH,add_zero]
      linarith only [mul_nonneg he (hl i hi),show (q-e)*l i=q*l i-e*l i by ring]
    · by_cases hh : i∈H
      · simp only [p,a,if_neg hb,if_pos hh,sub_zero]
        linarith only [mul_nonneg he (hl i hi),show (q-e)*l i=q*l i-e*l i by ring]
      · simp only [p,a,if_neg hb,if_neg hh,add_zero,sub_zero]
        ring_nf; exact le_rfl
  have hsum := Finset.sum_le_sum hp
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,←Finset.sum_filter] at hsum
  have hHF : I.filter (fun i=>i∈H)=H := by ext i; simp [and_iff_right_of_imp (fun hi=>hH hi)]
  have hBF : I.filter (fun i=>i∈B)=B := by ext i; simp [and_iff_right_of_imp (fun hi=>hB hi)]
  rw [hHF,hBF,←Finset.mul_sum,←Finset.mul_sum,hdepth] at hsum
  have hsum' : (q+g*h-(q+1)*e)*N≤∑ i∈I,p i := by
    have hhg := mul_le_mul_of_nonneg_left hhigh hg
    have hbq := mul_le_mul_of_nonneg_left hbad hq
    calc
      _ = (q-e)*N+g*(h*N)-q*(e*N) := by ring
      _ ≤ _ := by linarith only [hhg,hbq,hsum]
  have hprod (J : Finset ι) : (2:ℝ)^(∑ i∈J,p i)=∏ i∈J,(2:ℝ)^(p i) := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,Real.rpow_add (by norm_num : 0<(2:ℝ)),ih]
  calc
    _ ≤ (2:ℝ)^(∑ i∈I,p i) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum'
    _ = _ := hprod I
    _ ≤ _ := Finset.prod_le_prod (fun i hi=>Real.rpow_nonneg (by norm_num) _) hpR

end
end Falconer
