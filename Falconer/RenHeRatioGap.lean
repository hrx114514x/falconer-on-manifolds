import Falconer.RenLiLocalGrowth
import Falconer.RenScalarHomogeneousGrowth

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators Pointwise
open Classical

/-- Actual ratio set of pairs of separated samples. The only division is
in this auxiliary test set; produced ring elements contain no division. -/
def renHeRatios (P : Finset ℝ) : Set ℝ :=
  {r | ∃ x∈P, ∃ x'∈P, ∃ y∈P, ∃ y'∈P, y ≠ y' ∧ r=(x'-x)/(y-y')}

/-- A genuine gap in the finite ratio set forces a quadratic number of
distinct original pairs at the corresponding separation scale. -/
theorem renHe_ratioGap_projection_sep (P : Finset ℝ) {s η q r : ℝ}
    (hs : 0<s) (hη : 0<η) (hq : 0<q) (hqη : q≤1)
    (hP : ∀ x∈P, ∀ y∈P, x≠y → s < |x-y|)
    (hgap : ∀ z∈renHeRatios P, η < |r-z|)
    (hηq : q≤η) :
    ∀ u∈P.product P, ∀ v∈P.product P, u≠v →
      q*s < |(u.1+r*u.2)-(v.1+r*v.2)| := by
  intro u hu v hv huv
  obtain ⟨hu₁,hu₂⟩ := mem_product.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_product.mp hv
  by_cases hy : u.2=v.2
  · have hx : u.1≠v.1 := fun h=>huv (Prod.ext h hy)
    have H := hP u.1 hu₁ v.1 hv₁ hx
    rw [hy,show u.1+r*v.2-(v.1+r*v.2)=u.1-v.1 by ring]
    exact (mul_le_of_le_one_left hs.le hqη).trans_lt H
  · let z := (v.1-u.1)/(u.2-v.2)
    have hz : z∈renHeRatios P := ⟨u.1,hu₁,v.1,hv₁,u.2,hu₂,v.2,hv₂,hy,rfl⟩
    have H := hgap z hz
    have hy' : u.2-v.2≠0 := sub_ne_zero.mpr hy
    have hid : (u.1+r*u.2)-(v.1+r*v.2)=(r-z)*(u.2-v.2) := by
      dsimp [z]
      field_simp [hy']
      ring
    rw [hid,abs_mul]
    exact mul_lt_mul (hηq.trans_lt H) (hP u.2 hu₂ v.2 hv₂ hy).le hs (hq.trans (hηq.trans_lt H)).le

/-- Clear the denominator of a nearby genuine finite ratio. If that ratio
plus a generated increment is separated from the whole ratio set, the
quadratic family is located in the genuine next four ring stages. -/
theorem renHe_ratioGap_generated_cover (S : Set ℝ) (P : Finset ℝ) (j : ℕ)
    {s η q δ h x x' y y' : ℝ}
    (hs : 0<s) (hη : 0<η) (hq : 0<q) (hq1 : q≤1) (hδ : 0≤δ)
    (hP : ∀ u∈P, ∀ v∈P, u≠v → s < |u-v|)
    (hgen : ∀ u∈P,u∈renScalarGenerated S j)
    (hh : h∈renScalarGenerated S j)
    (hx : x∈P) (hx' : x'∈P) (hy : y∈P) (hy' : y'∈P) (hyy : y≠y')
    (hgap : ∀ z∈renHeRatios P, η < |((x'-x)/(y-y')+h)-z|)
    (hqη : q≤η)
    (hscale : 2*δ ≤ |y-y'| * (q*s)) :
    ∃ Q : Finset ℝ, Q.card = P.card^2 ∧
      (∀ u∈Q,u∈renScalarGenerated S (j+4)) ∧
      P.card^2 ≤ renBSGBallNum δ (Q:Set ℝ) := by
  let d := y-y'
  let n := x'-x
  let r := n/d+h
  let F (u:ℝ×ℝ) := d*u.1+(n+d*h)*u.2
  let Q := (P.product P).image F
  have hd : d≠0 := sub_ne_zero.mpr hyy
  have heq (u:ℝ×ℝ) : F u=d*(u.1+r*u.2) := by
    dsimp [F,r]
    field_simp [hd]
    ring
  have H := renHe_ratioGap_projection_sep P hs hη hq hq1 hP hgap hqη
  have hsep (u v:ℝ×ℝ) (hu:u∈P.product P) (hv:v∈P.product P) (hne:u≠v) :
      2*δ < |F u-F v| := by
    rw [heq,heq,←mul_sub,abs_mul]
    exact hscale.trans_lt (mul_lt_mul_of_pos_left (H u hu v hv hne) (abs_pos.mpr hd))
  have hcard : Q.card=P.card^2 := by
    unfold Q
    rw [Finset.card_image_of_injOn]
    · simp [pow_two]
    · intro u hu v hv huv
      by_contra hn
      have H' := hsep u v hu hv hn
      simp [huv] at H'
      linarith
  refine ⟨Q,hcard,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨hv₁,hv₂⟩ := mem_product.mp hv
    have hdg : d∈renScalarGenerated S (j+1) :=
      Or.inr ⟨y,hgen y hy,y',hgen y' hy',Or.inr (Or.inl rfl)⟩
    have hng : n∈renScalarGenerated S (j+1) :=
      Or.inr ⟨x',hgen x' hx',x,hgen x hx,Or.inr (Or.inl rfl)⟩
    have hdv : d*v.1∈renScalarGenerated S (j+2) :=
      Or.inr ⟨d,hdg,v.1,renScalarGenerated_mono_stage S (by omega) (hgen _ hv₁),Or.inr (Or.inr rfl)⟩
    have hdh : d*h∈renScalarGenerated S (j+2) :=
      Or.inr ⟨d,hdg,h,renScalarGenerated_mono_stage S (by omega) hh,Or.inr (Or.inr rfl)⟩
    have hsum : n+d*h∈renScalarGenerated S (j+3) :=
      Or.inr ⟨n,renScalarGenerated_mono_stage S (by omega) hng,d*h,hdh,Or.inl rfl⟩
    -- combine using an equivalent five-stage bound, or parallelize
    -- product before the addition to preserve four stages.
    have hnv : n*v.2∈renScalarGenerated S (j+2) :=
      Or.inr ⟨n,hng,v.2,renScalarGenerated_mono_stage S (by omega) (hgen _ hv₂),Or.inr (Or.inr rfl)⟩
    have hdhv : d*h*v.2∈renScalarGenerated S (j+3) :=
      Or.inr ⟨d*h,hdh,v.2,renScalarGenerated_mono_stage S (by omega) (hgen _ hv₂),Or.inr (Or.inr rfl)⟩
    have hsum' : d*v.1+n*v.2∈renScalarGenerated S (j+3) :=
      Or.inr ⟨d*v.1,hdv,n*v.2,hnv,Or.inl rfl⟩
    have Hend : d*v.1+n*v.2+d*h*v.2∈renScalarGenerated S (j+4) :=
      Or.inr ⟨d*v.1+n*v.2,hsum',d*h*v.2,hdhv,Or.inl rfl⟩
    convert Hend using 1 <;> dsimp [F] <;> ring
  · rw [←hcard]
    apply renLi_separated_card_le_ballNum Q hδ
    intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact hsep u v hu hv (fun h=>hab (congrArg F h))

end
end Falconer
