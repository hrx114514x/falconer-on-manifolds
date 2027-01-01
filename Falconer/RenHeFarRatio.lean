import Falconer.RenLiCoverEnergy
import Falconer.RenHeRatioGap

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators Pointwise Topology
open Classical

/-- Difference ratios restricted to genuine far original pairs. This
is strictly weaker gap hypothesis than all ratios being avoided. -/
def renHeFarRatios (P : Finset ℝ) (ρ : ℝ) : Set ℝ :=
  {r | ∃ x∈P, ∃ x'∈P, ∃ y∈P, ∃ y'∈P,
      ρ≤|y-y'| ∧ r=(x'-x)/(y-y')}

/-- Far ratio avoidance forces every original projected collision into
the near-y / near-x box. The scale loss from denominator clearing is
actual and explicit; no fiction of uniform separation is needed. -/
theorem renHe_far_ratio_collision (P : Finset ℝ) {δ ρ η d a x x' y y' : ℝ}
    (hδ : 0≤δ) (hρ : 0<ρ) (hη : 0<η) (hd : d≠0)
    (hx : x∈P) (hx' : x'∈P) (hy : y∈P) (hy' : y'∈P)
    (hgap : ∀ r∈renHeFarRatios P ρ, η < |a-r|)
    (hscale : 2*δ≤|d| * (η*ρ))
    (hcoll : |d*(x+a*y)-d*(x'+a*y')|≤2*δ) :
    |y'-y|≤ρ ∧ |x'-x|≤2*δ/|d|+|a| *ρ := by
  have hd' : 0 < |d| := abs_pos.mpr hd
  have hynear : |y'-y|≤ρ := by
    by_contra! hn
    have hyfar : ρ≤|y-y'| := by rw [abs_sub_comm]; exact hn.le
    have hyne : y-y'≠0 := by
      intro he
      rw [he,abs_zero] at hyfar
      linarith
    let r := (x'-x)/(y-y')
    have hr : r∈renHeFarRatios P ρ := ⟨x,hx,x',hx',y,hy,y',hy',hyfar,rfl⟩
    have H := hgap r hr
    have he : d*(x+a*y)-d*(x'+a*y')=d*((a-r)*(y-y')) := by
      unfold r
      field_simp [hyne] <;> ring
    rw [he,abs_mul,abs_mul] at hcoll
    have H' := mul_lt_mul_of_pos_left (mul_lt_mul H hyfar hρ (abs_nonneg (a-r))) hd'
    linarith
  refine ⟨hynear,?_⟩
  have he : |(x'-x)+a*(y'-y)|≤2*δ/|d| := by
    apply (le_div_iff₀ hd').mpr
    rw [mul_comm,←abs_mul]
    have hh : d*((x'-x)+a*(y'-y))= -(d*(x+a*y)-d*(x'+a*y')) := by ring
    rwa [hh,abs_neg]
  have hs := abs_sub ((x'-x)+a*(y'-y)) (a*(y'-y))
  rw [show (x'-x+a*(y'-y))-a*(y'-y)=x'-x by ring,abs_mul] at hs
  exact hs.trans (add_le_add he (mul_le_mul_of_nonneg_left hynear (abs_nonneg a)))

/-- Counting actual finite label collisions when the coefficient misses
only far ratios. Uniform local sampling counts control the row fibers;
the resulting lower bound is on the genuine cleared projection image
covering number. -/
theorem renHe_far_ratio_cover (P : Finset ℝ) {δ ρ η d a Ly Lx : ℝ}
    (hδ : 0≤δ) (hρ : 0<ρ) (hη : 0<η) (hd : d≠0)
    (hgap : ∀ r∈renHeFarRatios P ρ, η < |a-r|)
    (hscale : 2*δ≤|d| * (η*ρ))
    (hLy : 0≤Ly) (hLx : 0≤Lx)
    (hy : ∀ y∈P, ((renLiLocal P y ρ).card:ℝ)≤Ly)
    (hx : ∀ x∈P, ((renLiLocal P x (2*δ/|d|+|a| *ρ)).card:ℝ)≤Lx) :
    let Q := (P.product P).image (fun p=>d*(p.1+a*p.2))
    (P.card:ℝ)^2 ≤ (renBSGBallNum δ (Q:Set ℝ):ℝ)*Ly*Lx ∨ P=∅ := by
  dsimp only
  let F := P.product P
  let z (p:ℝ×ℝ) := d*(p.1+a*p.2)
  let Q := F.image z
  have H := renLi_cover_energy_lower F z (Q:Set ℝ) hδ
    (fun i hi=>mem_image_of_mem z hi) ⟨Q,renLi_finset_covered Q hδ⟩
  have henergy : (∑ i∈F,∑ j∈F,if |z i-z j|≤2*δ then (1:ℝ) else 0)≤
      (F.card:ℝ)*(Lx*Ly) := by
    calc
      _ ≤ ∑ i∈F,Lx*Ly := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
        let Bi := (renLiLocal P i.1 (2*δ/|d|+|a| *ρ)).product (renLiLocal P i.2 ρ)
        have hsub : F.filter (fun j=>|z i-z j|≤2*δ)⊆Bi := by
          intro j hj
          obtain ⟨hj',hjcoll⟩ := mem_filter.mp hj
          obtain ⟨hj₁,hj₂⟩ := mem_product.mp hj'
          obtain ⟨Hy,Hx⟩ := renHe_far_ratio_collision P hδ hρ hη hd
            hi₁ hj₁ hi₂ hj₂ hgap hscale hjcoll
          exact mem_product.mpr ⟨mem_filter.mpr ⟨hj₁,Hx⟩,mem_filter.mpr ⟨hj₂,Hy⟩⟩
        have Hcard : ((F.filter (fun j=>|z i-z j|≤2*δ)).card:ℝ)≤Bi.card := by
          exact_mod_cast Finset.card_le_card hsub
        rw [←Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        apply Hcard.trans
        change (((renLiLocal P i.1 (2*δ/|d|+|a| *ρ)) ×ˢ (renLiLocal P i.2 ρ)).card:ℝ)≤Lx*Ly
        rw [Finset.card_product,Nat.cast_mul]
        exact mul_le_mul (hx i.1 hi₁) (hy i.2 hi₂) (by positivity) hLx
      _ = _ := by simp [nsmul_eq_mul]
  have H' := H.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
  by_cases hp : P=∅
  · exact Or.inr hp
  · apply Or.inl
    have hPpos : 0<(P.card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp)
    have hFpos : 0<(F.card:ℝ) := by simp [F,Finset.card_product,hPpos]
    have hfcard : (F.card:ℝ)=(P.card:ℝ)^2 := by simp [F,Finset.card_product,pow_two]
    rw [←hfcard]
    apply (mul_le_mul_right hFpos).mp
    calc
      _ = (F.card:ℝ)^2 := by ring
      _ ≤ _ := H'
      _ = _ := by ring

end
end Falconer
