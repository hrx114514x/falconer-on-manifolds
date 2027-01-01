import Falconer.RenActualBushGeometry

namespace Falconer
noncomputable section
open Classical Set Metric
namespace RenGraphNetTube

/-- Remove the canonical chart slot from a lattice box count.
The remaining parameter count has power d−1 rather than d. -/
theorem index_box_card_fixed_chart {d : ℕ} (k : Fin d)
    (S : Finset (Fin d → ℤ)) (a : Fin d → ℤ) (K : ℕ)
    (hfixed : ∀ z∈S,z k=a k)
    (hbox : ∀ z∈S,∀ i, |(z i:ℝ)-(a i:ℝ)|≤K) :
    S.card≤(2*K+1)^(d-1) := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ d =>
    let f := fun z : Fin (d+1) → ℤ => fun i : Fin d => z (k.succAbove i)
    let A := S.image f
    have hf : Set.InjOn f S := by
      intro x hx y hy he
      funext i
      by_cases hi : i=k
      · subst i
        exact (hfixed x hx).trans (hfixed y hy).symm
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
        exact congrFun he j
    have hA : A.card=S.card := Finset.card_image_of_injOn hf
    have hboxA : ∀ z∈A, ∀ i, |(z i:ℝ)-(f a i:ℝ)|≤K := by
      intro z hz i
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      exact hbox u hu (k.succAbove i)
    rw [←hA,Nat.add_sub_cancel]
    exact index_box_card A (f a) K hboxA

/-- With identical canonical slope and chart, one actual incident
point bounds every intercept difference by 2C mesh units; there is
no extra inverse chord-length factor in the intercept count. -/
theorem hit_same_slope_intercept_diff {d : ℕ} {δ C : ℝ} (hδ : 0<δ) (hC : 0≤C)
    (T U : RenGraphNetTube d) (x : Fin d → ℝ) (hk : T.chart=U.chart)
    (hs : T.slope=U.slope) (hT : T.canonical) (hU : U.canonical)
    (hx : T.hit δ (C*δ) x) (hy : U.hit δ (C*δ) x) (i : Fin d) :
    |(T.intercept i:ℝ)-(U.intercept i:ℝ)|≤2*C := by
  by_cases hi : i=T.chart
  · subst i
    rw [hT.2,hk,hU.2]
    simp [hC]
  · have hi' : i≠U.chart := by rwa [←hk]
    have he : T.sl δ i=U.sl δ i := by simp [sl,hi,hi',hs]
    have hh := abs_sub (x i-(U.sl δ i*x U.chart+U.it δ i))
      (x i-(T.sl δ i*x T.chart+T.it δ i))
    rw [←hk,←he,show x i-(T.sl δ i*x T.chart+U.it δ i)-
      (x i-(T.sl δ i*x T.chart+T.it δ i))=T.it δ i-U.it δ i by ring] at hh
    have h1 := hx i
    have h2 := hy i
    rw [←hk,←he] at h2
    have h : |T.it δ i-U.it δ i|≤2*C*δ := by linarith
    simp only [it,if_neg hi,if_neg hi',←mul_sub,abs_mul,abs_of_pos hδ] at h
    exact le_of_mul_le_mul_left (by simpa [mul_comm,mul_left_comm,mul_assoc] using h) hδ

/-- For a fixed chart the actual common-tube count has the sharp
power d−1 in inverse chord separation. The intercept multiplicity
for each slope is bounded independently of the chord. -/
theorem hit_pair_chart_card_sharp {d : ℕ}
    (S : Finset (RenGraphNetTube d)) (k : Fin d)
    {δ C ℓ : ℝ} {x y : Fin d → ℝ}
    (hδ : 0<δ) (hC : 0≤C) (hℓ : 0<ℓ)
    (hsmall : 4*(C*δ)≤ℓ) (hfar : ℓ≤‖x-y‖)
    (hcanon : ∀ t∈S,t.canonical) (hs : ∀ t∈S,∀ i, |t.sl δ i|≤2)
    (hx : ∀ t∈S,t.hit δ (C*δ) x) (hy : ∀ t∈S,t.hit δ (C*δ) y) :
    (S.filter fun t=>t.chart=k).card≤
      (2*⌈16*C/ℓ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1) := by
  let F := S.filter fun t=>t.chart=k
  by_cases hF : F.Nonempty
  · obtain ⟨t₀,ht₀⟩ := hF
    let A := F.image RenGraphNetTube.slope
    have hA : A.card≤(2*⌈16*C/ℓ⌉₊+1)^(d-1) := by
      apply index_box_card_fixed_chart k A t₀.slope
      · intro z hz
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
        have ht' := Finset.mem_filter.mp ht
        have h₀ := Finset.mem_filter.mp ht₀
        have h1 := (hcanon t ht'.1).1
        have h2 := (hcanon t₀ h₀.1).1
        rw [ht'.2] at h1
        rw [h₀.2] at h2
        exact h1.trans h2.symm
      · intro z hz i
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
        have ht' := Finset.mem_filter.mp ht
        have h₀ := Finset.mem_filter.mp ht₀
        have hk' := ht'.2.trans h₀.2.symm
        by_cases hi : i=t.chart
        · subst i
          have hslot := (hcanon t ht'.1).1
          rw [hk'] at hslot
          simp [hk',hslot,(hcanon t₀ h₀.1).1]
        · have hi' : i≠t₀.chart := by rwa [←hk']
          have hh := hit_pair_slope_diff hδ hC hℓ hsmall hfar hk' (hs t ht'.1)
            (hx t ht'.1) (hy t ht'.1) (hx t₀ h₀.1) (hy t₀ h₀.1) i
          simp only [sl,if_neg hi,if_neg hi',←mul_sub,abs_mul,abs_of_pos hδ] at hh
          have hbound : |(t.slope i:ℝ)-(t₀.slope i:ℝ)|≤16*C/ℓ :=
            le_of_mul_le_mul_left (hh.trans_eq (by ring)) hδ
          exact hbound.trans (Nat.le_ceil _)
    have hB (s : Fin d→ℤ) (hsA : s∈A) :
        (F.filter fun t=>t.slope=s).card≤(2*⌈2*C⌉₊+1)^(d-1) := by
      obtain ⟨u,hu,hus⟩ := Finset.mem_image.mp hsA
      let G := F.filter fun t=>t.slope=s
      let V := G.image RenGraphNetTube.intercept
      have hVc : V.card≤(2*⌈2*C⌉₊+1)^(d-1) := by
        apply index_box_card_fixed_chart k V u.intercept
        · intro z hz
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
          have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
          have hu' := Finset.mem_filter.mp hu
          have h1 := (hcanon t ht'.1).2
          have h2 := (hcanon u hu'.1).2
          rw [ht'.2] at h1
          rw [hu'.2] at h2
          exact h1.trans h2.symm
        · intro z hz i
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨ht,hts⟩ := Finset.mem_filter.mp ht
          have ht' := Finset.mem_filter.mp ht
          have hu' := Finset.mem_filter.mp hu
          exact (hit_same_slope_intercept_diff hδ hC t u x (ht'.2.trans hu'.2.symm)
            (hts.trans hus.symm) (hcanon t ht'.1) (hcanon u hu'.1) (hx t ht'.1) (hx u hu'.1) i).trans (Nat.le_ceil _)
      have hVeq : V.card=G.card := by
        apply Finset.card_image_of_injOn
        intro t ht u hu h
        obtain ⟨ht,hts⟩ := Finset.mem_filter.mp ht
        obtain ⟨hu,hus⟩ := Finset.mem_filter.mp hu
        have hc := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm
        have hsl := hts.trans hus.symm
        cases t
        cases u
        simp_all
      rw [←hVeq]
      exact hVc
    calc
      _ = ∑ s∈A,(F.filter fun t=>t.slope=s).card :=
        Finset.card_eq_sum_card_image RenGraphNetTube.slope F
      _ ≤ ∑ _s∈A,(2*⌈2*C⌉₊+1)^(d-1) := Finset.sum_le_sum hB
      _ = A.card*(2*⌈2*C⌉₊+1)^(d-1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hA
  · simp [F,Finset.not_nonempty_iff_eq_empty.mp hF]

end RenGraphNetTube
end
end Falconer
