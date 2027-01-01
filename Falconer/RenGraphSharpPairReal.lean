import Falconer.RenGraphSharpPairPacking

namespace Falconer
noncomputable section
open Classical Set Metric
namespace RenGraphNetTube

/-- For a fixed chart the actual common-tube count has the sharp
power d−1 in inverse chord separation. The intercept multiplicity
for each slope is bounded independently of the chord. -/
theorem hit_chart_card_sharp_near {d : ℕ}
    (S : Finset (RenGraphNetTube d)) (k : Fin d)
    {δ C : ℝ} {x : Fin d → ℝ}
    (hδ : 0<δ) (hC : 0≤C)
    (hcanon : ∀ t∈S,t.canonical) (hs : ∀ t∈S,∀ i, |t.sl δ i|≤2)
    (hx : ∀ t∈S,t.hit δ (C*δ) x) :
    (S.filter fun t=>t.chart=k).card≤
      (2*⌈2/δ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1) := by
  let F := S.filter fun t=>t.chart=k
  by_cases hF : F.Nonempty
  · obtain ⟨t₀,ht₀⟩ := hF
    let A := F.image RenGraphNetTube.slope
    have hA : A.card≤(2*⌈2/δ⌉₊+1)^(d-1) := by
      apply index_box_card_fixed_chart k A 0
      · intro z hz
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
        have hh := (hcanon t (Finset.mem_filter.mp ht).1).1
        rw [(Finset.mem_filter.mp ht).2] at hh
        exact hh
      · intro z hz i
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
        have ht' := Finset.mem_filter.mp ht
        by_cases hi : i=t.chart
        · simp [hi,(hcanon t ht'.1).1]
        · have hh := hs t ht'.1 i
          simp only [sl,hi,if_false,abs_mul,abs_of_pos hδ] at hh
          have hb : |(t.slope i:ℝ)|≤2/δ := (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hh)
          simpa using hb.trans (Nat.le_ceil _)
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


/-- Sum over the actual finite chart set, and convert all ceilings
to fixed positive constants. -/
theorem hit_pair_card_sharp_real {d : ℕ} (S : Finset (RenGraphNetTube d))
    {δ C ℓ : ℝ} {x y : Fin d → ℝ}
    (hδ : 0<δ) (hC : 0≤C) (hℓ : 0<ℓ) (hℓ1 : ℓ≤1)
    (hsmall : 4*(C*δ)≤ℓ) (hfar : ℓ≤‖x-y‖)
    (hcanon : ∀ t∈S,t.canonical) (hs : ∀ t∈S,∀ i, |t.sl δ i|≤2)
    (hx : ∀ t∈S,t.hit δ (C*δ) x) (hy : ∀ t∈S,t.hit δ (C*δ) y) :
    (S.card:ℝ)≤d*((32*C+3)*(4*C+3))^(d-1)*ℓ^(-((d-1:ℕ):ℝ)) := by
  have hh : S.card ≤ d*((2*⌈16*C/ℓ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1)) := by
    calc
      _ = ∑ k∈S.image RenGraphNetTube.chart,(S.filter fun t=>t.chart=k).card :=
        Finset.card_eq_sum_card_image RenGraphNetTube.chart S
      _ ≤ ∑ _k∈S.image RenGraphNetTube.chart,
          (2*⌈16*C/ℓ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1) :=
        Finset.sum_le_sum fun k _=>hit_pair_chart_card_sharp S k hδ hC hℓ hsmall hfar hcanon hs hx hy
      _ = (S.image chart).card*((2*⌈16*C/ℓ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (S.image RenGraphNetTube.chart))
  have h1 : (2*(⌈16*C/ℓ⌉₊:ℝ)+1)≤(32*C+3)/ℓ := by
    have h := Nat.ceil_lt_add_one (by positivity : 0≤16*C/ℓ)
    apply (le_div_iff₀ hℓ).mpr
    have h' := mul_lt_mul_of_pos_right h hℓ
    have he : (16*C/ℓ+1)*ℓ=16*C+ℓ := by field_simp
    rw [he] at h'
    nlinarith
  have h2 : 2*(⌈2*C⌉₊:ℝ)+1≤4*C+3 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0≤2*C)]
  calc
    _ ≤ (d:ℝ)*((2*(⌈16*C/ℓ⌉₊:ℝ)+1)^(d-1)*(2*(⌈2*C⌉₊:ℝ)+1)^(d-1)) := by exact_mod_cast hh
    _ ≤ (d:ℝ)*(((32*C+3)/ℓ)^(d-1)*(4*C+3)^(d-1)) := by gcongr
    _ = _ := by rw [Real.rpow_neg hℓ.le,Real.rpow_natCast,div_pow,mul_pow]; ring

theorem hit_card_sharp_near_real {d : ℕ} (S : Finset (RenGraphNetTube d))
    {δ C : ℝ} {x : Fin d → ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (hC : 0≤C)
    (hcanon : ∀ t∈S,t.canonical) (hs : ∀ t∈S,∀ i, |t.sl δ i|≤2)
    (hx : ∀ t∈S,t.hit δ (C*δ) x) :
    (S.card:ℝ)≤d*(7*(4*C+3))^(d-1)*δ^(-((d-1:ℕ):ℝ)) := by
  have hh : S.card≤d*((2*⌈2/δ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1)) := by
    calc
      _ = ∑ k∈S.image RenGraphNetTube.chart,(S.filter fun t=>t.chart=k).card :=
        Finset.card_eq_sum_card_image RenGraphNetTube.chart S
      _ ≤ ∑ _k∈S.image RenGraphNetTube.chart,
          (2*⌈2/δ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1) :=
        Finset.sum_le_sum fun k _=>hit_chart_card_sharp_near S k hδ hC hcanon hs hx
      _ = (S.image chart).card*((2*⌈2/δ⌉₊+1)^(d-1)*(2*⌈2*C⌉₊+1)^(d-1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (S.image RenGraphNetTube.chart))
  have h1 : (2*(⌈2/δ⌉₊:ℝ)+1)≤7/δ := by
    have h := Nat.ceil_lt_add_one (by positivity : 0≤2/δ)
    apply (le_div_iff₀ hδ).mpr
    have h' := mul_lt_mul_of_pos_right h hδ
    have he : (2/δ+1)*δ=2+δ := by field_simp
    rw [he] at h'
    nlinarith
  have h2 : 2*(⌈2*C⌉₊:ℝ)+1≤4*C+3 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0≤2*C)]
  calc
    _ ≤ (d:ℝ)*((2*(⌈2/δ⌉₊:ℝ)+1)^(d-1)*(2*(⌈2*C⌉₊:ℝ)+1)^(d-1)) := by exact_mod_cast hh
    _ ≤ (d:ℝ)*(((7:ℝ)/δ)^(d-1)*(4*C+3)^(d-1)) := by gcongr
    _ = _ := by rw [Real.rpow_neg hδ.le,Real.rpow_natCast,div_pow,mul_pow]; ring

end RenGraphNetTube
end
end Falconer
